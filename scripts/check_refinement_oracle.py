#!/usr/bin/env python3
"""
3-Way Differential Verification Gate: Compiled Lean 4 <-> Compiled Rust <-> Pure Python.

Feeds 1,500+ randomized and boundary vectors across:
  - KoalaBear `Fp` ARM64 Barrett multiplication (`barrett_mul`)
  - `Fp5`, `Fp6`, `Fp7` field multiplication (`fp5_mul`, `fp6_mul`, `fp7_mul`)
  - `Fp6` & `Fp7` Frobenius maps (`fp6_frob`, `fp7_frob`)
  - Exhaustive 256-byte SHA-512 sparse base-4 rotation fusion (`sp8`, `h27`, `h17`)
  - Exact byte-level Fiat-Shamir `absorbFrame` & 144-bit state-salted 55-byte `SKS-FS` step framing
  - Exact division-free `BCHKS25` Theorem 1.5 numerator `48 * E_line(n, R, m)` (`U1024` vs Lean `Nat`)

Asserts 100% bit-exact agreement across ALL THREE independent implementations!
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import verify_wire as vw  # noqa: E402

P = vw.KOALA_P


def py_eval(cmd: str) -> str:
    toks = cmd.split()
    op = toks[0]
    if op == "barrett_mul":
        a, b = int(toks[1]), int(toks[2])
        return str((a * b) % P)
    if op == "fp5_mul":
        xs = [int(x) for x in toks[1:]]
        r = vw.EXT_OPS[5].mul(tuple(xs[:5]), tuple(xs[5:]))
        return " ".join(str(v) for v in r)
    if op == "fp6_mul":
        xs = [int(x) for x in toks[1:]]
        r = vw.EXT_OPS[6].mul(tuple(xs[:6]), tuple(xs[6:]))
        return " ".join(str(v) for v in r)
    if op == "fp6_frob":
        a = [int(x) for x in toks[1:]]
        # X^p = X^2 mod (X^6 + X^3 + 1)
        r = (
            (a[0] - a[3]) % P,
            a[5] % P,
            (a[1] - a[4]) % P,
            (-a[3]) % P,
            a[2] % P,
            (-a[4]) % P,
        )
        return " ".join(str(v) for v in r)
    if op == "fp7_mul":
        xs = [int(x) for x in toks[1:]]
        r = vw.EXT_OPS[7].mul(tuple(xs[:7]), tuple(xs[7:]))
        return " ".join(str(v) for v in r)
    if op == "fp7_frob":
        a = tuple(int(x) for x in toks[1:])
        xp = (1722390315, 422145922, 475914070, 911184173, 545313545, 1978497787, 2001030743)
        ops7 = vw.EXT_OPS[7]
        acc = ops7.from_fp(a[6])
        for i in range(5, -1, -1):
            acc = ops7.add(ops7.mul(acc, xp), ops7.from_fp(a[i]))
        return " ".join(str(v) for v in acc)
    if op == "sp8_fusion":
        b = int(toks[1])

        def sp8(v: int) -> int:
            out = 0
            for bit in range(8):
                if (v >> bit) & 1:
                    out += 1 << (2 * bit)
            return out

        return f"{sp8(b)} {sp8(b >> 2) + sp8(b >> 7)} {sp8(b >> 1) + sp8(b >> 7)}"
    if op == "frame_absorb":
        st = bytes.fromhex(toks[1])
        tag = int(toks[2])
        dat = bytes.fromhex(toks[3])
        return (st + struct.pack("<BQ", tag, len(dat)) + dat).hex()
    if op == "frame_sks_step":
        br = int(toks[1])
        salt = bytes.fromhex(toks[2])
        step = int(toks[3])
        y = bytes.fromhex(toks[4])
        return (bytes([0x10 + br]) + salt + struct.pack("<I", step) + y).hex()
    if op == "bchks_line48":
        n, r, sq, m = int(toks[1]), int(toks[2]), int(toks[3]), int(toks[4])
        return str(vw.bchks25_line_num48(n, r, sq, m))
    if op == "bitgkr_polys":
        x = int(toks[1])
        return f"{vw.eval_b1_fp(x)} {vw.eval_b2_fp(x)} {vw.eval_r8_fp(x)}"
    if op == "bitgkr_gates":
        x, y, z = int(toks[1]), int(toks[2]), int(toks[3])
        return f"{vw.gate_xor3_fp(x, y, z)} {vw.gate_ch_fp(x, y, z)} {vw.gate_maj_fp(x, y, z)}"
    raise ValueError(f"unsupported op {op}")


def build_vectors(seed: int = 0xB1932) -> list[str]:
    rng = random.Random(seed)
    cmds: list[str] = []

    # 1. Barrett multiplication: boundary pairs + 300 random pairs
    edges = [0, 1, 2, 3, P - 3, P - 2, P - 1, 1 << 24, (1 << 24) - 1, P // 2]
    for a in edges:
        for b in edges:
            cmds.append(f"barrett_mul {a} {b}")
    for _ in range(300):
        cmds.append(f"barrett_mul {rng.randrange(P)} {rng.randrange(P)}")

    # 2. Fp5, Fp6, Fp7 multiplication (200 each) + Frobenius (100 each)
    for _ in range(200):
        a = [rng.randrange(P) for _ in range(5)]
        b = [rng.randrange(P) for _ in range(5)]
        cmds.append("fp5_mul " + " ".join(map(str, a + b)))
    for _ in range(200):
        a = [rng.randrange(P) for _ in range(6)]
        b = [rng.randrange(P) for _ in range(6)]
        cmds.append("fp6_mul " + " ".join(map(str, a + b)))
    for _ in range(100):
        a = [rng.randrange(P) for _ in range(6)]
        cmds.append("fp6_frob " + " ".join(map(str, a)))
    for _ in range(200):
        a = [rng.randrange(P) for _ in range(7)]
        b = [rng.randrange(P) for _ in range(7)]
        cmds.append("fp7_mul " + " ".join(map(str, a + b)))
    for _ in range(100):
        a = [rng.randrange(P) for _ in range(7)]
        cmds.append("fp7_frob " + " ".join(map(str, a)))

    # 3. Exhaustive 256-byte SHA-512 sparse base-4 fusion (`sp8`, `h27`, `h17`)
    for b in range(256):
        cmds.append(f"sp8_fusion {b}")

    # 4. Transcript framing & 144-bit state-salted 55-byte SKS-FS step framing (100 vectors)
    for _ in range(50):
        st = rng.randbytes(32).hex()
        tag = rng.randrange(3, 256)
        dat = rng.randbytes(rng.choice([1, 4, 20, 32, 64])).hex()
        cmds.append(f"frame_absorb {st} {tag} {dat}")
    for _ in range(50):
        br = rng.randrange(64)
        salt = rng.randbytes(18).hex()
        step = rng.randrange(1 << 32)
        y = rng.randbytes(32).hex()
        cmds.append(f"frame_sks_step {br} {salt} {step} {y}")

    # 5. Exact BCHKS25 Theorem 1.5 division-free numerator (real protocol params + random)
    real_cases = [
        (64 << 23, 64 << 5, 46, 6),
        (64 << 20, 64 << 8, 128, 5),
        (64 << 23, 64 << 5, 46, 4),
        (49 << 17, 49 << 4, 28, 8),
    ]
    for n, r, sq, m in real_cases:
        cmds.append(f"bchks_line48 {n} {r} {sq} {m}")
    for _ in range(46):
        n = rng.randrange(1 << 10, 1 << 29)
        r = rng.randrange(4, 1 << 16)
        sq = vw.isqrt_ceil(r)
        m = rng.randrange(3, 12)
        cmds.append(f"bchks_line48 {n} {r} {sq} {m}")

    # 6. 3-Bit SHA Bit-GKR Lagrange polynomials (`b1`, `b2`, `range8`) & Sumcheck A gates (`xor3`, `ch`, `maj`)
    for x in range(8):
        cmds.append(f"bitgkr_polys {x}")
    for _ in range(100):
        cmds.append(f"bitgkr_polys {rng.randrange(P)}")
    for x in (0, 1):
        for y in (0, 1):
            for z in (0, 1):
                cmds.append(f"bitgkr_gates {x} {y} {z}")
    for _ in range(100):
        cmds.append(f"bitgkr_gates {rng.randrange(P)} {rng.randrange(P)} {rng.randrange(P)}")

    return cmds


def run_batch(exe: list[str], cmds: list[str]) -> list[str]:
    payload = "\n".join(cmds) + "\nquit\n"
    res = subprocess.run(exe, input=payload, text=True, capture_output=True, check=True)
    lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
    if len(lines) != len(cmds):
        raise RuntimeError(f"{exe}: expected {len(cmds)} replies, got {len(lines)}")
    return lines


def main() -> None:
    ap = argparse.ArgumentParser(description="3-Way Lean 4 <-> Rust <-> Python Refinement Oracle Gate")
    ap.add_argument("--lean-oracle", default=str(ROOT / ".lake" / "build" / "bin" / "refinement-oracle"))
    ap.add_argument("--rust-bin", default=str(ROOT / "rust" / "target" / "release" / "bip32-pq-opt"))
    args = ap.parse_args()

    if not Path(args.lean_oracle).is_file():
        subprocess.run(["lake", "build", "refinement-oracle"], cwd=ROOT, check=True)

    t0 = time.perf_counter()
    cmds = build_vectors()
    lean_out = run_batch([args.lean_oracle], cmds)
    rust_out = run_batch([args.rust_bin, "oracle-eval"], cmds)
    py_out = [py_eval(c) for c in cmds]

    for i, (cmd, lo, ro, po) in enumerate(zip(cmds, lean_out, rust_out, py_out)):
        if lo.startswith("ERR") or ro.startswith("ERR"):
            raise AssertionError(f"Oracle error on vector {i} (`{cmd}`): lean={lo!r}, rust={ro!r}")
        if not (lo == ro == po):
            raise AssertionError(
                f"3-WAY MISMATCH on vector {i} (`{cmd}`):\n  Lean  : {lo}\n  Rust  : {ro}\n  Python: {po}"
            )

    dt_ms = (time.perf_counter() - t0) * 1000.0
    print(
        f"3-Way Refinement Oracle PASS: {len(cmds)} vectors bit-exact across "
        f"Lean 4 <-> Rust <-> Python in {dt_ms:.1f} ms"
    )


if __name__ == "__main__":
    main()
