#!/usr/bin/env python3
"""
Ultra-fast single-process verification & optimization loop for bip32-pq-zkp (P0-A).

Modes:
  ./scripts/loop.sh            Fast incremental inner loop (~200-500ms warm!)
                               - Uses Rust `[profile.fast]` (O3, no LTO -> ~150ms incremental rebuild)
                               - Uses cached G table (<0.5ms) & cached M5 Pro HW SHA-256 calibration
                               - Auto-emits `Bip32PqLean/GeneratedCert.lean` only on changes
                               - Skips untouched Z3 / Lean stages via SHA-256 content-hash cache
  ./scripts/loop.sh --strict   Full uncached verification gate:
                               - Rust `--release` (thin LTO) + live 18-core FEAT_SHA256 benchmark
                               - All 10 official BIP-86 reference double-and-add cross-checks
                               - Forced Z3 SMT + full Lean 4 build + single-pass Axiom Audit
  ./scripts/loop.sh --log      Appends structured metrics to `benchmarks/history.jsonl`
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CACHE_FILE = ROOT / ".cache" / "stage_hashes.json"


def hash_files(paths):
    h = hashlib.sha256()
    for p in sorted(paths):
        p = Path(p)
        if p.is_file():
            h.update(str(p.relative_to(ROOT)).encode())
            h.update(b"\0")
            h.update(p.read_bytes())
    return h.hexdigest()


def load_cache():
    if CACHE_FILE.exists():
        try:
            return json.loads(CACHE_FILE.read_text())
        except Exception:
            return {}
    return {}


def save_cache(data):
    CACHE_FILE.parent.mkdir(parents=True, exist_ok=True)
    CACHE_FILE.write_text(json.dumps(data, indent=2))


def run_cmd(cmd, env=None):
    return subprocess.run(cmd, cwd=ROOT, env=env, text=True, capture_output=True)


def main():
    args = set(sys.argv[1:])
    strict = "--strict" in args
    do_log = "--log" in args
    t_total0 = time.perf_counter()
    cache = {} if strict else load_cache()

    # [1/3] Rust build + Tier-0 execution (profile.fast for inner loop, release for --strict)
    t0 = time.perf_counter()
    env = os.environ.copy()
    env["RUSTFLAGS"] = "-C target-cpu=native"
    profile_args = ["--release"] if strict else ["--profile", "fast"]
    bin_path = ROOT / "rust" / "target" / ("release" if strict else "fast") / "bip32-pq-opt"

    build_res = run_cmd(
        ["cargo", "build", "--manifest-path", "rust/Cargo.toml", "--quiet"] + profile_args,
        env=env,
    )
    if build_res.returncode != 0:
        print(build_res.stdout + build_res.stderr, file=sys.stderr)
        sys.exit(build_res.returncode)

    run_args = [str(bin_path), "--emit-lean", "Bip32PqLean/GeneratedCert.lean"]
    if strict:
        run_args.append("--strict")
    tier0_res = run_cmd(run_args)
    if tier0_res.returncode != 0:
        print(tier0_res.stdout + tier0_res.stderr, file=sys.stderr)
        sys.exit(tier0_res.returncode)
    rust_ms = (time.perf_counter() - t0) * 1000.0
    print(tier0_res.stdout.rstrip())

    # [2/3] Z3 SMT gate (content-hash cached in fast mode, forced in --strict)
    t1 = time.perf_counter()
    z3_hash = hash_files([ROOT / "scripts" / "z3_check.py"])
    if not strict and cache.get("z3") == z3_hash:
        z3_ms = (time.perf_counter() - t1) * 1000.0
        print(f"\n>>> [Z3 SMT Gate] PASS (cached, unchanged) in {z3_ms:.1f} ms")
    else:
        z3_res = run_cmd(["python3", "scripts/z3_check.py"])
        if z3_res.returncode != 0:
            print(z3_res.stdout + z3_res.stderr, file=sys.stderr)
            sys.exit(z3_res.returncode)
        z3_ms = (time.perf_counter() - t1) * 1000.0
        print(f"\n>>> [Z3 SMT Gate] {z3_res.stdout.strip()}")
        cache["z3"] = z3_hash

    # [3/3] Pure Lean 4 build + SINGLE-PASS Axiom Audit (no duplicate lean invocation!)
    t2 = time.perf_counter()
    lean_files = list((ROOT / "Bip32PqLean").glob("*.lean")) + [
        ROOT / "Bip32PqLean.lean",
        ROOT / "lakefile.lean",
        ROOT / "lean-toolchain",
    ]
    lean_hash = hash_files(lean_files)
    if not strict and cache.get("lean") == lean_hash and cache.get("lean_theorems"):
        n_theorems = cache["lean_theorems"]
        lean_ms = (time.perf_counter() - t2) * 1000.0
        print(
            f">>> [Lean 4 + Axiom Audit] PASS ({n_theorems} theorems, zero sorry, cached) in {lean_ms:.1f} ms"
        )
    else:
        lake_res = run_cmd(["lake", "build"])
        combined = lake_res.stdout + "\n" + lake_res.stderr
        if lake_res.returncode != 0:
            print(combined, file=sys.stderr)
            sys.exit(lake_res.returncode)
        # Lake replays AxiomCheck's `#print axioms` directly into output (or if clean cached, check it)
        if re.search(r"sorryAx|ofReduceBool|Lean\.trustCompiler", combined):
            print("AXIOM AUDIT FAILED!\n" + combined, file=sys.stderr)
            sys.exit(1)
        n_theorems = len(re.findall(r"depends on axioms|does not depend on any axioms", combined))
        if n_theorems == 0:
            # Fallback only if Lake had zero output for AxiomCheck
            ax_res = run_cmd(["lake", "env", "lean", "Bip32PqLean/AxiomCheck.lean"])
            ax_out = ax_res.stdout + "\n" + ax_res.stderr
            if ax_res.returncode != 0 or re.search(r"sorryAx|ofReduceBool|Lean\.trustCompiler", ax_out):
                print("AXIOM AUDIT FAILED!\n" + ax_out, file=sys.stderr)
                sys.exit(1)
            n_theorems = len(re.findall(r"depends on axioms|does not depend on any axioms", ax_out))
        lean_ms = (time.perf_counter() - t2) * 1000.0
        print(
            f">>> [Lean 4 + Axiom Audit] PASS ({n_theorems} theorems, zero sorry, zero native_decide) in {lean_ms:.1f} ms"
        )
        cache["lean"] = lean_hash
        cache["lean_theorems"] = n_theorems

    save_cache(cache)
    total_ms = (time.perf_counter() - t_total0) * 1000.0
    mode_tag = "STRICT" if strict else "FAST"
    print("=" * 72)
    print(
        f"ALL GATES PASSED [{mode_tag}] in {total_ms:.1f} ms "
        f"(Rust+Opt: {rust_ms:.1f}ms | Z3: {z3_ms:.1f}ms | Lean+Axioms: {lean_ms:.1f}ms)"
    )
    print("=" * 72)

    if do_log:
        m = re.search(r"JSON_SUMMARY=(\{.*\})", tier0_res.stdout)
        if m:
            (ROOT / "benchmarks").mkdir(parents=True, exist_ok=True)
            rec = {
                "ts": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                "mode": mode_tag,
                "total_ms": round(total_ms, 1),
                "rust_ms": round(rust_ms, 1),
                "z3_ms": round(z3_ms, 1),
                "lean_ms": round(lean_ms, 1),
                "axioms_checked": n_theorems,
                "metrics": json.loads(m.group(1)),
            }
            with open(ROOT / "benchmarks" / "history.jsonl", "a") as f:
                f.write(json.dumps(rec) + "\n")
            print("Logged run to benchmarks/history.jsonl")


if __name__ == "__main__":
    main()
