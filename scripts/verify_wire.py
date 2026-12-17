#!/usr/bin/env python3
"""
Independent Zero-Dependency Pure-Python 3 Cross-Verifier for `bip32-pq-opt`.

Independently verifies 100% of real `proof.bin` + `claim.json` + `vk.bin` (`BPQVK004`)
artifacts using ONLY Python 3 standard library modules (`hashlib`, `json`, `struct`, `array`,
`concurrent.futures`, `argparse`, `subprocess`, `tempfile`, `pathlib`, `time`, `sys`).

Covers ALL lanes & profiles:
  - Claim v1/v2 BIP-86 Taproot (`roasbeef/bip32-pq-zkp` compatible)
  - Claim v3 Legacy Reused-Address Lanes (`bip44`, `bip49`, `bip84`) + plaintext `Hash160` & scriptPubKey check
  - Claim v3 Native Multi-UTXO Same-Seed Batching (`batch-bip86`, `batch-bip44/49/84`) + `outputs_merkle_root` check
  - Claim v3 Opt-In Post-ECC-Disabled Reduced Lanes (`leaf-scalar`, `hardened-xpriv`, `hardened-xpub`, flag `0x08`,
    strictly rejected unless `--allow-post-ecc-reduced` is explicitly passed!)
  - Legacy `v7` profiles (`pq100`, `cl128`, `cap128` over `Fp5+Fp5`) AND Strict-QROM `v7` profiles
    (`pq100-strict` `Fp6+Fp7`, `nist64` / `nist64-224` `Fp5+Fp6`, dynamic Bit-GKR, `log_w >= 17`, 10-part BCHKS25)

Usage:
  python3 scripts/verify_wire.py --proof proof.bin --claim claim.json --vk vk.bin
  python3 scripts/verify_wire.py --selftest [--bin ./rust/target/release/bip32-pq-opt]
"""
from __future__ import annotations

import argparse
from array import array
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple

# ============================================================================
# 1. KoalaBear Prime Field F_p & Irreducible Extensions (Fp5, Fp6, Fp7)
# ============================================================================

KOALA_P = 0x7F000001
KOALA_W24 = 0x6AC49F88
KOALA_W = 3
INV_TWO = (KOALA_P + 1) // 2
LOGUP_DENOM_BOUND = 70_000
LOGUP_BOT_K = 5
LOGUP_BOT_DEG = 5
LOGUP_UP_K = 4
LOGUP_UP_DEG = 4
SC1_DEG = 2
LOGUP_BLIND_BUCKETS = 8
LOGUP_BLIND_PAIRS = 20
SC1_A0_EXTRA_SPLITS = 19
SC1_A0_STRIDE = 13

# 3-Bit SHA-512 / SHA-256 Virtual Bit-GKR invariant constants (log_r & scb_vars are dynamic per schedule!)
B1_COEFFS = (0, 913159900, 1550680791, 911468866, 1657216113, 414304029, 2118869175, 957126858)
B2_COEFFS = (0, 1303789407, 1805181852, 917387481, 1361284670, 1236993456, 29593145, 1868595721)
BITGKR_LOG_K = 6
BITGKR_N_BITS = 1 << BITGKR_LOG_K
BITGKR_NUM_STREAMS = 18
BITGKR_BLIND_ROWS = 7
BITGKR_D_BLIND_LEN = 128

CLAIM_V3_FLAG_FULL_ZK = 1 << 0
CLAIM_V3_FLAG_SPEND_V2 = 1 << 1
CLAIM_V3_FLAG_BATCH = 1 << 2
CLAIM_V3_FLAG_POST_ECC_REDUCED = 1 << 3

LANE_META = {
    0: ("bip86", 32, False),
    1: ("bip44", 33, False),
    2: ("bip49", 33, False),
    3: ("bip84", 33, False),
    4: ("batch-bip86", 32, False),
    5: ("batch-bip44", 33, False),
    6: ("batch-bip49", 33, False),
    7: ("batch-bip84", 33, False),
    16: ("leaf-scalar", 32, True),
    17: ("hardened-xpriv", 64, True),
    18: ("hardened-xpub", 65, True),
}

# Pure-Python RIPEMD-160 (stdlib-only; OpenSSL 3 disables ripemd160 in hashlib by default!)
_RMD_RL = (
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
    3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
    1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
    4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
)
_RMD_RR = (
    5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
    6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
    15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
    8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
    12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
)
_RMD_SL = (
    11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
    7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
    11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
    11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
    9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6,
)
_RMD_SR = (
    8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
    9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
    9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
    15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
    8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11,
)


def _rol32(x: int, s: int) -> int:
    x &= 0xFFFFFFFF
    return ((x << s) | (x >> (32 - s))) & 0xFFFFFFFF


def ripemd160_bytes(msg: bytes) -> bytes:
    h = [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]
    padded = msg + b"\x80"
    while (len(padded) % 64) != 56:
        padded += b"\x00"
    padded += struct.pack("<Q", len(msg) * 8)
    for off in range(0, len(padded), 64):
        x = struct.unpack_from("<16I", padded, off)
        al, bl, cl, dl, el = h
        ar, br, cr, dr, er = h
        for j in range(80):
            if j < 16:
                fl, kl = bl ^ cl ^ dl, 0x00000000
                fr, kr = br ^ (cr | (~dr & 0xFFFFFFFF)), 0x50A28BE6
            elif j < 32:
                fl, kl = (bl & cl) | ((~bl & 0xFFFFFFFF) & dl), 0x5A827999
                fr, kr = (br & dr) | (cr & (~dr & 0xFFFFFFFF)), 0x5C4DD124
            elif j < 48:
                fl, kl = (bl | (~cl & 0xFFFFFFFF)) ^ dl, 0x6ED9EBA1
                fr, kr = (br | (~cr & 0xFFFFFFFF)) ^ dr, 0x6D703EF3
            elif j < 64:
                fl, kl = (bl & dl) | (cl & (~dl & 0xFFFFFFFF)), 0x8F1BBCDC
                fr, kr = (br & cr) | ((~br & 0xFFFFFFFF) & dr), 0x7A6D76E9
            else:
                fl, kl = bl ^ (cl | (~dl & 0xFFFFFFFF)), 0xA953FD4E
                fr, kr = br ^ cr ^ dr, 0x00000000
            tl = (_rol32(al + fl + x[_RMD_RL[j]] + kl, _RMD_SL[j]) + el) & 0xFFFFFFFF
            al, el, dl, cl, bl = el, dl, _rol32(cl, 10), bl, tl
            tr = (_rol32(ar + fr + x[_RMD_RR[j]] + kr, _RMD_SR[j]) + er) & 0xFFFFFFFF
            ar, er, dr, cr, br = er, dr, _rol32(cr, 10), br, tr
        t = (h[1] + cl + dr) & 0xFFFFFFFF
        h = [
            t,
            (h[2] + dl + er) & 0xFFFFFFFF,
            (h[3] + el + ar) & 0xFFFFFFFF,
            (h[4] + al + br) & 0xFFFFFFFF,
            (h[0] + bl + cr) & 0xFFFFFFFF,
        ]
    return struct.pack("<5I", *h)


def hash160_bytes(data: bytes) -> bytes:
    return ripemd160_bytes(hashlib.sha256(data).digest())


def legacy_script_pubkey(purpose: int, pubkey33: bytes) -> bytes:
    h160 = hash160_bytes(pubkey33)
    if purpose == 44:
        return b"\x76\xa9\x14" + h160 + b"\x88\xac"
    if purpose == 49:
        sh = hash160_bytes(b"\x00\x14" + h160)
        return b"\xa9\x14" + sh + b"\x87"
    if purpose == 84:
        return b"\x00\x14" + h160
    raise ValueError(f"unsupported legacy purpose {purpose}")


def compute_outputs_merkle_root(outputs: Sequence[bytes]) -> bytes:
    level = [
        hashlib.sha256(b"bip32-pq-zkp:output-leaf:v1" + struct.pack("<I", i) + out).digest()
        for i, out in enumerate(outputs)
    ]
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level), 2):
            left = level[i]
            right = level[i + 1] if i + 1 < len(level) else left
            nxt.append(hashlib.sha256(b"bip32-pq-zkp:output-node:v1" + left + right).digest())
        level = nxt
    return level[0]


def fp_inv(a: int) -> int:
    a %= KOALA_P
    if a == 0:
        raise ValueError("division by zero in KoalaBear Fp")
    return pow(a, KOALA_P - 2, KOALA_P)


def two_adic_root(log_n: int) -> int:
    assert 0 <= log_n <= 24
    w = KOALA_W24
    for _ in range(log_n, 24):
        w = (w * w) % KOALA_P
    return w


def bit_reverse(x: int, bits: int) -> int:
    r = 0
    for _ in range(bits):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


# Irreducible defining polynomials:
#   Fp5: X^5 + X^2 - 1
#   Fp6: X^6 + X^3 + 1
#   Fp7: X^7 + X^3 + X + 1
EXT_MOD_POLYS = {
    5: (KOALA_P - 1, 0, 1, 0, 0, 1),
    6: (1, 0, 0, 1, 0, 0, 1),
    7: (1, 1, 0, 1, 0, 0, 0, 1),
}


class ExtFieldOps:
    """Exact arithmetic for KoalaBear extensions `Fp5`, `Fp6`, `Fp7` represented as `tuple[int, ...]`."""

    def __init__(self, deg: int):
        assert deg in (5, 6, 7)
        self.deg = deg
        self.zero = (0,) * deg
        self.one = (1,) + (0,) * (deg - 1)
        self.two = (2,) + (0,) * (deg - 1)
        self.mod_poly = list(EXT_MOD_POLYS[deg])

    def from_fp(self, v: int) -> Tuple[int, ...]:
        return (v % KOALA_P,) + (0,) * (self.deg - 1)

    def is_base_field(self, a: Tuple[int, ...]) -> bool:
        for i in range(1, self.deg):
            if a[i] != 0:
                return False
        return True

    def add(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        P = KOALA_P
        return tuple((x + y) % P for x, y in zip(a, b))

    def sub(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        P = KOALA_P
        return tuple((x - y) % P for x, y in zip(a, b))

    def neg(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        P = KOALA_P
        return tuple((P - x) % P for x in a)

    def scale_fp(self, a: Tuple[int, ...], s: int) -> Tuple[int, ...]:
        P = KOALA_P
        s %= P
        return tuple((x * s) % P for x in a)

    def mul(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
        P = KOALA_P
        if self.deg == 5:
            a0, a1, a2, a3, a4 = a
            b0, b1, b2, b3, b4 = b
            d0 = a0 * b0
            d1 = a0 * b1 + a1 * b0
            d2 = a0 * b2 + a1 * b1 + a2 * b0
            d3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
            d4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
            d5 = a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1
            d6 = a2 * b4 + a3 * b3 + a4 * b2
            d7 = a3 * b4 + a4 * b3
            d8 = a4 * b4
            return (
                (d0 + d5 - d8) % P,
                (d1 + d6) % P,
                (d2 - d5 + d7 + d8) % P,
                (d3 - d6 + d8) % P,
                (d4 - d7) % P,
            )
        if self.deg == 6:
            a0, a1, a2, a3, a4, a5 = a
            b0, b1, b2, b3, b4, b5 = b
            t0 = a0 * b0
            t1 = a0 * b1 + a1 * b0
            t2 = a0 * b2 + a1 * b1 + a2 * b0
            t3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
            t4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
            t5 = a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0
            t6 = a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1
            t7 = a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2
            t8 = a3 * b5 + a4 * b4 + a5 * b3
            t9 = a4 * b5 + a5 * b4
            t10 = a5 * b5
            return (
                (t0 + t9 - t6) % P,
                (t1 + t10 - t7) % P,
                (t2 - t8) % P,
                (t3 - t6) % P,
                (t4 - t7) % P,
                (t5 - t8) % P,
            )
        # deg == 7: X^7 + X^3 + X + 1
        a0, a1, a2, a3, a4, a5, a6 = a
        b0, b1, b2, b3, b4, b5, b6 = b
        t0 = a0 * b0
        t1 = a0 * b1 + a1 * b0
        t2 = a0 * b2 + a1 * b1 + a2 * b0
        t3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
        t4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
        t5 = a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0
        t6 = a0 * b6 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1 + a6 * b0
        t7 = a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 + a6 * b1
        t8 = a2 * b6 + a3 * b5 + a4 * b4 + a5 * b3 + a6 * b2
        t9 = a3 * b6 + a4 * b5 + a5 * b4 + a6 * b3
        t10 = a4 * b6 + a5 * b5 + a6 * b4
        t11 = a5 * b6 + a6 * b5
        t12 = a6 * b6
        return (
            (t0 + t11 - t7) % P,
            (t1 + t11 + t12 - t7 - t8) % P,
            (t2 + t12 - t8 - t9) % P,
            (t3 + t11 - t7 - t9 - t10) % P,
            (t4 + t12 - t8 - t10 - t11) % P,
            (t5 - t9 - t11 - t12) % P,
            (t6 - t10 - t12) % P,
        )

    def sq(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        return self.mul(a, a)

    def inv(self, a: Tuple[int, ...]) -> Tuple[int, ...]:
        # Exact extended Euclidean algorithm in F_p[X] / (mod_poly(X))
        P = KOALA_P

        def trim(p: List[int]) -> List[int]:
            while p and p[-1] % P == 0:
                p.pop()
            return [x % P for x in p]

        r0 = trim(self.mod_poly[:])
        r1 = trim(list(a))
        if not r1:
            raise ValueError(f"division by zero in Fp{self.deg}")
        t0 = [0]
        t1 = [1]
        while r1:
            # polynomial division r0 = q * r1 + rem
            rem = r0[:]
            d1 = len(r1) - 1
            inv_lc = fp_inv(r1[-1])
            q = [0] * max(0, len(r0) - d1)
            while len(rem) - 1 >= d1 and rem:
                shift = len(rem) - 1 - d1
                coef = (rem[-1] * inv_lc) % P
                q[shift] = coef
                for i in range(d1 + 1):
                    rem[shift + i] = (rem[shift + i] - coef * r1[i]) % P
                trim(rem)
            # t_next = t0 - q * t1
            qt1 = [0] * (len(q) + len(t1))
            for i, qi in enumerate(q):
                if qi:
                    for j, tj in enumerate(t1):
                        qt1[i + j] = (qt1[i + j] + qi * tj) % P
            m_len = max(len(t0), len(qt1))
            t_next = [((t0[i] if i < len(t0) else 0) - (qt1[i] if i < len(qt1) else 0)) % P for i in range(m_len)]
            r0, r1 = r1, rem
            t0, t1 = t1, trim(t_next)
        if len(r0) != 1:
            raise ValueError("non-invertible extension element (reducible modulus!)")
        inv_c = fp_inv(r0[0])
        res = [(t0[i] * inv_c) % P if i < len(t0) else 0 for i in range(self.deg)]
        return tuple(res)

    def mul_tensor_poly(
        self, a: Sequence[Tuple[int, ...]], b: Sequence[Tuple[int, ...]], P_ops: "ExtFieldOps"
    ) -> List[Tuple[int, ...]]:
        """Exact multiplication in the tensor-product algebra `P[X] / (f_G(X))` (`len(a) == len(b) == self.deg`)."""
        deg = self.deg
        t = [P_ops.zero] * (2 * deg - 1)
        for i in range(deg):
            ai = a[i]
            if ai == P_ops.zero:
                continue
            for j in range(deg):
                bj = b[j]
                if bj != P_ops.zero:
                    t[i + j] = P_ops.add(t[i + j], P_ops.mul(ai, bj))
        add, sub = P_ops.add, P_ops.sub
        if deg == 5:
            return [
                sub(add(t[0], t[5]), t[8]),
                add(t[1], t[6]),
                add(add(sub(t[2], t[5]), t[7]), t[8]),
                add(sub(t[3], t[6]), t[8]),
                sub(t[4], t[7]),
            ]
        if deg == 6:
            return [
                sub(add(t[0], t[9]), t[6]),
                sub(add(t[1], t[10]), t[7]),
                sub(t[2], t[8]),
                sub(t[3], t[6]),
                sub(t[4], t[7]),
                sub(t[5], t[8]),
            ]
        return [
            sub(add(t[0], t[11]), t[7]),
            sub(sub(add(add(t[1], t[11]), t[12]), t[7]), t[8]),
            sub(sub(add(t[2], t[12]), t[8]), t[9]),
            sub(sub(sub(add(t[3], t[11]), t[7]), t[9]), t[10]),
            sub(sub(sub(add(t[4], t[12]), t[8]), t[10]), t[11]),
            sub(sub(sub(t[5], t[9]), t[11]), t[12]),
            sub(sub(t[6], t[10]), t[12]),
        ]


EXT_OPS = {5: ExtFieldOps(5), 6: ExtFieldOps(6), 7: ExtFieldOps(7)}


def eval_b1_fp(x: int) -> int:
    P = KOALA_P
    x %= P
    acc = B1_COEFFS[7]
    for i in range(6, 0, -1):
        acc = (acc * x + B1_COEFFS[i]) % P
    return (acc * x) % P


def eval_b2_fp(x: int) -> int:
    P = KOALA_P
    x %= P
    acc = B2_COEFFS[7]
    for i in range(6, 0, -1):
        acc = (acc * x + B2_COEFFS[i]) % P
    return (acc * x) % P


def eval_r8_fp(x: int) -> int:
    P = KOALA_P
    x %= P
    acc = x
    for v in range(1, 8):
        acc = (acc * (x - v)) % P
    return acc


def gate_xor3_fp(x: int, y: int, z: int) -> int:
    P = KOALA_P
    xy = (x * y) % P
    s2 = (x + y - 2 * xy) % P
    s2z = (s2 * z) % P
    return (s2 + z - 2 * s2z) % P


def gate_ch_fp(e: int, f: int, g: int) -> int:
    return (g + e * (f - g)) % KOALA_P


def gate_maj_fp(a: int, b: int, c: int) -> int:
    P = KOALA_P
    ab = (a * b) % P
    return (ab + c * (a + b - 2 * ab)) % P


def eval_b1_ext(x: Tuple[int, ...], ops: ExtFieldOps) -> Tuple[int, ...]:
    acc = ops.from_fp(B1_COEFFS[7])
    for i in range(6, 0, -1):
        acc = ops.add(ops.mul(acc, x), ops.from_fp(B1_COEFFS[i]))
    return ops.mul(acc, x)


def eval_b2_ext(x: Tuple[int, ...], ops: ExtFieldOps) -> Tuple[int, ...]:
    acc = ops.from_fp(B2_COEFFS[7])
    for i in range(6, 0, -1):
        acc = ops.add(ops.mul(acc, x), ops.from_fp(B2_COEFFS[i]))
    return ops.mul(acc, x)


def eval_r8_ext(x: Tuple[int, ...], ops: ExtFieldOps) -> Tuple[int, ...]:
    x1 = ops.sub(x, ops.one)
    x2 = ops.sub(x, ops.two)
    x3 = ops.sub(x, ops.from_fp(3))
    x4 = ops.sub(x, ops.from_fp(4))
    x5 = ops.sub(x, ops.from_fp(5))
    x6 = ops.sub(x, ops.from_fp(6))
    x7 = ops.sub(x, ops.from_fp(7))
    return ops.mul(ops.mul(ops.mul(x, x1), ops.mul(x2, x3)), ops.mul(ops.mul(x4, x5), ops.mul(x6, x7)))


def gate_xor3_ext(x: Tuple[int, ...], y: Tuple[int, ...], z: Tuple[int, ...], ops: ExtFieldOps) -> Tuple[int, ...]:
    xy = ops.mul(x, y)
    s2 = ops.sub(ops.add(x, y), ops.add(xy, xy))
    s2z = ops.mul(s2, z)
    return ops.sub(ops.add(s2, z), ops.add(s2z, s2z))


def gate_ch_ext(e: Tuple[int, ...], f: Tuple[int, ...], g: Tuple[int, ...], ops: ExtFieldOps) -> Tuple[int, ...]:
    return ops.add(g, ops.mul(e, ops.sub(f, g)))


def gate_maj_ext(a: Tuple[int, ...], b: Tuple[int, ...], c: Tuple[int, ...], ops: ExtFieldOps) -> Tuple[int, ...]:
    ab = ops.mul(a, b)
    return ops.add(ab, ops.mul(c, ops.sub(ops.add(a, b), ops.add(ab, ab))))


def pack_fp_slice(elems: Sequence[int]) -> bytes:
    out = bytearray()
    acc = 0
    bits = 0
    for e in elems:
        acc |= (e & 0x7FFFFFFF) << bits
        bits += 31
        while bits >= 8:
            out.append(acc & 0xFF)
            acc >>= 8
            bits -= 8
    if bits > 0:
        out.append(acc & 0xFF)
    return bytes(out)


def unpack_fp_slice(data: bytes, offset: int, count: int) -> Tuple[List[int], int]:
    need_bytes = (count * 31 + 7) // 8
    if offset + need_bytes > len(data):
        raise ValueError("proof EOF while unpacking 31-bit Fp slice")
    out = [0] * count
    acc = 0
    bits = 0
    pos = offset
    P = KOALA_P
    for i in range(count):
        while bits < 31:
            acc |= data[pos] << bits
            pos += 1
            bits += 8
        v = acc & 0x7FFFFFFF
        if v >= P:
            raise ValueError(f"non-canonical KoalaBear field element {v} >= p")
        out[i] = v
        acc >>= 31
        bits -= 31
    if acc != 0:
        raise ValueError("nonzero padding bits in packed Fp slice (malleable encoding)")
    return out, offset + need_bytes


def pack_ext_slice(elems: Sequence[Tuple[int, ...]]) -> bytes:
    flat: List[int] = []
    for e in elems:
        flat.extend(e)
    return pack_fp_slice(flat)


def unpack_ext_slice(data: bytes, offset: int, count: int, deg: int) -> Tuple[List[Tuple[int, ...]], int]:
    flat, new_off = unpack_fp_slice(data, offset, count * deg)
    return [tuple(flat[i * deg : (i + 1) * deg]) for i in range(count)], new_off


# ============================================================================
# 2. Custom-IV Davies-Meyer SHA-256 (`MERKLE_NODE_IV`) & General Octopus Merkle
# ============================================================================

SHA256_K = (
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
    0xA2BFE8A1, 0xA81A664B, 0xC24B8B70, 0xC76C51A3, 0xD192E819, 0xD6990624, 0xF40E3585, 0x106AA070,
    0x19A4C116, 0x1E376C08, 0x2748774C, 0x34B0BCB5, 0x391C0CB3, 0x4ED8AA4A, 0x5B9CCA4F, 0x682E6FF3,
    0x748F82EE, 0x78A5636F, 0x84C87814, 0x8CC70208, 0x90BEFFFA, 0xA4506CEB, 0xBEF9A3F7, 0xC67178F2,
)

MERKLE_NODE_IV = struct.unpack(
    ">8I", hashlib.sha256(b"bip32-pq-opt/WHIR/MerkleNode/IV/v1").digest()
)
assert MERKLE_NODE_IV == (
    0x38728D92, 0xCBE8B6A3, 0xD68E0F4D, 0x11A6B3C7,
    0x1485365C, 0x7EFE1C7B, 0xF01B6D9C, 0x2BEFF81E,
)


def sha256_compress_custom_iv(iv: Tuple[int, ...], block64: bytes) -> bytes:
    w = list(struct.unpack(">16I", block64)) + [0] * 48
    for i in range(16, 64):
        w15 = w[i - 15]
        s0 = ((w15 >> 7) | (w15 << 25)) ^ ((w15 >> 18) | (w15 << 14)) ^ (w15 >> 3)
        w2 = w[i - 2]
        s1 = ((w2 >> 17) | (w2 << 15)) ^ ((w2 >> 19) | (w2 << 13)) ^ (w2 >> 10)
        w[i] = (w[i - 16] + s0 + w[i - 7] + s1) & 0xFFFFFFFF
    a, b, c, d, e, f, g, h = iv
    K = SHA256_K
    for i in range(64):
        S1 = ((e >> 6) | (e << 26)) ^ ((e >> 11) | (e << 21)) ^ ((e >> 25) | (e << 7))
        ch = (e & f) ^ ((~e) & g)
        t1 = (h + S1 + ch + K[i] + w[i]) & 0xFFFFFFFF
        S0 = ((a >> 2) | (a << 30)) ^ ((a >> 13) | (a << 19)) ^ ((a >> 22) | (a << 10))
        maj = (a & b) ^ (a & c) ^ (b & c)
        t2 = (S0 + maj) & 0xFFFFFFFF
        h = g
        g = f
        f = e
        e = (d + t1) & 0xFFFFFFFF
        d = c
        c = b
        b = a
        a = (t1 + t2) & 0xFFFFFFFF
    return struct.pack(
        ">8I",
        (iv[0] + a) & 0xFFFFFFFF,
        (iv[1] + b) & 0xFFFFFFFF,
        (iv[2] + c) & 0xFFFFFFFF,
        (iv[3] + d) & 0xFFFFFFFF,
        (iv[4] + e) & 0xFFFFFFFF,
        (iv[5] + f) & 0xFFFFFFFF,
        (iv[6] + g) & 0xFFFFFFFF,
        (iv[7] + h) & 0xFFFFFFFF,
    )


def hash_leaf(domain_tag: int, payload: bytes) -> bytes:
    return hashlib.sha256(bytes([domain_tag]) + payload).digest()


def hash_merkle_node(left: bytes, right: bytes, digest_bytes: int) -> bytes:
    pad = b"\x00" * (32 - digest_bytes)
    blk = left[:digest_bytes] + pad + right[:digest_bytes] + pad
    out = sha256_compress_custom_iv(MERKLE_NODE_IV, blk)
    return out[:digest_bytes] + pad


def verify_octopus_general(
    expected_root: bytes,
    num_leaves: int,
    digest_bytes: int,
    sorted_unique_indices: Sequence[int],
    leaf_hashes: Sequence[bytes],
    siblings_bytes: bytes,
) -> None:
    if not (1 <= digest_bytes <= 32) or num_leaves < 1:
        raise ValueError("octopus: invalid digest_bytes or num_leaves")
    if not sorted_unique_indices or len(sorted_unique_indices) != len(leaf_hashes):
        raise ValueError("octopus: invalid leaf count")
    for i in range(1, len(sorted_unique_indices)):
        if sorted_unique_indices[i - 1] >= sorted_unique_indices[i]:
            raise ValueError("octopus: indices not strictly sorted")
    if sorted_unique_indices[-1] >= num_leaves:
        raise ValueError("octopus: index out of range")
    if len(siblings_bytes) % digest_bytes != 0:
        raise ValueError("octopus: unaligned sibling bytes")

    pad = b"\x00" * (32 - digest_bytes)
    cur = [(idx, h[:digest_bytes] + pad) for idx, h in zip(sorted_unique_indices, leaf_hashes)]
    sib_pos = 0
    cur_len = num_leaves
    while cur_len > 1:
        nxt = []
        i = 0
        n_cur = len(cur)
        while i < n_cur:
            idx, h = cur[i]
            sib_idx = idx ^ 1
            if sib_idx >= cur_len:
                nxt.append((idx >> 1, h))
                i += 1
                continue
            if i + 1 < n_cur and cur[i + 1][0] == sib_idx:
                h_sib = cur[i + 1][1]
                i += 2
            else:
                sib_end = sib_pos + digest_bytes
                if sib_end > len(siblings_bytes):
                    raise ValueError("octopus: truncated siblings")
                h_sib = siblings_bytes[sib_pos:sib_end] + pad
                sib_pos = sib_end
                i += 1
            left, right = (h, h_sib) if (idx & 1) == 0 else (h_sib, h)
            nxt.append((idx >> 1, hash_merkle_node(left, right, digest_bytes)))
        cur = nxt
        cur_len = (cur_len + 1) // 2

    if sib_pos != len(siblings_bytes):
        raise ValueError("octopus: trailing unconsumed sibling bytes")
    if len(cur) != 1 or cur[0][0] != 0:
        raise ValueError("octopus: failed to reduce to root")
    if cur[0][1][:digest_bytes] != expected_root[:digest_bytes]:
        raise ValueError("octopus: Merkle root mismatch")


# ============================================================================
# 3. Domain-Separated SHA-256 Transcript + 144-bit State-Salted SKS-FS
# ============================================================================


def _sks_eval_branch_worker(args: Tuple[bytes, int, int, int, int]) -> bytes:
    state, counter, branch, nonce, t_branch = args
    sha256 = hashlib.sha256
    pack_u32 = struct.Struct("<I").pack
    # 53-byte init: state[32] || 0x03 || counter_le[8] || branch_le[4] || nonce_le[8]
    y = sha256(state + struct.pack("<BQIQ", 0x03, counter, branch, nonce)).digest()
    if t_branch > 1:
        # 55-byte step: (0x10 + branch)[1] || state[0..18][18] || step_le[4] || y[32]
        prefix = bytes([0x10 + branch]) + state[:18]
        for step in range(t_branch - 1):
            y = sha256(prefix + pack_u32(step) + y).digest()
    return y


_SKS_POOL: Optional[ProcessPoolExecutor] = None


def _get_sks_pool() -> ProcessPoolExecutor:
    global _SKS_POOL
    if _SKS_POOL is None:
        _SKS_POOL = ProcessPoolExecutor(max_workers=min(16, os.cpu_count() or 4))
    return _SKS_POOL


class Transcript:
    def __init__(self, domain_sep: bytes):
        self.state = hashlib.sha256(domain_sep).digest()
        self.counter = 0

    def absorb_bytes(self, tag: int, data: bytes) -> None:
        h = hashlib.sha256()
        h.update(self.state)
        h.update(struct.pack("<BQ", tag, len(data)))
        h.update(data)
        self.state = h.digest()
        self.counter = 0

    def absorb_ext(self, tag: int, x: Tuple[int, ...]) -> None:
        self.absorb_bytes(tag, struct.pack(f"<{len(x)}I", *x))

    def squeeze_bytes32(self) -> bytes:
        out = hashlib.sha256(self.state + struct.pack("<BQ", 0x01, self.counter)).digest()
        self.counter += 1
        return out

    def challenge_fp(self) -> int:
        while True:
            b = self.squeeze_bytes32()
            for v in struct.unpack("<8I", b):
                v &= 0x7FFFFFFF
                if v < KOALA_P:
                    return v

    def challenge_ext(self, deg: int) -> Tuple[int, ...]:
        return tuple(self.challenge_fp() for _ in range(deg))

    def challenge_ext_nonzero(self, deg: int) -> Tuple[int, ...]:
        zero = (0,) * deg
        while True:
            v = self.challenge_ext(deg)
            if v != zero:
                return v

    def challenge_ext_not_one(self, deg: int) -> Tuple[int, ...]:
        one = (1,) + (0,) * (deg - 1)
        while True:
            v = self.challenge_ext(deg)
            if v != one:
                return v

    def challenge_ood_ext(self, deg: int) -> Tuple[int, ...]:
        ops = EXT_OPS[deg]
        while True:
            z = self.challenge_ext(deg)
            if not ops.is_base_field(z):
                return z

    def challenge_indices_mod(self, count: int, num_leaves: int) -> List[int]:
        if (num_leaves & (num_leaves - 1)) == 0:
            mask = num_leaves - 1
            out: List[int] = []
            while len(out) < count:
                b = self.squeeze_bytes32()
                for v in struct.unpack("<8I", b):
                    out.append(v & mask)
                    if len(out) == count:
                        break
            return out
        pow2 = 1 << (num_leaves - 1).bit_length()
        mask = pow2 - 1
        out = []
        while len(out) < count:
            b = self.squeeze_bytes32()
            for v in struct.unpack("<8I", b):
                cand = v & mask
                if cand < num_leaves:
                    out.append(cand)
                    if len(out) == count:
                        break
        return out

    def verify_pow(self, nonce: int, pow_bits: int) -> None:
        if pow_bits > 64:
            raise ValueError("transcript: pow_bits > 64")
        if pow_bits > 0:
            d = hashlib.sha256(self.state + struct.pack("<BQQ", 0x02, self.counter, nonce)).digest()
            hi64 = struct.unpack(">Q", d[:8])[0]
            if hi64 >= (1 << (64 - pow_bits)):
                raise ValueError("transcript: invalid legacy PoW nonce")
        self.absorb_bytes(0xEE, struct.pack("<Q", nonce))

    @staticmethod
    def sks_eval_all(state: bytes, counter: int, nonce: int, t_eff: int, k_branches: int) -> bytes:
        assert 1 <= k_branches <= 64
        t_eff = max(1, t_eff)
        t_branch = (t_eff + k_branches - 1) // k_branches
        if k_branches == 1:
            return _sks_eval_branch_worker((state, counter, 0, nonce, t_branch))
        tasks = [(state, counter, b, nonce, t_branch) for b in range(k_branches)]
        if t_branch >= 16384:
            outs = list(_get_sks_pool().map(_sks_eval_branch_worker, tasks))
        else:
            outs = [_sks_eval_branch_worker(t) for t in tasks]
        h = hashlib.sha256()
        h.update(b"\x05")
        h.update(state)
        h.update(struct.pack("<QQIQ", counter, nonce, k_branches, t_branch))
        for y in outs:
            h.update(y)
        return h.digest()

    def sks_stretch(self, t_eff: int, k_branches: int) -> None:
        if t_eff <= 1:
            return
        y = self.sks_eval_all(self.state, self.counter, 0, t_eff, k_branches)
        self.absorb_bytes(0xEF, b"\x00" * 8 + y)

    def sks_verify_pow(self, nonce: int, t_eff: int, k_branches: int, p_pow: int) -> None:
        if t_eff <= 1 and p_pow <= 1:
            if nonce != 0:
                raise ValueError("transcript: nonzero nonce when SKS-FS/PoW disabled")
            self.absorb_bytes(0xEF, b"\x00" * 40)
            return
        if not (1 <= k_branches <= 64):
            raise ValueError("transcript: k_branches out of range")
        y = self.sks_eval_all(self.state, self.counter, nonce, t_eff, k_branches)
        if p_pow > 1:
            hi64 = struct.unpack(">Q", y[:8])[0]
            thresh = (1 << 64) // p_pow
            if hi64 >= thresh:
                raise ValueError("transcript: invalid SKS-FS PoW nonce")
        self.absorb_bytes(0xEF, struct.pack("<Q", nonce) + y)


# ============================================================================
# 4. Zero-Copy Palette-CSR `vk.bin` (`BPQVK004`) Parser & `ZkPolyLayout`
# ============================================================================


class ShaBitGkrSchedule:
    """Compact parsed schedule for 3-bit SHA-512 / SHA-256 Virtual Bit-GKR."""

    def __init__(
        self,
        words512_priv_start: Sequence[int] = (),
        words256_priv_start: Sequence[int] = (),
        carry_priv_slots: Sequence[int] = (),
        rows: Sequence[Tuple] = (),
        blind_rows: Sequence[Tuple] = (),
    ):
        self.words512_priv_start = list(words512_priv_start)
        self.words256_priv_start = list(words256_priv_start)
        self.carry_priv_slots = list(carry_priv_slots)
        self.rows = list(rows)
        self.blind_rows = list(blind_rows)

    def is_active(self) -> bool:
        return len(self.rows) > 0

    def off256(self) -> int:
        return len(self.words512_priv_start) * 22

    def off_carries(self) -> int:
        return self.off256() + len(self.words256_priv_start) * 11

    def num_real_d(self) -> int:
        return self.off_carries() + len(self.carry_priv_slots)

    def log_r(self) -> int:
        v = max(16, len(self.rows) + BITGKR_BLIND_ROWS)
        p2 = 1 << (v - 1).bit_length() if v > 1 else 1
        return p2.bit_length() - 1

    def n_rows(self) -> int:
        return 1 << self.log_r()

    def blind_row_start(self) -> int:
        return self.n_rows() - BITGKR_BLIND_ROWS

    def scb_vars(self) -> int:
        v = max(256, self.num_real_d() + BITGKR_D_BLIND_LEN)
        p2 = 1 << (v - 1).bit_length() if v > 1 else 1
        return p2.bit_length() - 1

    def n_d(self) -> int:
        return 1 << self.scb_vars()

    def d_blind_start(self) -> int:
        return self.n_d() - BITGKR_D_BLIND_LEN

    def sca_mask_ext_len(self) -> int:
        return 1 + self.log_r() * 3 + BITGKR_LOG_K * 4

    def scb_mask_ext_len(self) -> int:
        return 1 + self.scb_vars() * 9

    def wire_ext_len(self) -> int:
        return (
            (1 + self.log_r() * 3 + BITGKR_LOG_K * 4 + BITGKR_NUM_STREAMS + 1)
            + (1 + self.scb_vars() * 9 + 2)
        )

    def build_real_d_priv_slots(self) -> List[int]:
        out: List[int] = []
        for s in self.words512_priv_start:
            out.extend(range(s, s + 22))
        for s in self.words256_priv_start:
            out.extend(range(s, s + 11))
        out.extend(self.carry_priv_slots)
        return out


def _parse_bitgkr_schedule(bg: array, num_priv: int) -> ShaBitGkrSchedule:
    if len(bg) == 0:
        return ShaBitGkrSchedule()
    bp = 0
    n_bg = len(bg)

    def take1() -> int:
        nonlocal bp
        if bp >= n_bg:
            raise ValueError("vk.bin: truncated bitgkr section")
        v = bg[bp]
        bp += 1
        return v

    def take_n(n: int) -> List[int]:
        nonlocal bp
        end = bp + n
        if end > n_bg:
            raise ValueError("vk.bin: truncated bitgkr array")
        sl = list(bg[bp:end])
        bp = end
        return sl

    n_w512 = take1()
    n_w256 = take1()
    n_carries = take1()
    n_rows = take1()
    n_blind = take1()
    if n_rows + BITGKR_BLIND_ROWS > (1 << 20):
        raise ValueError("vk.bin: bitgkr row count exceeds capacity")
    words512_priv_start = take_n(n_w512)
    words256_priv_start = take_n(n_w256)
    carry_priv_slots = take_n(n_carries)
    if (
        any(s + 22 > num_priv for s in words512_priv_start)
        or any(s + 11 > num_priv for s in words256_priv_start)
        or any(s >= num_priv for s in carry_priv_slots)
    ):
        raise ValueError("vk.bin: bitgkr priv_slot out of bounds")

    blind_rows = []
    for _ in range(n_blind):
        u_arr = tuple(take_n(BITGKR_NUM_STREAMS))
        outs = tuple(take_n(3))
        blk_s = take1()
        if any(s >= num_priv for s in u_arr) or any(s >= num_priv for s in outs):
            raise ValueError("vk.bin: bitgkr blind_row slot out of bounds")
        blind_rows.append((u_arr, outs, blk_s))

    def parse_wref() -> Tuple[int, int]:
        tag = take1()
        if tag == 0:
            return (0, 0)
        if tag == 1:
            lo = take1()
            hi = take1()
            return (1, lo | (hi << 32))
        if tag == 2:
            idx = take1()
            if idx >= n_w512:
                raise ValueError("vk.bin: bitgkr Dyn512 index out of bounds")
            return (2, idx)
        if tag == 3:
            idx = take1()
            if idx >= n_w256:
                raise ValueError("vk.bin: bitgkr Dyn256 index out of bounds")
            return (3, idx)
        raise ValueError("vk.bin: invalid bitgkr BitWordRef tag")

    def parse_eq(is_256: bool) -> Optional[Tuple[Tuple[int, int, int], Tuple[int, int, int], List[Tuple]]]:
        act = take1()
        if act == 0:
            return None
        if act != 1:
            raise ValueError("vk.bin: invalid bitgkr eq active flag")
        const_sub = tuple(take_n(3))
        carry_slots = tuple(take_n(3))
        n_l = 2 if is_256 else 3
        for l in range(n_l):
            if carry_slots[l] >= num_priv:
                raise ValueError("vk.bin: bitgkr eq carry slot out of bounds")
        n_ops = take1()
        ops = []
        for _ in range(n_ops):
            tag = take1()
            if tag == 0:
                ps = take1()
                sf = take1()
                if ps + 22 > num_priv or sf > 1:
                    raise ValueError("vk.bin: bitgkr Limbs3_64 out of bounds")
                ops.append((0, ps, 1 if sf == 1 else -1))
            elif tag == 1:
                psl = tuple(take_n(8))
                sf = take1()
                if any(s >= num_priv for s in psl) or sf > 1:
                    raise ValueError("vk.bin: bitgkr Bytes64 out of bounds")
                ops.append((1, psl, 1 if sf == 1 else -1))
            elif tag == 2:
                ps = take1()
                sf = take1()
                if ps + 11 > num_priv or sf > 1:
                    raise ValueError("vk.bin: bitgkr Limbs3_32 out of bounds")
                ops.append((2, ps, 1 if sf == 1 else -1))
            elif tag == 3:
                psl = tuple(take_n(4))
                sf = take1()
                if any(s >= num_priv for s in psl) or sf > 1:
                    raise ValueError("vk.bin: bitgkr Bytes32 out of bounds")
                ops.append((3, psl, 1 if sf == 1 else -1))
            else:
                raise ValueError("vk.bin: invalid bitgkr RhsWordOp tag")
        return (const_sub, carry_slots, ops)

    rows = []
    for _ in range(n_rows):
        f256 = take1()
        if f256 > 1:
            raise ValueError("vk.bin: invalid bitgkr is_256 flag")
        is_256 = f256 == 1
        e = parse_wref()
        f = parse_wref()
        g = parse_wref()
        a = parse_wref()
        b = parse_wref()
        c = parse_wref()
        w15 = parse_wref()
        w2 = parse_wref()
        eq_e = parse_eq(is_256)
        eq_a = parse_eq(is_256)
        eq_w = parse_eq(is_256)
        rows.append((is_256, e, f, g, a, b, c, w15, w2, eq_e, eq_a, eq_w))

    if bp != n_bg:
        raise ValueError("vk.bin: trailing words in bitgkr section")
    sched = ShaBitGkrSchedule(words512_priv_start, words256_priv_start, carry_priv_slots, rows, blind_rows)
    if sched.num_real_d() + BITGKR_D_BLIND_LEN > (1 << 24):
        raise ValueError("vk.bin: bitgkr real_d exceeds Sumcheck B capacity")
    return sched


class VerifierKey:
    def __init__(self, path: str):
        raw = Path(path).read_bytes()
        if len(raw) < 112 or (len(raw) % 4) != 0:
            raise ValueError("vk.bin: invalid file size")
        body = raw[:-32]
        expected_hash = raw[-32:]
        actual_hash = hashlib.sha256(body).digest()
        if actual_hash != expected_hash:
            raise ValueError("vk.bin: SHA-256 integrity hash mismatch")
        if body[:8] != b"BPQVK004":
            raise ValueError("vk.bin: bad magic (expected BPQVK004)")
        (
            version,
            self.seed_len,
            self.claim_version,
            self.num_pub,
            self.num_priv,
            self.num_constraints,
            self.num_lookups,
            self.num_tables,
            self.total_table_rows,
            self.palette_len,
            self.r1cs_nnz,
            self.total_cols,
            self.lookup_nnz,
            self.total_t_vals,
            self.bitgkr_word_len,
            self.lane_id,
            self.purpose,
            self.batch_n,
        ) = struct.unpack_from("<18I", body, 8)
        if version != 4:
            raise ValueError(f"vk.bin: unsupported version {version} (expected 4)")
        self.vk_hash = actual_hash

        pos = 80

        def take_u32(cnt: int) -> array:
            nonlocal pos
            nb = cnt * 4
            if pos + nb > len(body):
                raise ValueError("vk.bin: unexpected EOF reading u32 array")
            a = array("I")
            a.frombytes(body[pos : pos + nb])
            if sys.byteorder != "little":
                a.byteswap()
            pos += nb
            return a

        def take_u16_padded(cnt: int) -> array:
            nonlocal pos
            nb = ((cnt + 1) // 2) * 4
            if pos + nb > len(body):
                raise ValueError("vk.bin: unexpected EOF reading u16 array")
            a = array("H")
            a.frombytes(body[pos : pos + cnt * 2])
            if sys.byteorder != "little":
                a.byteswap()
            pos += nb
            return a

        self.palette = take_u32(self.palette_len)
        self.r1cs_lc_ptr = take_u32(3 * self.num_constraints + 1)
        self.r1cs_var = take_u32(self.r1cs_nnz)
        self.r1cs_cidx = take_u16_padded(self.r1cs_nnz)
        self.lookup_tid = take_u16_padded(self.num_lookups)
        self.lookup_col_ptr = take_u32(self.num_lookups + 1)
        self.col_term_ptr = take_u32(self.total_cols + 1)
        self.lookup_var = take_u32(self.lookup_nnz)
        self.lookup_cidx = take_u16_padded(self.lookup_nnz)
        self.table_id = take_u32(self.num_tables)
        self.table_arity = take_u16_padded(self.num_tables)
        self.table_row_count = take_u32(self.num_tables)
        self.table_vals = take_u32(self.total_t_vals)
        bitgkr_words = take_u32(self.bitgkr_word_len)
        if pos != len(body):
            raise ValueError("vk.bin: trailing bytes in body")

        self.sha_bitgkr = _parse_bitgkr_schedule(bitgkr_words, self.num_priv)

        # Validate CSR boundaries, monotonicity, bounds, field range, and table sums
        def check_ptrs(ptrs: array, end_val: int, label: str) -> None:
            if ptrs[0] != 0 or ptrs[-1] != end_val:
                raise ValueError(f"vk.bin: bad {label} bounds")
            for i in range(len(ptrs) - 1):
                if ptrs[i] > ptrs[i + 1]:
                    raise ValueError(f"vk.bin: non-monotonic {label}")

        check_ptrs(self.r1cs_lc_ptr, self.r1cs_nnz, "r1cs_lc_ptr")
        check_ptrs(self.lookup_col_ptr, self.total_cols, "lookup_col_ptr")
        check_ptrs(self.col_term_ptr, self.lookup_nnz, "col_term_ptr")
        max_var = 1 + self.num_pub + self.num_priv
        if any(v >= max_var for v in self.r1cs_var) or any(v >= max_var for v in self.lookup_var):
            raise ValueError("vk.bin: variable index out of bounds")
        if any(c >= self.palette_len for c in self.r1cs_cidx) or any(c >= self.palette_len for c in self.lookup_cidx):
            raise ValueError("vk.bin: palette coefficient index out of bounds")
        if any(c >= KOALA_P for c in self.palette) or any(c >= KOALA_P for c in self.table_vals):
            raise ValueError("vk.bin: non-canonical field element >= p")
        if sum(self.table_row_count) != self.total_table_rows:
            raise ValueError("vk.bin: table_row_count sum mismatch")
        if sum(int(self.table_row_count[i]) * int(self.table_arity[i]) for i in range(self.num_tables)) != self.total_t_vals:
            raise ValueError("vk.bin: table_vals length mismatch")


def logup_gkr_n_bot(l_len: int, t_len: int) -> int:
    real_buckets = (l_len + t_len + LOGUP_BOT_K - 1) // LOGUP_BOT_K
    v = real_buckets + LOGUP_BLIND_BUCKETS
    p2 = 1 << (v - 1).bit_length() if v > 1 else 1
    return max(16, p2)


def logup_gkr_m_top(m_bot: int) -> int:
    return 2 if (m_bot & 1) == 0 else 3


def real_entry_to_bucket_lane(idx: int, n_bot: int) -> Tuple[int, int]:
    q = n_bot // 4
    real_per_q = q - 2
    raw_b = idx // LOGUP_BOT_K
    lane = idx % LOGUP_BOT_K
    quarter = raw_b // real_per_q
    off = raw_b % real_per_q
    return quarter * q + off, lane


class ZkPolyLayout:
    SUBCUBE_SLICES = 1024
    SUBCUBE_BLIND_LEN = 16

    def __init__(self, vk: VerifierKey, deg_gkr: int):
        num_priv = vk.num_priv
        t_len = vk.total_table_rows
        l_len = vk.num_lookups
        nc = vk.num_constraints
        has_bitgkr = vk.sha_bitgkr.is_active()
        nc_p2 = max(2, 1 << (nc - 1).bit_length() if nc > 1 else 1)
        log_c = nc_p2.bit_length() - 1
        n_bot = logup_gkr_n_bot(l_len, t_len)
        m_bot = n_bot.bit_length() - 1
        m_top = logup_gkr_m_top(m_bot)

        logup_blind_start = num_priv + t_len
        cursor = logup_blind_start + LOGUP_BLIND_PAIRS * 2
        if has_bitgkr:
            bitgkr_log_r = vk.sha_bitgkr.log_r()
            bitgkr_scb_vars = vk.sha_bitgkr.scb_vars()
            bitgkr_d_blind_start = cursor
            cursor += BITGKR_D_BLIND_LEN
            sca_mask_start = cursor
            cursor += deg_gkr * vk.sha_bitgkr.sca_mask_ext_len()
            scb_mask_start = cursor
            cursor += deg_gkr * vk.sha_bitgkr.scb_mask_ext_len()
        else:
            bitgkr_log_r = 0
            bitgkr_scb_vars = 0
            bitgkr_d_blind_start = 0
            sca_mask_start = 0
            scb_mask_start = 0

        gkr_mask_starts = []
        m_cur = m_top
        while m_cur < m_bot:
            gkr_mask_starts.append((cursor, m_cur, LOGUP_UP_DEG))
            cursor += deg_gkr * (1 + m_cur * LOGUP_UP_DEG)
            m_cur += 2
        gkr_mask_starts.append((cursor, m_bot, LOGUP_BOT_DEG))
        cursor += deg_gkr * (1 + m_bot * LOGUP_BOT_DEG)

        sc1_mask_start = cursor
        sc1_len = deg_gkr * (1 + log_c * SC1_DEG)
        sc1_total_len = sc1_len + SC1_A0_EXTRA_SPLITS * SC1_A0_STRIDE
        total_data_slots = sc1_mask_start + sc1_total_len

        log_w = 12
        while True:
            n_w = 1 << log_w
            if log_w >= 17:
                num_slices, slice_sz, blind_per_slice = (
                    self.SUBCUBE_SLICES,
                    n_w // self.SUBCUBE_SLICES,
                    self.SUBCUBE_BLIND_LEN,
                )
            else:
                ns = min(256, n_w // 32)
                ssz = n_w // ns
                num_slices, slice_sz, blind_per_slice = ns, ssz, ssz // 2
            data_per_slice = slice_sz - blind_per_slice
            if total_data_slots <= num_slices * data_per_slice:
                self.log_w = log_w
                self.n_w = n_w
                self.deg_gkr = deg_gkr
                self.has_bitgkr = has_bitgkr
                self.bitgkr_log_r = bitgkr_log_r
                self.bitgkr_scb_vars = bitgkr_scb_vars
                self.slice_sz = slice_sz
                self.blind_per_slice = blind_per_slice
                self.data_per_slice = data_per_slice
                self.num_priv = num_priv
                self.t_len = t_len
                self.logup_blind_start = logup_blind_start
                self.bitgkr_d_blind_start = bitgkr_d_blind_start
                self.sca_mask_start = sca_mask_start
                self.scb_mask_start = scb_mask_start
                self.log_c = log_c
                self.gkr_mask_starts = gkr_mask_starts
                self.sc1_mask_start = sc1_mask_start
                return
            log_w += 1

    @staticmethod
    def subcube_blind_start(log_w: int, c: int) -> int:
        if log_w == 19:
            s = c & 3
            j = c >> 2
            b = (j + s * (j >> 3) + (s >> 1) * (j >> 6)) & 7
            q = ((c >> 5) + s) & 3
            return b * 64 + q * 16
        if log_w == 18:
            b = ((c >> 4) + ((c >> 3) & 1) + (c & 3) * (c >> 6) + ((c >> 2) & 3) * (c >> 8)) & 3
            q = ((c & 3) + (c >> 2) + (c >> 6)) & 3
            return b * 64 + q * 16
        m = min(10, log_w - 14)
        x = (c * 613) & 1023
        p = (x ^ (x >> 5)) & 1023
        return (p & ((1 << m) - 1)) * 16

    def blind_start_in_slice(self, c: int) -> int:
        if self.log_w >= 17:
            return self.subcube_blind_start(self.log_w, c)
        return (c & 1) * self.blind_per_slice

    def slot_to_poly_idx(self, slot: int) -> int:
        c = slot // self.data_per_slice
        rem = slot % self.data_per_slice
        bs = self.blind_start_in_slice(c)
        off = rem if rem < bs else rem + self.blind_per_slice
        return c * self.slice_sz + off

    def sc1_a0_split_start(self, j: int) -> int:
        return self.sc1_mask_start + self.deg_gkr * (1 + self.log_c * SC1_DEG) + j * SC1_A0_STRIDE


# ============================================================================
# 5. Claim Schema & Lean 4 Soundness Enforcement (Legacy + 10-Part BCHKS25)
# ============================================================================


def isqrt_ceil(n: int) -> int:
    r = math.isqrt(n)
    return r if r * r >= n else r + 1


def bchks25_line_num48(n: int, inv_r: int, sqrt_r_ceil: int, m: int) -> int:
    two_m1 = 2 * m + 1
    return sqrt_r_ceil * (((two_m1 ** 5) * inv_r + 24 * two_m1) * n + 24 * two_m1)


def validate_zero_gap_spec(
    profile: str,
    work_bits: int,
    depth_cap_bits: int,
    qram_kind: str,
    qram_sbits: int,
    digest_bits: int,
    log_w: int,
    logup_denom: int,
    circuit_min_logup: int,
    sks: Dict,
    fold_ks: List[int],
    inv_rate_log2s: List[int],
    queries: List[int],
    ood_samples: int,
) -> None:
    MAX_SKS_STEPS = 1 << 31
    if not (1 <= len(fold_ks) <= 16):
        raise ValueError(f"zero-gap: rounds {len(fold_ks)} out of bounds 1..=16")
    if not (0 <= ood_samples <= 32):
        raise ValueError(f"zero-gap: ood_samples {ood_samples} out of bounds 0..=32")
    if logup_denom < circuit_min_logup or logup_denom < 1:
        raise ValueError(f"zero-gap: logup_denom {logup_denom} < circuit actual (L+T) {circuit_min_logup}")
    ext_gkr = sks["ext_gkr_deg"]
    ext_pcs = sks["ext_pcs_deg"]
    if ext_gkr > ext_pcs or (ext_gkr, ext_pcs) not in ((5, 5), (5, 6), (6, 7)):
        raise ValueError(f"zero-gap: unsupported extension pair ({ext_gkr}, {ext_pcs})")
    # 1. Merkle collision binding
    if qram_kind == "memoryBounded56":
        ok_m = 2 * work_bits + 56 <= digest_bits
    elif qram_kind == "nistMaxDepth64Qram":
        ok_m = (work_bits + depth_cap_bits + qram_sbits + 4 <= digest_bits) and (
            2 * work_bits + 4 <= digest_bits
        )
    else:
        raise ValueError(f"unknown qram model {qram_kind}")
    if not ok_m:
        raise ValueError(f"zero-gap ({profile}): Merkle digest_bits={digest_bits} fails QROM collision binding")

    c_num, c_den = 201, 100
    p_gkr = KOALA_P ** ext_gkr
    p_pcs = KOALA_P ** ext_pcs
    pow_wd = 1 << (work_bits + depth_cap_bits)

    def chk_inter(label: str, p_ext: int, denom: int, t: int) -> None:
        if not (1 <= t <= MAX_SKS_STEPS):
            raise ValueError(f"zero-gap ({profile}): interactive '{label}' t={t} out of bounds 1..={MAX_SKS_STEPS}")
        if c_num * denom * pow_wd > c_den * (t * t) * p_ext:
            raise ValueError(f"zero-gap ({profile}): interactive check '{label}' failed (t={t})")

    chk_inter("sc9", p_gkr, 9, sks["sc9_t"])
    chk_inter("sc5", p_gkr, 5, sks["sc5_t"])
    chk_inter("sc3", p_gkr, 3, sks["sc3_t"])
    chk_inter("sc2_gkr", p_gkr, 2, sks["sc2_gkr_t"])
    chk_inter("sc2_pcs", p_pcs, 2, sks["sc2_pcs_t"])
    chk_inter("logup", p_gkr, logup_denom, sks["logup_t"])
    chk_inter("batch", p_pcs, max(1, ext_gkr - 1), sks["batch_t"])

    final_vars = log_w - sum(fold_ks)
    if final_vars <= 0:
        raise ValueError("zero-gap: sum(fold_ks) >= log_w")
    # 8. HVZK capacity guard (`log_w >= 17`)
    if log_w >= 17:
        k0, q0 = fold_ks[0], queries[0]
        max_k0 = 7 if log_w == 17 else 8
        if not (4 <= k0 <= max_k0 and 3 <= final_vars <= 8):
            raise ValueError("zero-gap HVZK: invalid k0 or final_vars")
        if q0 + 8 > (16384 >> k0):
            raise ValueError("zero-gap HVZK: round 0 queries exceed Layer-1 capacity")
        extra_mixed = (ext_gkr - 1) if ext_gkr < ext_pcs else 0
        f1_rows = q0 * (1 << (k0 - 4)) + 2 * (k0 - 4) + 1 + extra_mixed + (1 << final_vars)
        for r in range(1, len(fold_ks)):
            f1_rows += queries[r] * ((1 << fold_ks[r]) - 1) + 2 * fold_ks[r] + ood_samples
        if f1_rows > 960:
            raise ValueError(f"zero-gap HVZK: f1_rows={f1_rows} > 960")
        rl_k, rl_q = fold_ks[-1], queries[-1]
        rl_ood = 0 if len(fold_ks) == 1 else ood_samples
        n_last = 1 << (final_vars + rl_k)
        f_last = (1 << final_vars) + rl_q * ((1 << rl_k) - 1) + 2 * rl_k + rl_ood
        if f_last * 8 > min(n_last, 1024) * 7:
            raise ValueError("zero-gap HVZK: last round exceeds 7/8 capacity")

    # 9..10. Per-round BCHKS25 folding, affine shift MCA, OOD, and Johnson-slack query bound
    cur_vars = log_w
    for r in range(len(fold_ks)):
        db = sks["dom_base_log2s"][r]
        cc = sks["coset_counts"][r]
        br = inv_rate_log2s[r]
        m = sks["bchks_ms"][r]
        k = fold_ks[r]
        q = queries[r]
        kb = sks["k_branches"][r]
        t_eff = sks["query_t_effs"][r]
        p_pow = sks["query_p_pows"][r]
        fts = sks["fold_ts"][r]
        st = sks["shift_ts"][r]
        r_ood = 0 if r == 0 else ood_samples

        if not (1 <= kb <= 64 and 1 <= cc <= 127 and 3 <= m <= 1024 and 1 <= q <= 512 and 0 <= br <= 24 and db <= 24 and db == cur_vars + br):
            raise ValueError(f"zero-gap round {r}: invalid domain/coset/m/queries/k_branches")
        max_t_eff = MAX_SKS_STEPS * kb
        if p_pow < 1 or not (1 <= t_eff <= max_t_eff):
            raise ValueError(f"zero-gap round {r}: invalid t_eff={t_eff} or p_pow={p_pow}")
        inv_r = cc << br
        sqrt_r = isqrt_ceil(inv_r)
        kp = kb if depth_cap_bits < work_bits else 1
        n0 = cc << db
        for j, t_step in enumerate(fts):
            if not (1 <= t_step <= max_t_eff):
                raise ValueError(f"zero-gap round {r} step {j}: fold_t={t_step} out of bounds")
            nj = n0 >> j
            if (c_num * kp) * bchks25_line_num48(nj, inv_r, sqrt_r, m) * pow_wd > 48 * c_den * (t_step ** 2) * p_pcs:
                raise ValueError(f"zero-gap round {r} step {j}: BCHKS25 folding bound failed")
        if r >= 1 and st < 1:
            raise ValueError(f"zero-gap round {r}: shift_t must be >= 1 for r >= 1")
        if st > max_t_eff:
            raise ValueError(f"zero-gap round {r}: shift_t={st} exceeds max {max_t_eff}")
        if st > 0:
            if (c_num * kp) * bchks25_line_num48(n0, inv_r, sqrt_r, m) * pow_wd > 48 * c_den * (st ** 2) * p_pcs:
                raise ValueError(f"zero-gap round {r}: BCHKS25 affine shift MCA bound failed")
        if r >= 1 and r_ood < 2:
            raise ValueError(f"zero-gap round {r}: ood_samples {r_ood} < 2")
        if r_ood > 0:
            d_r = 1 << (db - br)
            if n0 >= p_pcs or c_num * ((2 * m + 1) ** 2) * n0 * (d_r ** (r_ood - 1)) * pow_wd > 8 * c_den * ((p_pcs - n0) ** r_ood):
                raise ValueError(f"zero-gap round {r}: OOD collision bound failed")
        lhs = ((c_num * kp) ** 2) * ((2 * m + 1) ** (2 * q)) * (1 << (2 * (work_bits + depth_cap_bits)))
        rhs = (c_den ** 2) * ((2 * m) ** (2 * q)) * (t_eff ** 4) * (p_pow ** 2) * (inv_r ** q)
        if lhs > rhs:
            raise ValueError(f"zero-gap round {r}: BCHKS25 Johnson-slack query bound failed")
        cur_vars -= k


def validate_legacy_soundness(
    profile: str,
    regime: str,
    model: str,
    target_bits: int,
    min_digest: int,
    log_w: int,
    digest_bytes: int,
    ood_samples: int,
    fold_ks: List[int],
    inv_rate_log2s: List[int],
    queries: List[int],
    pow_bits: List[int],
) -> None:
    if not (min_digest <= digest_bytes <= 32):
        raise ValueError(f"legacy ({profile}): digest_bytes={digest_bytes} < {min_digest}")
    if ood_samples < 2:
        raise ValueError("legacy: ood_samples < 2")
    n_r = len(fold_ks)
    margin = (2 if n_r <= 2 else 3) if regime == "johnson" else (1 if n_r <= 2 else 2)
    eff_target = target_bits + margin
    cur_vars = log_w
    prev_dom = 10**9
    for r in range(n_r):
        k, inv_r, q, p = fold_ks[r], inv_rate_log2s[r], queries[r], pow_bits[r]
        if k == 0 or k >= cur_vars or p > 64:
            raise ValueError(f"legacy round {r}: invalid k/pow")
        dom = cur_vars + inv_r
        max_dom = 29 if log_w >= 20 else 27
        if dom > max_dom or dom <= k or (r > 0 and dom >= prev_dom):
            raise ValueError(f"legacy round {r}: invalid shrinking domain")
        # Exact Lean inequality matching `WhirSoundness.lean`
        if regime == "johnson" and model == "qrom":
            need = max(0, 4 * eff_target - 2 * p)
            min_q = (need + inv_r - 1) // inv_r
        elif regime == "johnson" and model == "classical":
            need = max(0, 2 * eff_target - 2 * p)
            min_q = (need + inv_r - 1) // inv_r
        else:  # capacity + classical
            need = max(0, eff_target - p)
            min_q = (need + inv_r - 1) // inv_r
        if q < min_q:
            raise ValueError(f"legacy ({profile}) round {r}: queries={q} < Lean min {min_q}")
        prev_dom = dom
        cur_vars -= k


# ============================================================================
# 6. Complete Independent Spartan + LogUp-GKR + Mixed-Field WHIR Verifier
# ============================================================================


def build_eq_table(r: Sequence[Tuple[int, ...]], ops: ExtFieldOps) -> List[Tuple[int, ...]]:
    eq = [ops.one]
    for ri in r:
        omr = ops.sub(ops.one, ri)
        nxt = [None] * (len(eq) * 2)
        for i, v in enumerate(eq):
            nxt[i] = ops.mul(v, omr)
            nxt[len(eq) + i] = ops.mul(v, ri)
        eq = nxt  # type: ignore[assignment]
    return eq


def build_pow_eq_table(z: Sequence[Tuple[int, ...]], ops: ExtFieldOps) -> List[Tuple[int, ...]]:
    w = [ops.one]
    for zi in z:
        w.extend(ops.mul(v, zi) for v in w[:])
    return w


def eval_deg2_012(
    g0: Tuple[int, ...], g1: Tuple[int, ...], g2: Tuple[int, ...], alpha: Tuple[int, ...], ops: ExtFieldOps
) -> Tuple[int, ...]:
    a1 = ops.sub(alpha, ops.one)
    a2 = ops.sub(alpha, ops.two)
    t0 = ops.mul(g0, ops.scale_fp(ops.mul(a1, a2), INV_TWO))
    t1 = ops.mul(g1, ops.mul(alpha, a2))
    t2 = ops.mul(g2, ops.scale_fp(ops.mul(alpha, a1), INV_TWO))
    return ops.add(ops.sub(t0, t1), t2)


def eval_deg_n(g: Sequence[Tuple[int, ...]], alpha: Tuple[int, ...], ops: ExtFieldOps) -> Tuple[int, ...]:
    n = len(g)
    diff = [ops.sub(alpha, ops.from_fp(i)) for i in range(n)]
    pref = [ops.one] * n
    for i in range(1, n):
        pref[i] = ops.mul(pref[i - 1], diff[i - 1])
    suff = [ops.one] * n
    for i in range(n - 2, -1, -1):
        suff[i] = ops.mul(suff[i + 1], diff[i + 1])
    fact = [1] * n
    for i in range(1, n):
        fact[i] = (fact[i - 1] * i) % KOALA_P
    acc = ops.zero
    for i in range(n):
        denom = (fact[i] * fact[n - 1 - i]) % KOALA_P
        if ((n - 1 - i) & 1) == 1:
            denom = (KOALA_P - denom) % KOALA_P
        wi = fp_inv(denom)
        acc = ops.add(acc, ops.mul(g[i], ops.scale_fp(ops.mul(pref[i], suff[i]), wi)))
    return acc


def eval_frac_gate(
    p: Sequence[Tuple[int, ...]], q: Sequence[Tuple[int, ...]], ops: ExtFieldOps
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    k = len(p)
    pref = [ops.one] * k
    for i in range(1, k):
        pref[i] = ops.mul(pref[i - 1], q[i - 1])
    prod_q = ops.mul(pref[k - 1], q[k - 1])
    suff = ops.one
    sum_p = ops.zero
    for i in range(k - 1, -1, -1):
        sum_p = ops.add(sum_p, ops.mul(p[i], ops.mul(pref[i], suff)))
        suff = ops.mul(suff, q[i])
    return sum_p, prod_q


def cfs_mask_linear_terms(
    layout: ZkPolyLayout,
    start_slot: int,
    m: int,
    deg: int,
    eq_tau: Optional[Sequence[Tuple[int, ...]]],
    r: Sequence[Tuple[int, ...]],
    lam_sum: Tuple[int, ...],
    lam_eval: Tuple[int, ...],
    ops: ExtFieldOps,
    with_a0_splits: bool = False,
) -> List[Tuple[int, Tuple[int, ...]]]:
    basis = [tuple(1 if j == b else 0 for j in range(ops.deg)) for b in range(ops.deg)]
    out: List[Tuple[int, Tuple[int, ...]]] = []

    def push_ext(slot_base: int, w: Tuple[int, ...]) -> None:
        for b, eb in enumerate(basis):
            out.append((layout.slot_to_poly_idx(slot_base + b), ops.mul(w, eb)))

    if eq_tau is not None:
        w_a0 = ops.add(lam_sum, lam_eval)
        push_ext(start_slot, w_a0)
        slot = start_slot + ops.deg
        for i in range(m):
            sum_part = ops.mul(lam_sum, eq_tau[i])
            rp = r[i]
            for _ in range(deg):
                push_ext(slot, ops.add(sum_part, ops.mul(lam_eval, rp)))
                slot += ops.deg
                rp = ops.mul(rp, r[i])
    else:
        pow_m = pow(2, m, KOALA_P)
        pow_m1 = pow(2, m - 1, KOALA_P)
        w_a0 = ops.add(ops.scale_fp(lam_sum, pow_m), lam_eval)
        push_ext(start_slot, w_a0)
        slot = start_slot + ops.deg
        sum_part = ops.scale_fp(lam_sum, pow_m1)
        for i in range(m):
            rp = r[i]
            for _ in range(deg):
                push_ext(slot, ops.add(sum_part, ops.mul(lam_eval, rp)))
                slot += ops.deg
                rp = ops.mul(rp, r[i])
    if with_a0_splits:
        for j in range(SC1_A0_EXTRA_SPLITS):
            push_ext(layout.sc1_a0_split_start(j), w_a0)
    return out


def sca_mask_linear_terms(
    layout: ZkPolyLayout,
    start_slot: int,
    tau_r: Sequence[Tuple[int, ...]],
    r_eval: Sequence[Tuple[int, ...]],
    k_eval: Sequence[Tuple[int, ...]],
    lam_sum: Tuple[int, ...],
    lam_eval: Tuple[int, ...],
    ops: ExtFieldOps,
) -> List[Tuple[int, Tuple[int, ...]]]:
    basis = [tuple(1 if j == b else 0 for j in range(ops.deg)) for b in range(ops.deg)]
    out: List[Tuple[int, Tuple[int, ...]]] = []
    slot = start_slot

    def push_ext(w: Tuple[int, ...]) -> None:
        nonlocal slot
        for eb in basis:
            out.append((layout.slot_to_poly_idx(slot), ops.mul(w, eb)))
            slot += 1

    ls64 = ops.scale_fp(lam_sum, 64)
    ls32 = ops.scale_fp(lam_sum, 32)
    push_ext(ops.add(ls64, lam_eval))
    for i in range(len(tau_r)):
        sp = ops.mul(ls64, tau_r[i])
        rp = r_eval[i]
        for _ in range(3):
            push_ext(ops.add(sp, ops.mul(lam_eval, rp)))
            rp = ops.mul(rp, r_eval[i])
    for j in range(BITGKR_LOG_K):
        kp = k_eval[j]
        for _ in range(4):
            push_ext(ops.add(ls32, ops.mul(lam_eval, kp)))
            kp = ops.mul(kp, k_eval[j])
    return out


def scb_mask_linear_terms(
    layout: ZkPolyLayout,
    start_slot: int,
    r_d: Sequence[Tuple[int, ...]],
    lam_sum: Tuple[int, ...],
    lam_eval: Tuple[int, ...],
    ops: ExtFieldOps,
) -> List[Tuple[int, Tuple[int, ...]]]:
    basis = [tuple(1 if j == b else 0 for j in range(ops.deg)) for b in range(ops.deg)]
    out: List[Tuple[int, Tuple[int, ...]]] = []
    slot = start_slot

    def push_ext(w: Tuple[int, ...]) -> None:
        nonlocal slot
        for eb in basis:
            out.append((layout.slot_to_poly_idx(slot), ops.mul(w, eb)))
            slot += 1

    scb_vars = len(r_d)
    pow_m = pow(2, scb_vars, KOALA_P)
    pow_m1 = pow(2, scb_vars - 1, KOALA_P)
    push_ext(ops.add(ops.scale_fp(lam_sum, pow_m), lam_eval))
    sp = ops.scale_fp(lam_sum, pow_m1)
    for i in range(scb_vars):
        rp = r_d[i]
        for _ in range(9):
            push_ext(ops.add(sp, ops.mul(lam_eval, rp)))
            rp = ops.mul(rp, r_d[i])
    return out


def build_bit_weights(
    alpha_e: Sequence[Tuple[int, ...]],
    alpha_a: Sequence[Tuple[int, ...]],
    alpha_w: Sequence[Tuple[int, ...]],
    ops: ExtFieldOps,
) -> Tuple[List[Tuple[int, ...]], List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    wt1, wa, ww = [], [], []
    for k in range(BITGKR_N_BITS):
        if k < 24:
            limb, bit_in_limb = 0, k
        elif k < 48:
            limb, bit_in_limb = 1, k - 24
        else:
            limb, bit_in_limb = 2, k - 48
        p2 = 1 << bit_in_limb
        wt1.append(ops.scale_fp(ops.add(alpha_e[limb], alpha_a[limb]), p2))
        wa.append(ops.scale_fp(alpha_a[limb], p2))
        ww.append(ops.scale_fp(alpha_w[limb], p2))
    return wt1, wa, ww


def compute_bit_stream_weights(
    sched: ShaBitGkrSchedule,
    r_eval: Sequence[Tuple[int, ...]],
    k_eval: Sequence[Tuple[int, ...]],
    gamma_s: Sequence[Tuple[int, ...]],
    ops: ExtFieldOps,
) -> Dict[str, object]:
    eq_r = build_eq_table(r_eval, ops)
    eq_k = build_eq_table(k_eval, ops)
    add, mul, zero = ops.add, ops.mul, ops.zero

    bw512 = [[zero] * 64 for _ in range(5)]
    for b in range(64):
        bw512[0][b] = eq_k[b]
        bw512[1][b] = add(
            add(mul(gamma_s[0], eq_k[(b + 64 - 14) & 63]), mul(gamma_s[1], eq_k[(b + 64 - 18) & 63])),
            mul(gamma_s[2], eq_k[(b + 64 - 41) & 63]),
        )
        bw512[2][b] = add(
            add(mul(gamma_s[6], eq_k[(b + 64 - 28) & 63]), mul(gamma_s[7], eq_k[(b + 64 - 34) & 63])),
            mul(gamma_s[8], eq_k[(b + 64 - 39) & 63]),
        )
        v3 = add(mul(gamma_s[12], eq_k[(b + 64 - 1) & 63]), mul(gamma_s[13], eq_k[(b + 64 - 8) & 63]))
        if b >= 7:
            v3 = add(v3, mul(gamma_s[14], eq_k[b - 7]))
        bw512[3][b] = v3
        v4 = add(mul(gamma_s[15], eq_k[(b + 64 - 19) & 63]), mul(gamma_s[16], eq_k[(b + 64 - 61) & 63]))
        if b >= 6:
            v4 = add(v4, mul(gamma_s[17], eq_k[b - 6]))
        bw512[4][b] = v4

    bw256 = [[zero] * 32 for _ in range(5)]
    for b in range(32):
        bw256[0][b] = eq_k[b]
        bw256[1][b] = add(
            add(mul(gamma_s[0], eq_k[(b + 32 - 6) & 31]), mul(gamma_s[1], eq_k[(b + 32 - 11) & 31])),
            mul(gamma_s[2], eq_k[(b + 32 - 25) & 31]),
        )
        bw256[2][b] = add(
            add(mul(gamma_s[6], eq_k[(b + 32 - 2) & 31]), mul(gamma_s[7], eq_k[(b + 32 - 13) & 31])),
            mul(gamma_s[8], eq_k[(b + 32 - 22) & 31]),
        )
        v3 = add(mul(gamma_s[12], eq_k[(b + 32 - 7) & 31]), mul(gamma_s[13], eq_k[(b + 32 - 18) & 31]))
        if b >= 3:
            v3 = add(v3, mul(gamma_s[14], eq_k[b - 3]))
        bw256[3][b] = v3
        v4 = add(mul(gamma_s[15], eq_k[(b + 32 - 17) & 31]), mul(gamma_s[16], eq_k[(b + 32 - 19) & 31]))
        if b >= 10:
            v4 = add(v4, mul(gamma_s[17], eq_k[b - 10]))
        bw256[4][b] = v4

    wt512 = [[zero] * 5 for _ in range(len(sched.words512_priv_start))]
    wt256 = [[zero] * 5 for _ in range(len(sched.words256_priv_start))]
    pub_const = zero

    def add_ref(wr: Tuple[int, int], is_256: bool, prof: int, w: Tuple[int, ...]) -> None:
        nonlocal pub_const
        tag, val = wr
        if tag == 0:
            return
        if tag == 1:
            v = (val & 0xFFFFFFFF) if is_256 else val
            bw_p = bw256[prof] if is_256 else bw512[prof]
            acc = zero
            while v:
                lsb = v & -v
                bit = lsb.bit_length() - 1
                acc = add(acc, bw_p[bit])
                v ^= lsb
            pub_const = add(pub_const, mul(w, acc))
        elif tag == 2:
            wt512[val][prof] = add(wt512[val][prof], w)
        else:
            wt256[val][prof] = add(wt256[val][prof], w)

    for r, row in enumerate(sched.rows):
        is_256, e, f, g, a, b, c, w15, w2, _, _, _ = row
        er = eq_r[r]
        add_ref(e, is_256, 1, er)
        add_ref(e, is_256, 0, mul(er, gamma_s[3]))
        add_ref(f, is_256, 0, mul(er, gamma_s[4]))
        add_ref(g, is_256, 0, mul(er, gamma_s[5]))
        add_ref(a, is_256, 2, er)
        add_ref(a, is_256, 0, mul(er, gamma_s[9]))
        add_ref(b, is_256, 0, mul(er, gamma_s[10]))
        add_ref(c, is_256, 0, mul(er, gamma_s[11]))
        add_ref(w15, is_256, 3, er)
        add_ref(w2, is_256, 4, er)

    br_start = sched.blind_row_start()
    blind_row_w = [mul(eq_r[br_start + t], eq_k[0]) for t in range(BITGKR_BLIND_ROWS)]
    return {
        "pub_const": pub_const,
        "bw512": bw512,
        "bw256": bw256,
        "wt512": wt512,
        "wt256": wt256,
        "blind_row_w": blind_row_w,
        "gamma_s": list(gamma_s),
    }


def verify_sha_bitgkr(
    sched: ShaBitGkrSchedule,
    wire: Sequence[Tuple[int, ...]],
    sc9_t: int,
    sc5_t: int,
    sc2_gkr_t: int,
    tr: Transcript,
    ops: ExtFieldOps,
) -> Dict[str, object]:
    log_r = sched.log_r()
    scb_vars = sched.scb_vars()
    if len(wire) != sched.wire_ext_len():
        raise ValueError("bitgkr: invalid wire length")
    deg = ops.deg
    add, sub, mul, zero, one = ops.add, ops.sub, ops.mul, ops.zero, ops.one
    idx = 0

    # 1. Verify Sumcheck A
    if sc2_gkr_t > 1:
        tr.sks_stretch(sc2_gkr_t, 1)
    tau_r = [tr.challenge_ext_nonzero(deg) for _ in range(log_r)]
    alpha_e = [tr.challenge_ext(deg) for _ in range(3)]
    alpha_a = [tr.challenge_ext(deg) for _ in range(3)]
    alpha_w = [tr.challenge_ext(deg) for _ in range(3)]
    rho_a = tr.challenge_ext(deg)

    s_masked_a = wire[idx]
    idx += 1
    tr.absorb_ext(0x70, s_masked_a)

    cur_sum_a = s_masked_a
    r_eval = []
    for round_i in range(log_r):
        h0, h2, h3 = wire[idx], wire[idx + 1], wire[idx + 2]
        idx += 3
        tk = tau_r[round_i]
        h1 = mul(sub(cur_sum_a, mul(sub(one, tk), h0)), ops.inv(tk))
        tr.absorb_ext(0x71, h0)
        tr.absorb_ext(0x72, h2)
        tr.absorb_ext(0x73, h3)
        if sc5_t > 1:
            tr.sks_stretch(sc5_t, 1)
        ri = tr.challenge_ext(deg)
        r_eval.append(ri)
        cur_sum_a = eval_deg_n([h0, h1, h2, h3], ri, ops)

    k_eval = []
    for _ in range(BITGKR_LOG_K):
        g0, g2, g3, g4 = wire[idx], wire[idx + 1], wire[idx + 2], wire[idx + 3]
        idx += 4
        g1 = sub(cur_sum_a, g0)
        tr.absorb_ext(0x74, g0)
        tr.absorb_ext(0x75, g2)
        tr.absorb_ext(0x76, g3)
        tr.absorb_ext(0x77, g4)
        if sc5_t > 1:
            tr.sks_stretch(sc5_t, 1)
        kj = tr.challenge_ext(deg)
        k_eval.append(kj)
        cur_sum_a = eval_deg_n([g0, g1, g2, g3, g4], kj, ops)

    claims_c = list(wire[idx : idx + BITGKR_NUM_STREAMS])
    idx += BITGKR_NUM_STREAMS
    for cv in claims_c:
        tr.absorb_ext(0x78, cv)
    v_ma = wire[idx]
    idx += 1
    tr.absorb_ext(0x79, v_ma)

    wt1, wa, ww = build_bit_weights(alpha_e, alpha_a, alpha_w, ops)
    eq_k = build_eq_table(k_eval, ops)
    wt1_e = wa_e = ww_e = zero
    for k in range(BITGKR_N_BITS):
        ek = eq_k[k]
        wt1_e = add(wt1_e, mul(wt1[k], ek))
        wa_e = add(wa_e, mul(wa[k], ek))
        ww_e = add(ww_e, mul(ww[k], ek))
    gt1 = add(gate_xor3_ext(claims_c[0], claims_c[1], claims_c[2], ops), gate_ch_ext(claims_c[3], claims_c[4], claims_c[5], ops))
    ga = add(gate_xor3_ext(claims_c[6], claims_c[7], claims_c[8], ops), gate_maj_ext(claims_c[9], claims_c[10], claims_c[11], ops))
    gw = add(gate_xor3_ext(claims_c[12], claims_c[13], claims_c[14], ops), gate_xor3_ext(claims_c[15], claims_c[16], claims_c[17], ops))
    lhs_a = add(add(add(mul(wt1_e, gt1), mul(wa_e, ga)), mul(ww_e, gw)), mul(rho_a, v_ma))
    if lhs_a != cur_sum_a:
        raise ValueError("bitgkr: Sumcheck A final gate evaluation mismatch")

    # 2. Verify Sumcheck B
    if sc2_gkr_t > 1:
        tr.sks_stretch(sc2_gkr_t, 1)
    gamma_s = [tr.challenge_ext(deg) for _ in range(BITGKR_NUM_STREAMS)]
    tau_d = [tr.challenge_ext_nonzero(deg) for _ in range(scb_vars)]
    rho_r8 = tr.challenge_ext(deg)
    rho_top1 = tr.challenge_ext(deg)
    rho_top2 = tr.challenge_ext(deg)
    rho_b = tr.challenge_ext(deg)

    sum_gamma_c = zero
    for s in range(BITGKR_NUM_STREAMS):
        sum_gamma_c = add(sum_gamma_c, mul(gamma_s[s], claims_c[s]))

    s_masked_b = wire[idx]
    idx += 1
    tr.absorb_ext(0x7A, s_masked_b)

    cur_sum_b = s_masked_b
    r_d = []
    for _ in range(scb_vars):
        g9 = wire[idx : idx + 9]
        idx += 9
        for i in range(9):
            tr.absorb_ext(0x80 + i, g9[i])
        g1 = sub(cur_sum_b, g9[0])
        if sc9_t > 1:
            tr.sks_stretch(sc9_t, 1)
        rdk = tr.challenge_ext(deg)
        r_d.append(rdk)
        cur_sum_b = eval_deg_n([g9[0], g1] + list(g9[1:]), rdk, ops)

    v_d = wire[idx]
    v_mb = wire[idx + 1]
    idx += 2
    assert idx == len(wire)
    tr.absorb_ext(0x8A, v_d)
    tr.absorb_ext(0x8B, v_mb)

    # Evaluate L_b1(r_d), L_b2(r_d), and eq(tau_d, r_d)
    bsw = compute_bit_stream_weights(sched, r_eval, k_eval, gamma_s, ops)
    eq_d = build_eq_table(r_d, ops)
    eq_tau_d = build_eq_table(tau_d, ops)
    bw512 = bsw["bw512"]
    bw256 = bsw["bw256"]
    wt512 = bsw["wt512"]
    wt256 = bsw["wt256"]

    scale_fp = ops.scale_fp
    s512 = [[zero] * 22 for _ in range(5)]
    top512 = zero
    for w, wt in enumerate(wt512):
        base_d = w * 22
        for p in range(5):
            wp = wt[p]
            if wp != zero:
                sp = s512[p]
                for l in range(22):
                    sp[l] = add(sp[l], mul(wp, eq_d[base_d + l]))
        top_idx = base_d + 21
        top512 = add(top512, mul(eq_tau_d[top_idx], eq_d[top_idx]))

    lb1_eval = mul(rho_top1, top512)
    lb2_eval = mul(rho_top2, top512)
    for p in range(5):
        bwp = bw512[p]
        sp = s512[p]
        for l in range(22):
            v_s = sp[l]
            if v_s == zero:
                continue
            b0 = 3 * l
            c0 = bwp[b0]
            if b0 + 1 < 64:
                c1, c2 = bwp[b0 + 1], bwp[b0 + 2]
            else:
                c1 = c2 = zero
            lb1_eval = add(lb1_eval, mul(v_s, sub(c1, scale_fp(c0, 2))))
            lb2_eval = add(lb2_eval, mul(v_s, sub(c2, scale_fp(c0, 4))))

    off256 = sched.off256()
    s256 = [[zero] * 11 for _ in range(5)]
    top256 = zero
    for w, wt in enumerate(wt256):
        base_d = off256 + w * 11
        for p in range(5):
            wp = wt[p]
            if wp != zero:
                sp = s256[p]
                for l in range(11):
                    sp[l] = add(sp[l], mul(wp, eq_d[base_d + l]))
        top_idx = base_d + 10
        top256 = add(top256, mul(eq_tau_d[top_idx], eq_d[top_idx]))

    lb2_eval = add(lb2_eval, mul(rho_top2, top256))
    for p in range(5):
        bwp = bw256[p]
        sp = s256[p]
        for l in range(11):
            v_s = sp[l]
            if v_s == zero:
                continue
            b0 = 3 * l
            c0 = bwp[b0]
            c1 = bwp[b0 + 1]
            c2 = bwp[b0 + 2] if b0 + 2 < 32 else zero
            lb1_eval = add(lb1_eval, mul(v_s, sub(c1, scale_fp(c0, 2))))
            lb2_eval = add(lb2_eval, mul(v_s, sub(c2, scale_fp(c0, 4))))

    eq_tau_rd = one
    for i in range(scb_vars):
        eq_tau_rd = mul(eq_tau_rd, add(mul(sub(one, tau_d[i]), sub(one, r_d[i])), mul(tau_d[i], r_d[i])))
    chk_b = add(
        add(
            add(mul(lb1_eval, eval_b1_ext(v_d, ops)), mul(lb2_eval, eval_b2_ext(v_d, ops))),
            mul(mul(rho_r8, eq_tau_rd), eval_r8_ext(v_d, ops)),
        ),
        mul(rho_b, v_mb),
    )
    if chk_b != cur_sum_b:
        raise ValueError("bitgkr: Sumcheck B final evaluation mismatch")

    # Compute public constant sum pub_rhs of M_rhs
    eq_r_tau = build_eq_table(tau_r, ops)
    pub_rhs = zero
    for r, row in enumerate(sched.rows):
        is_256 = row[0]
        er = eq_r_tau[r]
        n_l = 2 if is_256 else 3
        for eq_opt, alphas in ((row[9], alpha_e), (row[10], alpha_a), (row[11], alpha_w)):
            if eq_opt is None:
                continue
            const_sub = eq_opt[0]
            for l in range(n_l):
                if const_sub[l] != 0:
                    pub_rhs = sub(pub_rhs, scale_fp(mul(er, alphas[l]), const_sub[l]))

    return {
        "tau_r": tau_r,
        "alpha_e": alpha_e,
        "alpha_a": alpha_a,
        "alpha_w": alpha_w,
        "rho_a": rho_a,
        "s_masked_a": s_masked_a,
        "r_eval": r_eval,
        "k_eval": k_eval,
        "v_ma": v_ma,
        "bsw": bsw,
        "sum_gamma_c": sum_gamma_c,
        "rho_b": rho_b,
        "s_masked_b": s_masked_b,
        "r_d": r_d,
        "eq_d": eq_d,
        "v_d": v_d,
        "v_mb": v_mb,
        "pub_rhs": pub_rhs,
    }


def apply_lift_basis(
    x_g: Tuple[int, ...], u_basis: Sequence[Tuple[int, ...]], p_ops: ExtFieldOps
) -> Tuple[int, ...]:
    P = KOALA_P
    p_deg = p_ops.deg
    if len(x_g) == 5:
        x0, x1, x2, x3, x4 = x_g
        u0, u1, u2, u3, u4 = u_basis
        return tuple((x0 * u0[d] + x1 * u1[d] + x2 * u2[d] + x3 * u3[d] + x4 * u4[d]) % P for d in range(p_deg))
    x0, x1, x2, x3, x4, x5 = x_g
    u0, u1, u2, u3, u4, u5 = u_basis
    return tuple(
        (x0 * u0[d] + x1 * u1[d] + x2 * u2[d] + x3 * u3[d] + x4 * u4[d] + x5 * u5[d]) % P
        for d in range(p_deg)
    )


def scale_lift_basis(
    s_g: Tuple[int, ...], u_basis: Sequence[Tuple[int, ...]], g_ops: ExtFieldOps, p_ops: ExtFieldOps
) -> List[Tuple[int, ...]]:
    out = []
    for b in range(g_ops.deg):
        eb = tuple(1 if j == b else 0 for j in range(g_ops.deg))
        out.append(apply_lift_basis(g_ops.mul(s_g, eb), u_basis, p_ops))
    return out


def compute_batched_pub_total_vk(
    vk: VerifierKey,
    layout: ZkPolyLayout,
    pub_inputs: Sequence[int],
    eq_c: Sequence[Tuple[int, ...]],
    eq_b: Sequence[Tuple[int, ...]],
    beta: Tuple[int, ...],
    gamma: Tuple[int, ...],
    lam_abc: Sequence[Tuple[int, ...]],
    lam_p: Sequence[Tuple[int, ...]],
    lam_q: Sequence[Tuple[int, ...]],
    ops: ExtFieldOps,
) -> Tuple[int, ...]:
    P = KOALA_P
    n_bot = len(eq_b)
    num_pub = vk.num_pub
    l_len = vk.num_lookups
    t_len = layout.t_len
    pal = vk.palette
    pub_in_p = [0] + list(pub_inputs)
    pub_acc_tot = ops.zero
    add, sub, mul, neg, scale_fp = ops.add, ops.sub, ops.mul, ops.neg, ops.scale_fp

    def add_csr_pub(vars_arr: array, cidx_arr: array, p0: int, p1: int, w_c: Tuple[int, ...]) -> None:
        nonlocal pub_acc_tot
        pa = 0
        for t in range(p0, p1):
            v = vars_arr[t]
            if v == 0:
                pa += pal[cidx_arr[t]]
            elif v <= num_pub:
                pa += pal[cidx_arr[t]] * pub_in_p[v]
        if pa:
            pub_acc_tot = add(pub_acc_tot, scale_fp(w_c, pa % P))

    # 1. R1CS constraints
    r_ptr = vk.r1cs_lc_ptr
    r_var = vk.r1cs_var
    r_cidx = vk.r1cs_cidx
    la, lb, lc = lam_abc
    for i in range(vk.num_constraints):
        e = eq_c[i]
        b3 = 3 * i
        p0, p1, p2, p3 = r_ptr[b3], r_ptr[b3 + 1], r_ptr[b3 + 2], r_ptr[b3 + 3]
        if p0 < p1:
            add_csr_pub(r_var, r_cidx, p0, p1, mul(la, e))
        if p1 < p2:
            add_csr_pub(r_var, r_cidx, p1, p2, mul(lb, e))
        if p2 < p3:
            add_csr_pub(r_var, r_cidx, p2, p3, mul(lc, e))

    # 2. LogUp lookup queries
    l_tid = vk.lookup_tid
    l_cptr = vk.lookup_col_ptr
    c_tptr = vk.col_term_ptr
    l_var = vk.lookup_var
    l_cidx = vk.lookup_cidx
    q_bot = n_bot // 4
    real_per_q = q_bot - 2
    for idx in range(l_len):
        raw_b = idx // LOGUP_BOT_K
        k = idx % LOGUP_BOT_K
        j = (raw_b // real_per_q) * q_bot + (raw_b % real_per_q)
        e = eq_b[j]
        pub_acc_tot = add(pub_acc_tot, mul(lam_p[k], e))
        lqe = mul(lam_q[k], e)
        pub_acc_tot = add(pub_acc_tot, mul(lqe, sub(beta, ops.from_fp(l_tid[idx]))))
        neg_lqe = neg(lqe)
        g_pow = gamma
        for ci in range(l_cptr[idx], l_cptr[idx + 1]):
            t0, t1 = c_tptr[ci], c_tptr[ci + 1]
            if t0 < t1:
                add_csr_pub(l_var, l_cidx, t0, t1, mul(neg_lqe, g_pow))
            g_pow = mul(g_pow, gamma)

    # 3. Public lookup tables
    start_t = 0
    val_off = 0
    t_vals = vk.table_vals
    for ti in range(vk.num_tables):
        tid_ext = ops.from_fp(vk.table_id[ti])
        arity = vk.table_arity[ti]
        nrows = vk.table_row_count[ti]
        g_pows = [gamma]
        for _ in range(1, arity):
            g_pows.append(mul(g_pows[-1], gamma))
        for local_i in range(nrows):
            flat_t = start_t + local_i
            idx = l_len + flat_t
            raw_b = idx // LOGUP_BOT_K
            k = idx % LOGUP_BOT_K
            j = (raw_b // real_per_q) * q_bot + (raw_b % real_per_q)
            e = eq_b[j]
            t_val = tid_ext
            base_v = val_off + local_i * arity
            for a_i in range(arity):
                t_val = add(t_val, scale_fp(g_pows[a_i], t_vals[base_v + a_i]))
            pub_acc_tot = add(pub_acc_tot, mul(mul(lam_q[k], e), sub(beta, t_val)))
        start_t += nrows
        val_off += nrows * arity

    # 4. Padded real slots (p=0, q=1)
    total_real_slots = LOGUP_BOT_K * (n_bot - LOGUP_BLIND_BUCKETS)
    for idx in range(l_len + t_len, total_real_slots):
        j, k = real_entry_to_bucket_lane(idx, n_bot)
        pub_acc_tot = add(pub_acc_tot, mul(lam_q[k], eq_b[j]))

    # 5. Cyclic LogUp blinding pairs public beta term
    for t in range(4):
        j_pos = (t + 1) * q_bot - 2
        j_neg = (((t + 1) % 4) + 1) * q_bot - 1
        e_sum = add(eq_b[j_pos], eq_b[j_neg])
        for k in range(LOGUP_BOT_K):
            pub_acc_tot = add(pub_acc_tot, mul(mul(lam_q[k], e_sum), beta))

    return pub_acc_tot


def eval_batched_priv_and_bitgkr_at_folded_vk(
    vk: VerifierKey,
    layout: ZkPolyLayout,
    eq_c: Sequence[Tuple[int, ...]],
    eq_b: Sequence[Tuple[int, ...]],
    gamma: Tuple[int, ...],
    lam_abc: Sequence[Tuple[int, ...]],
    lam_p: Sequence[Tuple[int, ...]],
    lam_q: Sequence[Tuple[int, ...]],
    mask_checks: Sequence[Tuple],
    bitgkr_vout: Optional[Dict[str, object]],
    bg_lams: Optional[Tuple[Tuple[int, ...], ...]],
    all_alphas: Sequence[Tuple[int, ...]],
    final_coeffs: Sequence[Tuple[int, ...]],
    u_basis: Sequence[Tuple[int, ...]],
    g_ops: ExtFieldOps,
    p_ops: ExtFieldOps,
) -> Tuple[int, ...]:
    P = KOALA_P
    p_deg = p_ops.deg
    eq_lo = build_eq_table(all_alphas, p_ops)
    # Materialize flat w_all[p_idx] = eq_lo[p_idx & lo_mask] * final_coeffs[p_idx >> folded_vars] once!
    w_all = [p_ops.mul(e, fc) for fc in final_coeffs for e in eq_lo]
    w_cols = [[e[d] for e in w_all] for d in range(p_deg)]

    n_bot = len(eq_b)
    num_pub = vk.num_pub
    num_priv = layout.num_priv
    l_len = vk.num_lookups
    t_len = layout.t_len

    dps = layout.data_per_slice
    ssz = layout.slice_sz
    bps = layout.blind_per_slice
    num_slices = layout.n_w // ssz
    bs_table = [layout.blind_start_in_slice(c) for c in range(num_slices)]
    priv_to_pidx = [0] * (num_priv + t_len)
    for slot in range(num_priv + t_len):
        c = slot // dps
        rem = slot % dps
        bs = bs_table[c]
        priv_to_pidx[slot] = c * ssz + (rem if rem < bs else rem + bps)

    var_base = 1 + num_pub
    pal = vk.palette
    acc = p_ops.zero
    p_add, p_sub, p_mul, p_scale = p_ops.add, p_ops.sub, p_ops.mul, p_ops.scale_fp
    g_add, g_sub, g_mul, g_neg, g_zero = g_ops.add, g_ops.sub, g_ops.mul, g_ops.neg, g_ops.zero

    if p_deg == 5:
        w0, w1, w2, w3, w4 = w_cols

        def eval_csr_priv(vars_arr: array, cidx_arr: array, p0: int, p1: int, w_g: Tuple[int, ...]) -> None:
            nonlocal acc
            s0 = s1 = s2 = s3 = s4 = 0
            for t in range(p0, p1):
                v = vars_arr[t]
                if v > num_pub:
                    cf = pal[cidx_arr[t]]
                    pi = priv_to_pidx[v - var_base]
                    s0 += w0[pi] * cf
                    s1 += w1[pi] * cf
                    s2 += w2[pi] * cf
                    s3 += w3[pi] * cf
                    s4 += w4[pi] * cf
            if s0 or s1 or s2 or s3 or s4:
                acc = p_add(acc, p_mul(apply_lift_basis(w_g, u_basis, p_ops), (s0 % P, s1 % P, s2 % P, s3 % P, s4 % P)))
    elif p_deg == 6:
        w0, w1, w2, w3, w4, w5 = w_cols

        def eval_csr_priv(vars_arr: array, cidx_arr: array, p0: int, p1: int, w_g: Tuple[int, ...]) -> None:
            nonlocal acc
            s0 = s1 = s2 = s3 = s4 = s5 = 0
            for t in range(p0, p1):
                v = vars_arr[t]
                if v > num_pub:
                    cf = pal[cidx_arr[t]]
                    pi = priv_to_pidx[v - var_base]
                    s0 += w0[pi] * cf
                    s1 += w1[pi] * cf
                    s2 += w2[pi] * cf
                    s3 += w3[pi] * cf
                    s4 += w4[pi] * cf
                    s5 += w5[pi] * cf
            if s0 or s1 or s2 or s3 or s4 or s5:
                acc = p_add(
                    acc, p_mul(apply_lift_basis(w_g, u_basis, p_ops), (s0 % P, s1 % P, s2 % P, s3 % P, s4 % P, s5 % P))
                )
    else:
        w0, w1, w2, w3, w4, w5, w6 = w_cols

        def eval_csr_priv(vars_arr: array, cidx_arr: array, p0: int, p1: int, w_g: Tuple[int, ...]) -> None:
            nonlocal acc
            s0 = s1 = s2 = s3 = s4 = s5 = s6 = 0
            for t in range(p0, p1):
                v = vars_arr[t]
                if v > num_pub:
                    cf = pal[cidx_arr[t]]
                    pi = priv_to_pidx[v - var_base]
                    s0 += w0[pi] * cf
                    s1 += w1[pi] * cf
                    s2 += w2[pi] * cf
                    s3 += w3[pi] * cf
                    s4 += w4[pi] * cf
                    s5 += w5[pi] * cf
                    s6 += w6[pi] * cf
            if s0 or s1 or s2 or s3 or s4 or s5 or s6:
                acc = p_add(
                    acc,
                    p_mul(
                        apply_lift_basis(w_g, u_basis, p_ops),
                        (s0 % P, s1 % P, s2 % P, s3 % P, s4 % P, s5 % P, s6 % P),
                    ),
                )

    # 1. R1CS constraints
    r_ptr = vk.r1cs_lc_ptr
    r_var = vk.r1cs_var
    r_cidx = vk.r1cs_cidx
    la, lb, lc = lam_abc
    for i in range(vk.num_constraints):
        e = eq_c[i]
        b3 = 3 * i
        p0, p1, p2, p3 = r_ptr[b3], r_ptr[b3 + 1], r_ptr[b3 + 2], r_ptr[b3 + 3]
        if p0 < p1:
            eval_csr_priv(r_var, r_cidx, p0, p1, g_mul(la, e))
        if p1 < p2:
            eval_csr_priv(r_var, r_cidx, p1, p2, g_mul(lb, e))
        if p2 < p3:
            eval_csr_priv(r_var, r_cidx, p2, p3, g_mul(lc, e))

    # 2. LogUp lookup queries
    l_cptr = vk.lookup_col_ptr
    c_tptr = vk.col_term_ptr
    l_var = vk.lookup_var
    l_cidx = vk.lookup_cidx
    q_bot = n_bot // 4
    real_per_q = q_bot - 2
    for idx in range(l_len):
        raw_b = idx // LOGUP_BOT_K
        k = idx % LOGUP_BOT_K
        j = (raw_b // real_per_q) * q_bot + (raw_b % real_per_q)
        neg_lqe = g_neg(g_mul(lam_q[k], eq_b[j]))
        g_pow = gamma
        for ci in range(l_cptr[idx], l_cptr[idx + 1]):
            t0, t1 = c_tptr[ci], c_tptr[ci + 1]
            if t0 < t1:
                eval_csr_priv(l_var, l_cidx, t0, t1, g_mul(neg_lqe, g_pow))
            g_pow = g_mul(g_pow, gamma)

    # 3. Table multiplicities
    for flat_t in range(t_len):
        idx = l_len + flat_t
        raw_b = idx // LOGUP_BOT_K
        k = idx % LOGUP_BOT_K
        j = (raw_b // real_per_q) * q_bot + (raw_b % real_per_q)
        p_idx = priv_to_pidx[num_priv + flat_t]
        acc = p_sub(acc, p_mul(apply_lift_basis(g_mul(lam_p[k], eq_b[j]), u_basis, p_ops), w_all[p_idx]))

    # 4. Cyclic LogUp blinding pairs
    for t in range(4):
        j_pos = (t + 1) * q_bot - 2
        j_neg = (((t + 1) % 4) + 1) * q_bot - 1
        e_pos = eq_b[j_pos]
        e_neg = eq_b[j_neg]
        e_diff = g_sub(e_pos, e_neg)
        e_sum = g_add(e_pos, e_neg)
        for k in range(LOGUP_BOT_K):
            pair_id = t * LOGUP_BOT_K + k
            idx_m = layout.slot_to_poly_idx(layout.logup_blind_start + 2 * pair_id)
            idx_r = layout.slot_to_poly_idx(layout.logup_blind_start + 2 * pair_id + 1)
            acc = p_add(acc, p_mul(apply_lift_basis(g_mul(lam_p[k], e_diff), u_basis, p_ops), w_all[idx_m]))
            acc = p_sub(acc, p_mul(apply_lift_basis(g_mul(lam_q[k], e_sum), u_basis, p_ops), w_all[idx_r]))

    # 5. CFS17 mask checks (SC1 with zero-sum a0 splits + all LogUp-GKR layers)
    for start_slot, m, d_mask, eq_tau, r_pt, ls, le, split_a0 in mask_checks:
        for p_idx, coeff in cfs_mask_linear_terms(
            layout, start_slot, m, d_mask, eq_tau, r_pt, ls, le, g_ops, with_a0_splits=split_a0
        ):
            acc = p_add(acc, p_mul(apply_lift_basis(coeff, u_basis, p_ops), w_all[p_idx]))

    # 6. 3-Bit SHA Virtual Bit-GKR linear terms (`M_rhs`, `M_blind`, `L_x`, `D(r_d)`, `mask_sca`, `mask_scb`)
    if bitgkr_vout is not None and bg_lams is not None:
        sched = vk.sha_bitgkr
        lam_rhs, lam_stream, lam_d, lam_ma_eval, lam_mb_eval = bg_lams
        u_rhs = scale_lift_basis(lam_rhs, u_basis, g_ops, p_ops)
        u_stream = scale_lift_basis(lam_stream, u_basis, g_ops, p_ops)
        u_d = scale_lift_basis(lam_d, u_basis, g_ops, p_ops)
        eq_r = build_eq_table(bitgkr_vout["tau_r"], g_ops)  # type: ignore[arg-type]
        alpha_e = bitgkr_vout["alpha_e"]  # type: ignore[assignment]
        alpha_a = bitgkr_vout["alpha_a"]  # type: ignore[assignment]
        alpha_w = bitgkr_vout["alpha_w"]  # type: ignore[assignment]
        p8_8 = (1, 8, 64, 512, 4096, 32768, 262144, 2097152)
        p8_6 = (1, 8, 64, 512, 4096, 32768)

        def eval_rhs_eq(eq_opt: Optional[Tuple], is_256: bool, alphas: Sequence[Tuple[int, ...]], er: Tuple[int, ...]) -> None:
            nonlocal acc
            if eq_opt is None:
                return
            _, carry_slots, ops_list = eq_opt
            n_l = 2 if is_256 else 3
            wp0 = apply_lift_basis(g_mul(er, alphas[0]), u_rhs, p_ops)
            wp1 = apply_lift_basis(g_mul(er, alphas[1]), u_rhs, p_ops)
            wp2 = apply_lift_basis(g_mul(er, alphas[2]), u_rhs, p_ops) if n_l == 3 else p_ops.zero
            for op in ops_list:
                tag = op[0]
                sign = op[2]
                if tag == 0:  # Limbs3_64
                    s = op[1]
                    s0 = p_ops.zero
                    s1 = p_ops.zero
                    for j in range(8):
                        p8 = p8_8[j]
                        s0 = p_add(s0, p_scale(w_all[priv_to_pidx[s + j]], p8))
                        s1 = p_add(s1, p_scale(w_all[priv_to_pidx[s + 8 + j]], p8))
                    s2 = p_ops.zero
                    for j in range(6):
                        s2 = p_add(s2, p_scale(w_all[priv_to_pidx[s + 16 + j]], p8_6[j]))
                    term = p_add(p_add(p_mul(wp0, s0), p_mul(wp1, s1)), p_mul(wp2, s2))
                elif tag == 1:  # Bytes64
                    psl = op[1]
                    s0 = p_add(
                        p_add(w_all[priv_to_pidx[psl[0]]], p_scale(w_all[priv_to_pidx[psl[1]]], 256)),
                        p_scale(w_all[priv_to_pidx[psl[2]]], 65536),
                    )
                    s1 = p_add(
                        p_add(w_all[priv_to_pidx[psl[3]]], p_scale(w_all[priv_to_pidx[psl[4]]], 256)),
                        p_scale(w_all[priv_to_pidx[psl[5]]], 65536),
                    )
                    s2 = p_add(w_all[priv_to_pidx[psl[6]]], p_scale(w_all[priv_to_pidx[psl[7]]], 256))
                    term = p_add(p_add(p_mul(wp0, s0), p_mul(wp1, s1)), p_mul(wp2, s2))
                elif tag == 2:  # Limbs3_32
                    s = op[1]
                    s0 = p_ops.zero
                    for j in range(8):
                        s0 = p_add(s0, p_scale(w_all[priv_to_pidx[s + j]], p8_8[j]))
                    s1 = p_add(
                        p_add(w_all[priv_to_pidx[s + 8]], p_scale(w_all[priv_to_pidx[s + 9]], 8)),
                        p_scale(w_all[priv_to_pidx[s + 10]], 64),
                    )
                    term = p_add(p_mul(wp0, s0), p_mul(wp1, s1))
                else:  # Bytes32
                    psl = op[1]
                    s0 = p_add(
                        p_add(w_all[priv_to_pidx[psl[0]]], p_scale(w_all[priv_to_pidx[psl[1]]], 256)),
                        p_scale(w_all[priv_to_pidx[psl[2]]], 65536),
                    )
                    s1 = w_all[priv_to_pidx[psl[3]]]
                    term = p_add(p_mul(wp0, s0), p_mul(wp1, s1))
                acc = p_add(acc, term) if sign >= 0 else p_sub(acc, term)

            shifts = (1 << 24, 1 << 8, 0) if is_256 else (1 << 24, 1 << 24, 1 << 16)
            wps = (wp0, wp1, wp2)
            for l in range(n_l):
                acc = p_add(acc, p_mul(wps[l], p_scale(w_all[priv_to_pidx[carry_slots[l]]], shifts[l])))
                if l > 0:
                    acc = p_sub(acc, p_mul(wps[l], w_all[priv_to_pidx[carry_slots[l - 1]]]))

        for r, row in enumerate(sched.rows):
            is_256 = row[0]
            er = eq_r[r]
            eval_rhs_eq(row[9], is_256, alpha_e, er)
            eval_rhs_eq(row[10], is_256, alpha_a, er)
            eval_rhs_eq(row[11], is_256, alpha_w, er)

        wt1_0 = g_add(alpha_e[0], alpha_a[0])
        wa_0 = alpha_a[0]
        ww_0 = alpha_w[0]
        br_start = sched.blind_row_start()
        for t, (_, outs, _) in enumerate(sched.blind_rows):
            er = eq_r[br_start + t]
            acc = p_add(acc, p_mul(apply_lift_basis(g_mul(er, wt1_0), u_rhs, p_ops), w_all[priv_to_pidx[outs[0]]]))
            acc = p_add(acc, p_mul(apply_lift_basis(g_mul(er, wa_0), u_rhs, p_ops), w_all[priv_to_pidx[outs[1]]]))
            acc = p_add(acc, p_mul(apply_lift_basis(g_mul(er, ww_0), u_rhs, p_ops), w_all[priv_to_pidx[outs[2]]]))

        bsw = bitgkr_vout["bsw"]  # type: ignore[assignment]
        blind_row_w = bsw["blind_row_w"]
        gamma_s = bsw["gamma_s"]
        for t, (u_priv, _, _) in enumerate(sched.blind_rows):
            bw = blind_row_w[t]
            for s in range(BITGKR_NUM_STREAMS):
                acc = p_add(acc, p_mul(apply_lift_basis(g_mul(bw, gamma_s[s]), u_stream, p_ops), w_all[priv_to_pidx[u_priv[s]]]))

        bw512 = bsw["bw512"]
        for w, wt in enumerate(bsw["wt512"]):
            s_priv = sched.words512_priv_start[w]
            nz_p = [(p, wt[p]) for p in range(5) if wt[p] != g_zero]
            for l in range(22):
                b0 = 3 * l
                c0 = g_zero
                for p, wp in nz_p:
                    c0 = g_add(c0, g_mul(wp, bw512[p][b0]))
                if c0 != g_zero:
                    acc = p_add(acc, p_mul(apply_lift_basis(c0, u_stream, p_ops), w_all[priv_to_pidx[s_priv + l]]))

        bw256 = bsw["bw256"]
        for w, wt in enumerate(bsw["wt256"]):
            s_priv = sched.words256_priv_start[w]
            nz_p = [(p, wt[p]) for p in range(5) if wt[p] != g_zero]
            for l in range(11):
                b0 = 3 * l
                c0 = g_zero
                for p, wp in nz_p:
                    c0 = g_add(c0, g_mul(wp, bw256[p][b0]))
                if c0 != g_zero:
                    acc = p_add(acc, p_mul(apply_lift_basis(c0, u_stream, p_ops), w_all[priv_to_pidx[s_priv + l]]))

        eq_d = bitgkr_vout["eq_d"]  # type: ignore[assignment]
        real_d_priv = sched.build_real_d_priv_slots()
        for j, ps in enumerate(real_d_priv):
            acc = p_add(acc, p_mul(apply_lift_basis(eq_d[j], u_d, p_ops), w_all[priv_to_pidx[ps]]))
        d_blind_start = sched.d_blind_start()
        for i in range(BITGKR_D_BLIND_LEN):
            j = d_blind_start + i
            acc = p_add(
                acc, p_mul(apply_lift_basis(eq_d[j], u_d, p_ops), w_all[layout.slot_to_poly_idx(layout.bitgkr_d_blind_start + i)])
            )

        for p_idx, coeff in sca_mask_linear_terms(
            layout,
            layout.sca_mask_start,
            bitgkr_vout["tau_r"],  # type: ignore[arg-type]
            bitgkr_vout["r_eval"],  # type: ignore[arg-type]
            bitgkr_vout["k_eval"],  # type: ignore[arg-type]
            g_mul(lam_rhs, bitgkr_vout["rho_a"]),  # type: ignore[arg-type]
            lam_ma_eval,
            g_ops,
        ):
            acc = p_add(acc, p_mul(apply_lift_basis(coeff, u_basis, p_ops), w_all[p_idx]))
        for p_idx, coeff in scb_mask_linear_terms(
            layout,
            layout.scb_mask_start,
            bitgkr_vout["r_d"],  # type: ignore[arg-type]
            g_neg(g_mul(lam_stream, bitgkr_vout["rho_b"])),  # type: ignore[arg-type]
            lam_mb_eval,
            g_ops,
        ):
            acc = p_add(acc, p_mul(apply_lift_basis(coeff, u_basis, p_ops), w_all[p_idx]))

    return acc


def absorb_whir_config(tr: Transcript, cfg: Dict) -> None:
    buf = bytearray()
    buf += struct.pack(
        "<4I", cfg["num_vars"], cfg["digest_bytes"], cfg["ood_samples"], len(cfg["fold_ks"])
    )
    for k in cfg["fold_ks"]:
        buf += struct.pack("<I", k)
    for r in cfg["inv_rate_log2s"]:
        buf += struct.pack("<I", r)
    for q in cfg["queries"]:
        buf += struct.pack("<I", q)
    for p in cfg["pow_bits"]:
        buf += struct.pack("<I", p)
    tr.absorb_bytes(0x05, bytes(buf))

    sks = cfg["sks"]
    if sks is not None:
        sbuf = bytearray()
        sbuf += struct.pack(
            "<2I7Q",
            sks["ext_gkr_deg"],
            sks["ext_pcs_deg"],
            sks["sc9_t"],
            sks["sc5_t"],
            sks["sc3_t"],
            sks["sc2_gkr_t"],
            sks["sc2_pcs_t"],
            sks["logup_t"],
            sks["batch_t"],
        )
        for db in sks["dom_base_log2s"]:
            sbuf += struct.pack("<I", db)
        for cc in sks["coset_counts"]:
            sbuf += struct.pack("<I", cc)
        for m in sks["bchks_ms"]:
            sbuf += struct.pack("<I", m)
        for fts in sks["fold_ts"]:
            sbuf += struct.pack("<I", len(fts))
            for t in fts:
                sbuf += struct.pack("<Q", t)
        for st in sks["shift_ts"]:
            sbuf += struct.pack("<Q", st)
        for qt in sks["query_t_effs"]:
            sbuf += struct.pack("<Q", qt)
        for kb in sks["k_branches"]:
            sbuf += struct.pack("<I", kb)
        for pp in sks["query_p_pows"]:
            sbuf += struct.pack("<Q", pp)
        tr.absorb_bytes(0x07, bytes(sbuf))


def round_domain(cfg: Dict, r: int, cur_vars: int) -> Tuple[int, int]:
    sks = cfg["sks"]
    if sks is not None:
        return sks["dom_base_log2s"][r], sks["coset_counts"][r]
    dom_log2 = cur_vars + cfg["inv_rate_log2s"][r]
    if dom_log2 <= 24:
        return dom_log2, 1
    return 24, 1 << (dom_log2 - 24)


def fold_bitrev_coset_ext_multi(
    coset_evals: Sequence[Tuple[int, ...]],
    coset_idx: int,
    dom_base_log2: int,
    coset_count: int,
    alphas: Sequence[Tuple[int, ...]],
    ops: ExtFieldOps,
) -> Tuple[Tuple[int, ...], int]:
    k = len(alphas)
    local_bits = dom_base_log2 - k
    coset_c = coset_idx >> local_bits
    local_l = coset_idx & ((1 << local_bits) - 1)
    shift = 1 if coset_c == 0 else pow(KOALA_W, coset_c, KOALA_P)
    w_dom = two_adic_root(dom_base_log2)
    base_idx = local_l << k
    xs = [
        (shift * pow(w_dom, bit_reverse(base_idx + off, dom_base_log2), KOALA_P)) % KOALA_P
        for off in range(1 << k)
    ]
    vals = list(coset_evals)
    for alpha in alphas:
        oma = ops.sub(ops.one, alpha)
        half = len(vals) // 2
        nxt_v = []
        nxt_x = []
        for j in range(half):
            f_pos, f_neg = vals[2 * j], vals[2 * j + 1]
            x = xs[2 * j]
            f_even = ops.scale_fp(ops.add(f_pos, f_neg), INV_TWO)
            f_odd = ops.scale_fp(ops.sub(f_pos, f_neg), (INV_TWO * fp_inv(x)) % KOALA_P)
            nxt_v.append(ops.add(ops.mul(oma, f_even), ops.mul(alpha, f_odd)))
            nxt_x.append((x * x) % KOALA_P)
        vals, xs = nxt_v, nxt_x
    return vals[0], xs[0]


def eval_univariate_ext(coeffs: Sequence[Tuple[int, ...]], y: Tuple[int, ...], ops: ExtFieldOps) -> Tuple[int, ...]:
    acc = ops.zero
    for c in reversed(coeffs):
        acc = ops.add(ops.mul(acc, y), c)
    return acc


def lift_and_mix(x_g: Tuple[int, ...], gmix_pows: Sequence[Tuple[int, ...]], p_ops: ExtFieldOps) -> Tuple[int, ...]:
    acc = p_ops.from_fp(x_g[0])
    for d in range(1, len(x_g)):
        acc = p_ops.add(acc, p_ops.scale_fp(gmix_pows[d], x_g[d]))
    return acc


def whir_verify_chained_mixed(
    cfg: Dict,
    tr: Transcript,
    root0: bytes,
    z: Sequence[Tuple[int, ...]],
    claimed_v: Tuple[int, ...],
    extra_sparse: Optional[Tuple[Sequence[Tuple[int, Tuple[int, ...]]], Tuple[int, ...]]],
    proof_bytes: bytes,
    g_ops: ExtFieldOps,
    p_ops: ExtFieldOps,
    extra_fused: Optional[
        Tuple[
            Tuple[int, ...],
            Callable[[Sequence[Tuple[int, ...]], Sequence[Tuple[int, ...]], Sequence[Tuple[int, ...]]], Tuple[int, ...]],
        ]
    ] = None,
) -> None:
    if extra_sparse is not None and extra_fused is not None:
        raise ValueError("whir: cannot supply both sparse and fused extra")
    sks = cfg["sks"]
    num_rounds = len(cfg["fold_ks"])
    digest_bytes = cfg["digest_bytes"]
    pos = 0

    def read_bytes(n: int) -> bytes:
        nonlocal pos
        if pos + n > len(proof_bytes):
            raise ValueError("whir: proof EOF")
        s = proof_bytes[pos : pos + n]
        pos += n
        return s

    def read_u32() -> int:
        return struct.unpack("<I", read_bytes(4))[0]

    def read_u64() -> int:
        return struct.unpack("<Q", read_bytes(8))[0]

    def read_fp(cnt: int) -> List[int]:
        nonlocal pos
        v, pos = unpack_fp_slice(proof_bytes, pos, cnt)
        return v

    def read_ext_p(cnt: int) -> List[Tuple[int, ...]]:
        nonlocal pos
        v, pos = unpack_ext_slice(proof_bytes, pos, cnt, p_ops.deg)
        return v

    absorb_whir_config(tr, cfg)
    tr.absorb_bytes(0x02, root0[:digest_bytes])
    for zi in z:
        tr.absorb_ext(0x03, zi)
    tr.absorb_ext(0x04, claimed_v)

    cur_vars = cfg["num_vars"]
    all_alphas: List[Tuple[int, ...]] = []
    constraints: List[Tuple[int, Tuple[int, ...], str, object]] = []
    extra_val_opt = extra_sparse[1] if extra_sparse is not None else (extra_fused[0] if extra_fused is not None else None)
    fused_u_basis: Optional[List[Tuple[int, ...]]] = None

    if g_ops.deg == p_ops.deg:
        constraints.append((0, p_ops.one, "FullPoint", list(z)))
        cur_sum = claimed_v
        if extra_val_opt is not None:
            tr.absorb_ext(0x06, extra_val_opt)
            if sks is not None:
                tr.sks_stretch(sks["sc2_gkr_t"], 1)
            gamma_extra = tr.challenge_ext(p_ops.deg)
            if extra_sparse is not None:
                constraints.append((0, gamma_extra, "SparseTerms", list(extra_sparse[0])))
            else:
                fused_u_basis = [
                    p_ops.mul(gamma_extra, tuple(1 if j == b else 0 for j in range(p_ops.deg)))
                    for b in range(g_ops.deg)
                ]
            cur_sum = p_ops.add(cur_sum, p_ops.mul(gamma_extra, extra_val_opt))
    else:
        if extra_val_opt is not None:
            tr.absorb_ext(0x06, extra_val_opt)
            if sks is not None:
                tr.sks_stretch(sks["sc2_gkr_t"], 1)
            gamma_extra = tr.challenge_ext(g_ops.deg)
            combined_g = g_ops.add(claimed_v, g_ops.mul(gamma_extra, extra_val_opt))
        else:
            gamma_extra = g_ops.zero
            combined_g = claimed_v
        if sks is not None:
            tr.sks_stretch(sks["batch_t"], 1)
        gamma_mix = tr.challenge_ext(p_ops.deg)
        gmix_pows = [p_ops.one]
        for _ in range(1, g_ops.deg):
            gmix_pows.append(p_ops.mul(gmix_pows[-1], gamma_mix))
        constraints.append((0, p_ops.one, "MixedFullPoint", (list(z), gmix_pows)))
        if extra_val_opt is not None:
            ub = [
                lift_and_mix(g_ops.mul(gamma_extra, tuple(1 if j == b else 0 for j in range(g_ops.deg))), gmix_pows, p_ops)
                for b in range(g_ops.deg)
            ]
            if extra_sparse is not None:
                terms_p = [(idx, apply_lift_basis(c, ub, p_ops)) for idx, c in extra_sparse[0]]
                constraints.append((0, p_ops.one, "SparseTerms", terms_p))
            else:
                fused_u_basis = ub
        cur_sum = lift_and_mix(combined_g, gmix_pows, p_ops)

    def verify_sc(k: int, fold_ts: Optional[Sequence[int]], sc2_min: int, kb: int) -> List[Tuple[int, ...]]:
        nonlocal cur_sum
        flat = read_ext_p(k * 2)
        alphas = []
        for step in range(k):
            g0, g2 = flat[2 * step], flat[2 * step + 1]
            g1 = p_ops.sub(cur_sum, g0)
            tr.absorb_ext(0x10, g0)
            tr.absorb_ext(0x11, g2)
            if fold_ts is not None:
                t_step = max(fold_ts[step], sc2_min)
                if t_step > 1:
                    tr.sks_stretch(t_step, kb)
            alpha = tr.challenge_ext(p_ops.deg)
            cur_sum = eval_deg2_012(g0, g1, g2, alpha, p_ops)
            alphas.append(alpha)
            all_alphas.append(alpha)
        return alphas

    # Round 0 sumcheck
    prev_dom_base, prev_cosets = round_domain(cfg, 0, cur_vars)
    prev_alphas = verify_sc(
        cfg["fold_ks"][0],
        sks["fold_ts"][0] if sks is not None else None,
        sks["sc2_pcs_t"] if sks is not None else 1,
        sks["k_branches"][0] if sks is not None else 1,
    )
    prev_root = root0
    prev_k = cfg["fold_ks"][0]
    prev_is_base = True
    cur_vars -= prev_k

    # Intermediate rounds
    for r in range(1, num_rounds):
        root_r = read_bytes(digest_bytes) + b"\x00" * (32 - digest_bytes)
        tr.absorb_bytes(0x20, root_r[:digest_bytes])
        ood_pts = [tr.challenge_ood_ext(p_ops.deg) for _ in range(cfg["ood_samples"])]
        ood_vals = read_ext_p(cfg["ood_samples"])
        for v in ood_vals:
            tr.absorb_ext(0x21, v)

        pow_nonce = read_u64()
        if sks is not None:
            tr.sks_verify_pow(pow_nonce, sks["query_t_effs"][r - 1], sks["k_branches"][r - 1], sks["query_p_pows"][r - 1])
        else:
            tr.verify_pow(pow_nonce, cfg["pow_bits"][r - 1])

        prev_num_leaves = prev_cosets << (prev_dom_base - prev_k)
        sorted_idx = sorted(set(tr.challenge_indices_mod(cfg["queries"][r - 1], prev_num_leaves)))
        n_uniq = len(sorted_idx)
        coset_sz = 1 << prev_k

        leaf_hashes = []
        shift_pts = []
        shift_vals = []
        if prev_is_base:
            flat_leaves = read_fp(n_uniq * coset_sz)
            for i, idx in enumerate(sorted_idx):
                sl = flat_leaves[i * coset_sz : (i + 1) * coset_sz]
                leaf_hashes.append(hash_leaf(0x01, pack_fp_slice(sl)))
                as_ext = [p_ops.from_fp(x) for x in sl]
                fval, ypt = fold_bitrev_coset_ext_multi(as_ext, idx, prev_dom_base, prev_cosets, prev_alphas, p_ops)
                shift_pts.append(p_ops.from_fp(ypt))
                shift_vals.append(fval)
        else:
            flat_leaves_e = read_ext_p(n_uniq * coset_sz)
            for i, idx in enumerate(sorted_idx):
                sl_e = flat_leaves_e[i * coset_sz : (i + 1) * coset_sz]
                leaf_hashes.append(hash_leaf(0x02, pack_ext_slice(sl_e)))
                fval, ypt = fold_bitrev_coset_ext_multi(sl_e, idx, prev_dom_base, prev_cosets, prev_alphas, p_ops)
                shift_pts.append(p_ops.from_fp(ypt))
                shift_vals.append(fval)

        sib_len = read_u32()
        sib_bytes = read_bytes(sib_len)
        verify_octopus_general(prev_root, prev_num_leaves, digest_bytes, sorted_idx, leaf_hashes, sib_bytes)

        for val in shift_vals:
            tr.absorb_ext(0x22, val)

        start_var = len(all_alphas)
        if sks is not None:
            if sks["shift_ts"][r] > 1:
                tr.sks_stretch(sks["shift_ts"][r], sks["k_branches"][r])
            for pt, val in zip(ood_pts, ood_vals):
                g_i = tr.challenge_ext(p_ops.deg)
                constraints.append((start_var, g_i, "UnivariatePow", pt))
                cur_sum = p_ops.add(cur_sum, p_ops.mul(g_i, val))
            for pt, val in zip(shift_pts, shift_vals):
                g_i = tr.challenge_ext(p_ops.deg)
                constraints.append((start_var, g_i, "UnivariatePow", pt))
                cur_sum = p_ops.add(cur_sum, p_ops.mul(g_i, val))
        else:
            gamma_r = tr.challenge_ext(p_ops.deg)
            g_pow = gamma_r
            for pt, val in zip(ood_pts, ood_vals):
                constraints.append((start_var, g_pow, "UnivariatePow", pt))
                cur_sum = p_ops.add(cur_sum, p_ops.mul(g_pow, val))
                g_pow = p_ops.mul(g_pow, gamma_r)
            for pt, val in zip(shift_pts, shift_vals):
                constraints.append((start_var, g_pow, "UnivariatePow", pt))
                cur_sum = p_ops.add(cur_sum, p_ops.mul(g_pow, val))
                g_pow = p_ops.mul(g_pow, gamma_r)

        dom_base_r, cosets_r = round_domain(cfg, r, cur_vars)
        prev_alphas = verify_sc(
            cfg["fold_ks"][r],
            sks["fold_ts"][r] if sks is not None else None,
            sks["sc2_pcs_t"] if sks is not None else 1,
            sks["k_branches"][r] if sks is not None else 1,
        )
        prev_root = root_r
        prev_dom_base, prev_cosets = dom_base_r, cosets_r
        prev_k = cfg["fold_ks"][r]
        prev_is_base = False
        cur_vars -= prev_k

    # Final polynomial in clear
    final_coeffs = read_ext_p(1 << cur_vars)
    for c in final_coeffs:
        tr.absorb_ext(0x30, c)

    # Final STIR PoW/SKS-FS & Merkle check
    final_pow_nonce = read_u64()
    if sks is not None:
        tr.sks_verify_pow(
            final_pow_nonce,
            sks["query_t_effs"][num_rounds - 1],
            sks["k_branches"][num_rounds - 1],
            sks["query_p_pows"][num_rounds - 1],
        )
    else:
        tr.verify_pow(final_pow_nonce, cfg["pow_bits"][num_rounds - 1])

    prev_num_leaves = prev_cosets << (prev_dom_base - prev_k)
    sorted_idx = sorted(set(tr.challenge_indices_mod(cfg["queries"][num_rounds - 1], prev_num_leaves)))
    n_uniq = len(sorted_idx)
    coset_sz = 1 << prev_k
    leaf_hashes = []
    if prev_is_base:
        flat_leaves = read_fp(n_uniq * coset_sz)
        for i, idx in enumerate(sorted_idx):
            sl = flat_leaves[i * coset_sz : (i + 1) * coset_sz]
            leaf_hashes.append(hash_leaf(0x01, pack_fp_slice(sl)))
            as_ext = [p_ops.from_fp(x) for x in sl]
            fval, ypt = fold_bitrev_coset_ext_multi(as_ext, idx, prev_dom_base, prev_cosets, prev_alphas, p_ops)
            if fval != eval_univariate_ext(final_coeffs, p_ops.from_fp(ypt), p_ops):
                raise ValueError("whir: final STIR evaluation mismatch")
    else:
        flat_leaves_e = read_ext_p(n_uniq * coset_sz)
        for i, idx in enumerate(sorted_idx):
            sl_e = flat_leaves_e[i * coset_sz : (i + 1) * coset_sz]
            leaf_hashes.append(hash_leaf(0x02, pack_ext_slice(sl_e)))
            fval, ypt = fold_bitrev_coset_ext_multi(sl_e, idx, prev_dom_base, prev_cosets, prev_alphas, p_ops)
            if fval != eval_univariate_ext(final_coeffs, p_ops.from_fp(ypt), p_ops):
                raise ValueError("whir: final STIR evaluation mismatch")

    sib_len = read_u32()
    sib_bytes = read_bytes(sib_len)
    verify_octopus_general(prev_root, prev_num_leaves, digest_bytes, sorted_idx, leaf_hashes, sib_bytes)
    if pos != len(proof_bytes):
        raise ValueError("whir: trailing bytes in WHIR proof")

    # Final Exact Sumcheck Consistency Check (incl. O(m) Mixed-Field Tensor-Algebra Evaluation!)
    folded_vars = len(all_alphas)
    assert folded_vars + cur_vars == cfg["num_vars"]
    expected_sum = p_ops.zero
    for start_var, coeff, kind, data in constraints:
        if kind == "FullPoint":
            pt = data  # type: ignore[assignment]
            prefix = coeff
            for i in range(start_var, folded_vars):
                a = all_alphas[i]
                prefix = p_ops.mul(prefix, p_ops.add(p_ops.sub(p_ops.one, a), p_ops.mul(a, pt[i])))
            tail_w = build_pow_eq_table(pt[folded_vars:], p_ops)
            tail_eval = p_ops.zero
            for fc, tw in zip(final_coeffs, tail_w):
                tail_eval = p_ops.add(tail_eval, p_ops.mul(fc, tw))
            expected_sum = p_ops.add(expected_sum, p_ops.mul(prefix, tail_eval))
        elif kind == "MixedFullPoint":
            pt_g, gmix_pows = data  # type: ignore[misc]
            deg = g_ops.deg
            prefix_a = [p_ops.zero] * deg
            prefix_a[0] = p_ops.one
            for i in range(start_var, folded_vars):
                a = all_alphas[i]
                oma = p_ops.sub(p_ops.one, a)
                c = pt_g[i]
                fac = [p_ops.add(oma, p_ops.scale_fp(a, c[0]))] + [
                    p_ops.scale_fp(a, c[d]) for d in range(1, deg)
                ]
                prefix_a = g_ops.mul_tensor_poly(prefix_a, fac, p_ops)
            tail_w_g = build_pow_eq_table(pt_g[folded_vars:], g_ops)
            tail_a = [p_ops.zero] * deg
            for fc, tg in zip(final_coeffs, tail_w_g):
                for d in range(deg):
                    tail_a[d] = p_ops.add(tail_a[d], p_ops.scale_fp(fc, tg[d]))
            prod_a = g_ops.mul_tensor_poly(prefix_a, tail_a, p_ops)
            contrib = p_ops.zero
            for d in range(deg):
                contrib = p_ops.add(contrib, p_ops.mul(gmix_pows[d], prod_a[d]))
            expected_sum = p_ops.add(expected_sum, p_ops.mul(coeff, contrib))
        elif kind == "UnivariatePow":
            y_pow = data  # type: ignore[assignment]
            prefix = coeff
            for i in range(start_var, folded_vars):
                a = all_alphas[i]
                prefix = p_ops.mul(prefix, p_ops.add(p_ops.sub(p_ops.one, a), p_ops.mul(a, y_pow)))
                y_pow = p_ops.sq(y_pow)
            tail_eval = eval_univariate_ext(final_coeffs, y_pow, p_ops)
            expected_sum = p_ops.add(expected_sum, p_ops.mul(prefix, tail_eval))
        elif kind == "SparseTerms":
            terms = data  # type: ignore[assignment]
            lo_mask = (1 << folded_vars) - 1
            acc = p_ops.zero
            for idx, c in terms:
                lo = idx & lo_mask
                hi = idx >> folded_vars
                eq_lo = p_ops.one
                for b in range(folded_vars):
                    a = all_alphas[b]
                    eq_lo = p_ops.mul(eq_lo, a if ((lo >> b) & 1) else p_ops.sub(p_ops.one, a))
                acc = p_ops.add(acc, p_ops.mul(p_ops.mul(c, eq_lo), final_coeffs[hi]))
            expected_sum = p_ops.add(expected_sum, p_ops.mul(coeff, acc))

    if extra_fused is not None and fused_u_basis is not None:
        expected_sum = p_ops.add(expected_sum, extra_fused[1](all_alphas, final_coeffs, fused_u_basis))

    if expected_sum != cur_sum:
        raise ValueError("whir: final sumcheck inner-product mismatch!")


def verify_artifact(
    proof_path: str,
    claim_path: str,
    vk_path: str,
    allow_post_ecc_reduced: bool = False,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    proof = Path(proof_path).read_bytes()
    claim = json.loads(Path(claim_path).read_text())
    vk = VerifierKey(vk_path)
    t_load = (time.perf_counter() - t0) * 1000.0

    # 1. Cross-check claim.json metadata, journal bytes, and vk_sha256 binding
    profile = claim["security_profile"]
    claim_version = int(claim["claim_version"])
    claim_flags = int(claim["claim_flags"])
    seed_len = int(claim["seed_len_bytes"])
    journal = bytes.fromhex(claim["journal_hex"])

    if claim_version in (1, 2):
        expected_flags = 1 if claim_version == 1 else 3
        if claim_flags != expected_flags:
            raise ValueError(f"Claim v{claim_version} flags {claim_flags} != expected {expected_flags}")
        if "require_bip86" in claim and claim["require_bip86"] is not True:
            raise ValueError("claim.json: require_bip86 must be true for Claim v1/v2")
        lane_id, purpose, batch_n, core_len = 0, 86, 1, 72
        expected_jlen = 72 if claim_version == 1 else 112
        if len(journal) != expected_jlen:
            raise ValueError(f"journal length {len(journal)} != expected {expected_jlen}")
        if struct.unpack_from("<II", journal, 0) != (claim_version, claim_flags):
            raise ValueError("journal version/flags mismatch")
        if journal[8:40].hex() != claim["taproot_output_key"].lower():
            raise ValueError("journal taproot_output_key mismatch")
        if journal[40:72].hex() != claim["path_commitment"].lower():
            raise ValueError("journal path_commitment mismatch")
        if claim_version == 2:
            if journal[72:104].hex() != claim["sighash_digest"].lower():
                raise ValueError("journal sighash_digest mismatch")
            if struct.unpack_from("<II", journal, 104) != (int(claim["sighash_type"]), int(claim["input_index"])):
                raise ValueError("journal sighash_type/input_index mismatch")
        lane_name = "bip86"
        summary_out = claim["taproot_output_key"]
    elif claim_version == 3:
        if (claim_flags & ~0x0F) != 0:
            raise ValueError(f"Claim v3 unknown flag bits in 0x{claim_flags:x}")
        lane_id = int(claim["lane_id"])
        if lane_id not in LANE_META or lane_id == 0:
            raise ValueError(f"unknown or invalid Claim v3 lane_id {lane_id}")
        lane_name, item_bytes, lane_is_reduced = LANE_META[lane_id]
        if "lane" in claim and claim["lane"] != lane_name:
            raise ValueError(f"Claim v3 lane '{claim['lane']}' != lane_id {lane_id} ('{lane_name}')")
        if "post_ecc_disabled_reduced" in claim and claim["post_ecc_disabled_reduced"] is not lane_is_reduced:
            raise ValueError("Claim v3 post_ecc_disabled_reduced mismatch")
        purpose = int(claim["purpose"])
        if purpose not in (44, 49, 84, 86):
            raise ValueError(f"Claim v3 invalid purpose {purpose}")
        fixed_purposes = {1: 44, 2: 49, 3: 84, 4: 86, 5: 44, 6: 49, 7: 84}
        if lane_id in fixed_purposes and purpose != fixed_purposes[lane_id]:
            raise ValueError(f"Claim v3 purpose {purpose} mismatches lane '{lane_name}'")
        batch_n = int(claim["batch_n"])
        if not (1 <= batch_n <= 256):
            raise ValueError(f"Claim v3 batch_n {batch_n} out of range 1..=256")
        if lane_id not in (4, 5, 6, 7) and batch_n != 1:
            raise ValueError(f"Claim v3 non-batch lane '{lane_name}' requires batch_n == 1")
        is_reduced_flag = (claim_flags & CLAIM_V3_FLAG_POST_ECC_REDUCED) != 0
        is_full_zk_flag = (claim_flags & CLAIM_V3_FLAG_FULL_ZK) != 0
        if is_reduced_flag != lane_is_reduced or is_reduced_flag == is_full_zk_flag:
            raise ValueError("Claim v3 flags inconsistent with lane reduced/full-ZK classification")
        if is_reduced_flag and not allow_post_ecc_reduced:
            raise ValueError(
                f"REFUSED: proof uses POST-ECC-DISABLED reduced lane '{lane_name}' (flag 0x08); "
                "pass --allow-post-ecc-reduced ONLY after ECC spending is disabled"
            )
        if ((claim_flags & CLAIM_V3_FLAG_BATCH) != 0) != (batch_n > 1):
            raise ValueError("Claim v3 batch flag mismatch")
        has_v2 = (claim_flags & CLAIM_V3_FLAG_SPEND_V2) != 0
        out_len = batch_n * item_bytes
        core_len = 52 + out_len
        expected_jlen = core_len + (40 if has_v2 else 0)
        if len(journal) != expected_jlen:
            raise ValueError(f"Claim v3 journal length {len(journal)} != expected {expected_jlen}")
        if struct.unpack_from("<5I", journal, 0) != (3, claim_flags, lane_id, purpose, batch_n):
            raise ValueError("Claim v3 journal header mismatch")
        if journal[20:52].hex() != claim["path_commitment"].lower():
            raise ValueError("Claim v3 path_commitment mismatch")
        payload = journal[52 : 52 + out_len]
        if "outputs_payload_hex" in claim and claim["outputs_payload_hex"].lower() != payload.hex():
            raise ValueError("Claim v3 outputs_payload_hex mismatch")
        outputs_list = [payload[i * item_bytes : (i + 1) * item_bytes] for i in range(batch_n)]
        out_root = compute_outputs_merkle_root(outputs_list).hex()
        if "outputs_merkle_root" in claim and claim["outputs_merkle_root"].lower() != out_root:
            raise ValueError("Claim v3 outputs_merkle_root mismatch")
        if has_v2:
            if journal[core_len : core_len + 32].hex() != claim["sighash_digest"].lower():
                raise ValueError("Claim v3 sighash_digest mismatch")
            if struct.unpack_from("<II", journal, core_len + 32) != (
                int(claim["sighash_type"]),
                int(claim["input_index"]),
            ):
                raise ValueError("Claim v3 sighash_type/input_index mismatch")
        if lane_id in (1, 2, 3):
            h160 = hash160_bytes(payload).hex()
            spk = legacy_script_pubkey(purpose, payload).hex()
            if "compressed_pubkey_hex" in claim and claim["compressed_pubkey_hex"].lower() != payload.hex():
                raise ValueError("Claim v3 legacy compressed_pubkey_hex mismatch")
            if "hash160_hex" in claim and claim["hash160_hex"].lower() != h160:
                raise ValueError("Claim v3 legacy hash160_hex mismatch")
            if "script_pubkey_hex" in claim and claim["script_pubkey_hex"].lower() != spk:
                raise ValueError("Claim v3 legacy script_pubkey_hex mismatch")
        elif lane_id == 16:
            if "leaf_scalar_hex" in claim and claim["leaf_scalar_hex"].lower() != payload.hex():
                raise ValueError("Claim v3 leaf_scalar_hex mismatch")
        elif lane_id == 17:
            if "account_xpriv_key_hex" in claim and claim["account_xpriv_key_hex"].lower() != payload[:32].hex():
                raise ValueError("Claim v3 account_xpriv_key_hex mismatch")
            if "account_chain_code_hex" in claim and claim["account_chain_code_hex"].lower() != payload[32:64].hex():
                raise ValueError("Claim v3 account_chain_code_hex mismatch")
        elif lane_id == 18:
            if "account_xpub_key_hex" in claim and claim["account_xpub_key_hex"].lower() != payload[:33].hex():
                raise ValueError("Claim v3 account_xpub_key_hex mismatch")
            if "account_chain_code_hex" in claim and claim["account_chain_code_hex"].lower() != payload[33:65].hex():
                raise ValueError("Claim v3 account_chain_code_hex mismatch")
        summary_out = out_root
    else:
        raise ValueError(f"unsupported claim_version {claim_version}")

    if (
        vk.seed_len != seed_len
        or vk.claim_version != claim_version
        or vk.lane_id != lane_id
        or vk.purpose != purpose
        or vk.batch_n != batch_n
    ):
        raise ValueError("vk.bin circuit (lane_id, purpose, batch_n, seed_len, claim_version) mismatch")
    if "vk_sha256" in claim and claim["vk_sha256"].lower() != vk.vk_hash.hex():
        raise ValueError("vk_sha256 mismatch between claim.json and vk.bin")

    # 2. Parse WHIR & optional SKS-FS schedule + enforce Lean 4 soundness!
    fold_ks = [int(x) for x in claim["whir_fold_ks"]]
    inv_rate_log2s = [int(x) for x in claim["whir_inv_rate_log2s"]]
    queries = [int(x) for x in claim["whir_queries"]]
    pow_bits = [int(x) for x in claim["whir_pow_bits"]]
    num_vars = int(claim["whir_num_vars"])
    digest_bytes = int(claim["whir_digest_bytes"])
    ood_samples = int(claim["whir_ood_samples"])
    logup_denom = int(claim["whir_sks_logup_denom"]) if "whir_sks_ext_gkr" in claim else int(claim.get("whir_sks_logup_denom", LOGUP_DENOM_BOUND))
    circuit_min_logup = vk.num_lookups + vk.total_table_rows

    sks = None
    if "whir_sks_ext_gkr" in claim:
        flat_fts = [int(x) for x in claim["whir_sks_fold_ts"]]
        if len(flat_fts) != sum(fold_ks):
            raise ValueError("claim.json: whir_sks_fold_ts length mismatch")
        fold_ts = []
        off = 0
        for k in fold_ks:
            fold_ts.append(flat_fts[off : off + k])
            off += k
        sks = {
            "ext_gkr_deg": int(claim["whir_sks_ext_gkr"]),
            "ext_pcs_deg": int(claim["whir_sks_ext_pcs"]),
            "sc9_t": int(claim["whir_sks_sc9_t"]),
            "sc5_t": int(claim["whir_sks_sc5_t"]),
            "sc3_t": int(claim["whir_sks_sc3_t"]),
            "sc2_gkr_t": int(claim["whir_sks_sc2_gkr_t"]),
            "sc2_pcs_t": int(claim["whir_sks_sc2_pcs_t"]),
            "logup_t": int(claim["whir_sks_logup_t"]),
            "batch_t": int(claim["whir_sks_batch_t"]),
            "dom_base_log2s": [int(x) for x in claim["whir_sks_dom_base_log2s"]],
            "coset_counts": [int(x) for x in claim["whir_sks_coset_counts"]],
            "bchks_ms": [int(x) for x in claim["whir_sks_bchks_ms"]],
            "fold_ts": fold_ts,
            "shift_ts": [int(x) for x in claim["whir_sks_shift_ts"]],
            "query_t_effs": [int(x) for x in claim["whir_sks_query_t_effs"]],
            "k_branches": [int(x) for x in claim["whir_sks_k_branches"]],
            "query_p_pows": [int(x) for x in claim["whir_sks_query_p_pows"]],
        }

    ext_gkr = sks["ext_gkr_deg"] if sks is not None else 5
    ext_pcs = sks["ext_pcs_deg"] if sks is not None else 5
    layout = ZkPolyLayout(vk, ext_gkr)
    if num_vars != layout.log_w:
        raise ValueError(f"whir_num_vars {num_vars} != layout.log_w {layout.log_w}")

    if profile == "pq100-strict":
        if sks is None or digest_bytes < 32:
            raise ValueError("pq100-strict requires StrictSksSchedule and 32B digest")
        validate_zero_gap_spec(profile, 100, 100, "memoryBounded56", 56, digest_bytes * 8, num_vars, logup_denom, circuit_min_logup, sks, fold_ks, inv_rate_log2s, queries, ood_samples)
    elif profile == "nist64":
        if sks is None or digest_bytes < 32:
            raise ValueError("nist64 requires StrictSksSchedule and 32B digest")
        validate_zero_gap_spec(profile, 100, 64, "nistMaxDepth64Qram", 88, digest_bytes * 8, num_vars, logup_denom, circuit_min_logup, sks, fold_ks, inv_rate_log2s, queries, ood_samples)
    elif profile == "nist64-224":
        if sks is None or digest_bytes < 28:
            raise ValueError("nist64-224 requires StrictSksSchedule and 28B digest")
        validate_zero_gap_spec(profile, 100, 64, "nistMaxDepth64Qram", 56, digest_bytes * 8, num_vars, logup_denom, circuit_min_logup, sks, fold_ks, inv_rate_log2s, queries, ood_samples)
    elif profile == "pq100":
        if sks is not None:
            raise ValueError("legacy pq100 must not carry SKS schedule")
        validate_legacy_soundness(profile, "johnson", "qrom", 100, 32, num_vars, digest_bytes, ood_samples, fold_ks, inv_rate_log2s, queries, pow_bits)
    elif profile == "cl128":
        if sks is not None:
            raise ValueError("legacy cl128 must not carry SKS schedule")
        validate_legacy_soundness(profile, "johnson", "classical", 128, 32, num_vars, digest_bytes, ood_samples, fold_ks, inv_rate_log2s, queries, pow_bits)
    elif profile == "cap128":
        if sks is not None:
            raise ValueError("legacy cap128 must not carry SKS schedule")
        validate_legacy_soundness(profile, "capacity", "classical", 128, 24, num_vars, digest_bytes, ood_samples, fold_ks, inv_rate_log2s, queries, pow_bits)
    else:
        raise ValueError(f"unknown security_profile '{profile}'")

    cfg = {
        "num_vars": num_vars,
        "digest_bytes": digest_bytes,
        "ood_samples": ood_samples,
        "fold_ks": fold_ks,
        "inv_rate_log2s": inv_rate_log2s,
        "queries": queries,
        "pow_bits": pow_bits,
        "sks": sks,
    }

    # 3. Cryptographic Spartan-WHIR + LogUp-GKR Verification!
    t_v0 = time.perf_counter()
    g_ops = EXT_OPS[ext_gkr]
    p_ops = EXT_OPS[ext_pcs]
    pub_inputs = list(journal[:core_len])
    if len(pub_inputs) != vk.num_pub:
        raise ValueError("wrong public input count")

    n_bot = logup_gkr_n_bot(vk.num_lookups, layout.t_len)
    m_bot = n_bot.bit_length() - 1
    m_top = logup_gkr_m_top(m_bot)
    n_top = 1 << m_top
    logup_t = sks["logup_t"] if sks is not None else 0
    sc9_t = sks["sc9_t"] if sks is not None else 0
    sc5_t = sks["sc5_t"] if sks is not None else 0
    sc3_t = sks["sc3_t"] if sks is not None else 0
    sc2_gkr_t = sks["sc2_gkr_t"] if sks is not None else 0

    pos = 0

    def take_bytes(n: int) -> bytes:
        nonlocal pos
        if pos + n > len(proof):
            raise ValueError("spartan: proof EOF")
        s = proof[pos : pos + n]
        pos += n
        return s

    def take_ext(cnt: int) -> List[Tuple[int, ...]]:
        nonlocal pos
        v, pos = unpack_ext_slice(proof, pos, cnt, ext_gkr)
        return v

    root_w = take_bytes(digest_bytes) + b"\x00" * (32 - digest_bytes)
    dom_sep = (
        b"bip32-pq-zkp:zk-spartan-whir-bitgkr-sks:v7"
        if sks is not None
        else b"bip32-pq-zkp:zk-spartan-whir-bitgkr:v7"
    )
    tr = Transcript(dom_sep)
    dims = struct.pack(
        "<6IB",
        vk.num_pub,
        layout.num_priv,
        vk.num_constraints,
        vk.num_lookups,
        layout.t_len,
        layout.log_w,
        1 if layout.has_bitgkr else 0,
    )
    if layout.has_bitgkr:
        dims += struct.pack("<BB", layout.bitgkr_log_r, layout.bitgkr_scb_vars)
    tr.absorb_bytes(0x00, dims)
    absorb_whir_config(tr, cfg)
    tr.absorb_bytes(0x01, journal)
    for p_v in pub_inputs:
        tr.absorb_bytes(0x02, struct.pack("<I", p_v))
    tr.absorb_bytes(0x03, root_w[:digest_bytes])

    if logup_t > 1:
        tr.sks_stretch(logup_t, 1)
    beta = tr.challenge_ext(ext_gkr)
    gamma = tr.challenge_ext(ext_gkr)

    # SC1: R1CS Zero-Check
    if sc2_gkr_t > 1:
        tr.sks_stretch(sc2_gkr_t, 1)
    tau_c = [tr.challenge_ext_nonzero(ext_gkr) for _ in range(layout.log_c)]
    s_r1 = take_ext(1)[0]
    tr.absorb_ext(0x48, s_r1)
    if sc2_gkr_t > 1:
        tr.sks_stretch(sc2_gkr_t, 1)
    rho_1 = tr.challenge_ext(ext_gkr)
    sc1 = take_ext(layout.log_c * SC1_DEG)
    r_c = []
    sum1 = g_ops.mul(rho_1, s_r1)
    for i, tk in enumerate(tau_c):
        h0, h2 = sc1[2 * i], sc1[2 * i + 1]
        h1 = g_ops.mul(g_ops.sub(sum1, g_ops.mul(g_ops.sub(g_ops.one, tk), h0)), g_ops.inv(tk))
        tr.absorb_ext(0x40, h0)
        tr.absorb_ext(0x41, h2)
        if sc3_t > 1:
            tr.sks_stretch(sc3_t, 1)
        r_v = tr.challenge_ext(ext_gkr)
        r_c.append(r_v)
        sum1 = eval_deg2_012(h0, h1, h2, r_v, g_ops)
    v_a, v_b, v_c, v_r1 = take_ext(4)
    if g_ops.add(g_ops.sub(g_ops.mul(v_a, v_b), v_c), g_ops.mul(rho_1, v_r1)) != sum1:
        raise ValueError("spartan: R1CS zero-check final evaluation failed")
    for tag, val in ((0x50, v_a), (0x51, v_b), (0x52, v_c), (0x53, v_r1)):
        tr.absorb_ext(tag, val)

    # LogUp-GKR Tree
    expected_gkr = 2 * n_top
    m_iter = m_top
    while m_iter < m_bot:
        expected_gkr += 1 + m_iter * LOGUP_UP_DEG + 2 * LOGUP_UP_K + 1
        m_iter += 2
    expected_gkr += 1 + m_bot * LOGUP_BOT_DEG + 2 * LOGUP_BOT_K + 1
    gkr_flat = take_ext(expected_gkr)
    gp = 0
    top_p = gkr_flat[gp : gp + n_top]
    gp += n_top
    top_q = gkr_flat[gp : gp + n_top]
    gp += n_top
    frac_sum = g_ops.zero
    for pi, qi in zip(top_p, top_q):
        if qi == g_ops.zero:
            raise ValueError("spartan: LogUp-GKR zero top denominator")
        frac_sum = g_ops.add(frac_sum, g_ops.mul(pi, g_ops.inv(qi)))
    if frac_sum != g_ops.zero:
        raise ValueError("spartan: LogUp-GKR top fractional sum != 0")
    for v in top_p:
        tr.absorb_ext(0x58, v)
    for v in top_q:
        tr.absorb_ext(0x59, v)

    if sc2_gkr_t > 1:
        tr.sks_stretch(sc2_gkr_t, 1)
    r_cur = [tr.challenge_ext_nonzero(ext_gkr) for _ in range(m_top)]
    eq_top = build_eq_table(r_cur, g_ops)
    claim_p = g_ops.zero
    claim_q = g_ops.zero
    for pi, qi, ei in zip(top_p, top_q, eq_top):
        claim_p = g_ops.add(claim_p, g_ops.mul(pi, ei))
        claim_q = g_ops.add(claim_q, g_ops.mul(qi, ei))

    gkr_mask_records = []
    m_cur = m_top
    while m_cur < m_bot:
        if sc2_gkr_t > 1:
            tr.sks_stretch(sc2_gkr_t, 1)
        lam = tr.challenge_ext(ext_gkr)
        s_mk = gkr_flat[gp]
        gp += 1
        tr.absorb_ext(0x5A, s_mk)
        if sc2_gkr_t > 1:
            tr.sks_stretch(sc2_gkr_t, 1)
        rho = tr.challenge_ext(ext_gkr)
        sc_len = m_cur * LOGUP_UP_DEG
        sc_layer = gkr_flat[gp : gp + sc_len]
        gp += sc_len
        running = g_ops.add(g_ops.add(claim_p, g_ops.mul(lam, claim_q)), g_ops.mul(rho, s_mk))
        r_hi = []
        for idx_k, tk in enumerate(r_cur):
            ch = sc_layer[idx_k * LOGUP_UP_DEG : (idx_k + 1) * LOGUP_UP_DEG]
            h0 = ch[0]
            h1 = g_ops.mul(g_ops.sub(running, g_ops.mul(g_ops.sub(g_ops.one, tk), h0)), g_ops.inv(tk))
            tr.absorb_ext(0x60, h0)
            h = [h0, h1] + list(ch[1:])
            for ht in h[2:]:
                tr.absorb_ext(0x61, ht)
            if sc5_t > 1:
                tr.sks_stretch(sc5_t, 1)
            r_v = tr.challenge_ext_nonzero(ext_gkr)
            r_hi.append(r_v)
            running = eval_deg_n(h, r_v, g_ops)
        vp = gkr_flat[gp : gp + LOGUP_UP_K]
        gp += LOGUP_UP_K
        vq = gkr_flat[gp : gp + LOGUP_UP_K]
        gp += LOGUP_UP_K
        v_mk = gkr_flat[gp]
        gp += 1
        gp_v, gq_v = eval_frac_gate(vp, vq, g_ops)
        if g_ops.add(g_ops.add(gp_v, g_ops.mul(lam, gq_v)), g_ops.mul(rho, v_mk)) != running:
            raise ValueError("spartan: LogUp-GKR 4-ary layer check failed")
        for k in range(LOGUP_UP_K):
            tr.absorb_ext(0x62, vp[k])
            tr.absorb_ext(0x63, vq[k])
        tr.absorb_ext(0x66, v_mk)
        gkr_mask_records.append((r_cur[:], r_hi[:], s_mk, v_mk))

        if sc2_gkr_t > 1:
            tr.sks_stretch(sc2_gkr_t, 1)
        r_lo0 = tr.challenge_ext_nonzero(ext_gkr)
        r_lo1 = tr.challenge_ext_nonzero(ext_gkr)
        eq_lo = build_eq_table([r_lo0, r_lo1], g_ops)
        claim_p = g_ops.zero
        claim_q = g_ops.zero
        for k in range(LOGUP_UP_K):
            claim_p = g_ops.add(claim_p, g_ops.mul(vp[k], eq_lo[k]))
            claim_q = g_ops.add(claim_q, g_ops.mul(vq[k], eq_lo[k]))
        r_cur = [r_lo0, r_lo1] + r_hi
        m_cur += 2

    # Bottom 5-ary GKR layer
    if sc2_gkr_t > 1:
        tr.sks_stretch(sc2_gkr_t, 1)
    lam_bot = tr.challenge_ext(ext_gkr)
    s_mk_bot = gkr_flat[gp]
    gp += 1
    tr.absorb_ext(0x5A, s_mk_bot)
    if sc2_gkr_t > 1:
        tr.sks_stretch(sc2_gkr_t, 1)
    rho_bot = tr.challenge_ext(ext_gkr)
    sc_bot = gkr_flat[gp : gp + m_bot * LOGUP_BOT_DEG]
    gp += m_bot * LOGUP_BOT_DEG
    run_bot = g_ops.add(g_ops.add(claim_p, g_ops.mul(lam_bot, claim_q)), g_ops.mul(rho_bot, s_mk_bot))
    r_bot = []
    for idx_k, tk in enumerate(r_cur):
        ch = sc_bot[idx_k * LOGUP_BOT_DEG : (idx_k + 1) * LOGUP_BOT_DEG]
        h0 = ch[0]
        h1 = g_ops.mul(g_ops.sub(run_bot, g_ops.mul(g_ops.sub(g_ops.one, tk), h0)), g_ops.inv(tk))
        tr.absorb_ext(0x60, h0)
        h = [h0, h1] + list(ch[1:])
        for ht in h[2:]:
            tr.absorb_ext(0x61, ht)
        if sc5_t > 1:
            tr.sks_stretch(sc5_t, 1)
        r_v = tr.challenge_ext_nonzero(ext_gkr)
        r_bot.append(r_v)
        run_bot = eval_deg_n(h, r_v, g_ops)
    vp_bot = gkr_flat[gp : gp + LOGUP_BOT_K]
    gp += LOGUP_BOT_K
    vq_bot = gkr_flat[gp : gp + LOGUP_BOT_K]
    gp += LOGUP_BOT_K
    v_mk_bot = gkr_flat[gp]
    gp += 1
    assert gp == len(gkr_flat)
    gp_bot, gq_bot = eval_frac_gate(vp_bot, vq_bot, g_ops)
    if g_ops.add(g_ops.add(gp_bot, g_ops.mul(lam_bot, gq_bot)), g_ops.mul(rho_bot, v_mk_bot)) != run_bot:
        raise ValueError("spartan: LogUp-GKR 5-ary bottom layer check failed")
    for k in range(LOGUP_BOT_K):
        tr.absorb_ext(0x64, vp_bot[k])
        tr.absorb_ext(0x65, vq_bot[k])
    tr.absorb_ext(0x66, v_mk_bot)
    gkr_mask_records.append((r_cur[:], r_bot[:], s_mk_bot, v_mk_bot))

    # 2b. Verify 3-Bit SHA Bit-GKR (Sumcheck A + Sumcheck B)!
    bitgkr_vout = None
    if layout.has_bitgkr:
        bg_wire = take_ext(vk.sha_bitgkr.wire_ext_len())
        bitgkr_vout = verify_sha_bitgkr(vk.sha_bitgkr, bg_wire, sc9_t, sc5_t, sc2_gkr_t, tr, g_ops)

    # 3. SC3-Fusion: Replay batching challenges + v_zk, compute pub_total, and verify ONE Fused WHIR Proof!
    if sc2_gkr_t > 1:
        tr.sks_stretch(sc2_gkr_t, 1)
    lam_abc = [tr.challenge_ext(ext_gkr) for _ in range(3)]
    lam_p = [tr.challenge_ext(ext_gkr) for _ in range(LOGUP_BOT_K)]
    lam_q = [tr.challenge_ext(ext_gkr) for _ in range(LOGUP_BOT_K)]
    lam_sc1_s = tr.challenge_ext(ext_gkr)
    lam_sc1_e = tr.challenge_ext(ext_gkr)
    gkr_lams = [(tr.challenge_ext(ext_gkr), tr.challenge_ext(ext_gkr)) for _ in gkr_mask_records]
    bg_lams = (
        tuple(tr.challenge_ext(ext_gkr) for _ in range(5))
        if layout.has_bitgkr
        else None
    )

    r_zk = [tr.challenge_ext_not_one(ext_gkr) for _ in range(layout.log_w)]
    v_zk = take_ext(1)[0]
    tr.absorb_ext(0x56, v_zk)

    len_w = struct.unpack("<I", take_bytes(4))[0]
    whir_bytes = take_bytes(len_w)
    if pos != len(proof):
        raise ValueError("spartan: trailing bytes in proof")

    t_pub0 = time.perf_counter()
    eq_c = build_eq_table(r_c, g_ops)
    eq_b = build_eq_table(r_bot, g_ops)
    pub_total = compute_batched_pub_total_vk(
        vk, layout, pub_inputs, eq_c, eq_b, beta, gamma, lam_abc, lam_p, lam_q, g_ops
    )
    t_pub_ms = (time.perf_counter() - t_pub0) * 1000.0
    t_fused_ms = 0.0

    target_lin = g_ops.sub(
        g_ops.add(g_ops.add(g_ops.mul(lam_abc[0], v_a), g_ops.mul(lam_abc[1], v_b)), g_ops.mul(lam_abc[2], v_c)),
        pub_total,
    )
    target_lin = g_ops.add(target_lin, g_ops.add(g_ops.mul(lam_sc1_s, s_r1), g_ops.mul(lam_sc1_e, v_r1)))
    for k in range(LOGUP_BOT_K):
        target_lin = g_ops.add(target_lin, g_ops.add(g_ops.mul(lam_p[k], vp_bot[k]), g_ops.mul(lam_q[k], vq_bot[k])))
    for idx_m, (_, _, s_mk, v_mk) in enumerate(gkr_mask_records):
        ls, le = gkr_lams[idx_m]
        target_lin = g_ops.add(target_lin, g_ops.add(g_ops.mul(ls, s_mk), g_ops.mul(le, v_mk)))
    if bitgkr_vout is not None and bg_lams is not None:
        lam_rhs, lam_stream, lam_d, lam_ma_eval, lam_mb_eval = bg_lams
        t_bg = g_ops.mul(lam_rhs, g_ops.sub(bitgkr_vout["s_masked_a"], bitgkr_vout["pub_rhs"]))  # type: ignore[arg-type]
        t_bg = g_ops.add(
            t_bg,
            g_ops.mul(
                lam_stream,
                g_ops.sub(
                    g_ops.sub(bitgkr_vout["sum_gamma_c"], bitgkr_vout["bsw"]["pub_const"]),  # type: ignore[index]
                    bitgkr_vout["s_masked_b"],  # type: ignore[arg-type]
                ),
            ),
        )
        t_bg = g_ops.add(t_bg, g_ops.mul(lam_d, bitgkr_vout["v_d"]))  # type: ignore[arg-type]
        t_bg = g_ops.add(t_bg, g_ops.mul(lam_ma_eval, bitgkr_vout["v_ma"]))  # type: ignore[arg-type]
        t_bg = g_ops.add(t_bg, g_ops.mul(lam_mb_eval, bitgkr_vout["v_mb"]))  # type: ignore[arg-type]
        target_lin = g_ops.add(target_lin, t_bg)

    mask_checks = [(layout.sc1_mask_start, layout.log_c, SC1_DEG, tau_c, r_c, lam_sc1_s, lam_sc1_e, True)]
    for idx_m, (start_slot, m_l, deg_l) in enumerate(layout.gkr_mask_starts):
        ls, le = gkr_lams[idx_m]
        mask_checks.append(
            (start_slot, m_l, deg_l, gkr_mask_records[idx_m][0], gkr_mask_records[idx_m][1], ls, le, False)
        )

    scale_zk = g_ops.one
    u_zk = []
    for ri in r_zk:
        if ri == g_ops.one:
            raise ValueError("spartan: r_zk coordinate == 1")
        omr = g_ops.sub(g_ops.one, ri)
        scale_zk = g_ops.mul(scale_zk, omr)
        u_zk.append(g_ops.mul(ri, g_ops.inv(omr)))

    def eval_fused_extra(
        all_alphas: Sequence[Tuple[int, ...]],
        final_coeffs: Sequence[Tuple[int, ...]],
        u_basis: Sequence[Tuple[int, ...]],
    ) -> Tuple[int, ...]:
        nonlocal t_fused_ms
        t_f0 = time.perf_counter()
        val = eval_batched_priv_and_bitgkr_at_folded_vk(
            vk,
            layout,
            eq_c,
            eq_b,
            gamma,
            lam_abc,
            lam_p,
            lam_q,
            mask_checks,
            bitgkr_vout,
            bg_lams,
            all_alphas,
            final_coeffs,
            u_basis,
            g_ops,
            p_ops,
        )
        t_fused_ms += (time.perf_counter() - t_f0) * 1000.0
        return val

    t_w0 = time.perf_counter()
    whir_verify_chained_mixed(
        cfg,
        tr,
        root_w,
        u_zk,
        g_ops.mul(v_zk, g_ops.inv(scale_zk)),
        None,
        whir_bytes,
        g_ops,
        p_ops,
        extra_fused=(target_lin, eval_fused_extra),
    )
    t_whir_ms = max(0.0, (time.perf_counter() - t_w0) * 1000.0 - t_fused_ms)
    t_lin_ms = t_pub_ms + t_fused_ms
    total_verify_ms = (time.perf_counter() - t_v0) * 1000.0

    return {
        "profile": profile,
        "lane": lane_name,
        "batch_n": batch_n,
        "claim_version": claim_version,
        "proof_bytes": len(proof),
        "vk_sha256": vk.vk_hash.hex(),
        "output_summary": summary_out,
        "vk_load_ms": round(t_load, 1),
        "lin_eval_ms": round(t_lin_ms, 1),
        "whir_ms": round(t_whir_ms, 1),
        "total_verify_ms": round(total_verify_ms, 1),
    }


def run_selftest(bin_path: str) -> None:
    print(f"=== Pure-Python Independent Wire Cross-Verifier Self-Test ({bin_path}) ===")
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)
        vk_s64_v2 = td / "vk_s64_v2.bin"
        vk_s16_v1 = td / "vk_s16_v1.bin"
        vk_bip84 = td / "vk_bip84_v3.bin"
        vk_batch4 = td / "vk_batch4_v3.bin"
        vk_xpriv = td / "vk_xpriv_v3.bin"
        subprocess.run([bin_path, "vk-export", "--seed-len", "64", "--claim-version", "2", "--out-vk", str(vk_s64_v2)], check=True, stdout=subprocess.DEVNULL)
        subprocess.run([bin_path, "vk-export", "--seed-len", "16", "--claim-version", "1", "--out-vk", str(vk_s16_v1)], check=True, stdout=subprocess.DEVNULL)
        subprocess.run([bin_path, "vk-export", "--lane", "bip84", "--seed-len", "16", "--out-vk", str(vk_bip84)], check=True, stdout=subprocess.DEVNULL)
        subprocess.run([bin_path, "vk-export", "--lane", "batch-bip86", "--batch-n", "4", "--seed-len", "16", "--out-vk", str(vk_batch4)], check=True, stdout=subprocess.DEVNULL)
        subprocess.run([bin_path, "vk-export", "--lane", "hardened-xpriv", "--seed-len", "16", "--out-vk", str(vk_xpriv)], check=True, stdout=subprocess.DEVNULL)

        seed64 = "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4"
        seed16 = "000102030405060708090a0b0c0d0e0f"
        sighash = "deadbeef00112233445566778899aabbccddeeff00112233445566778899aabb"

        cases = [
            ("cl128", "bip86", seed16, vk_s16_v1, ["--path", "m/86'/0'/0'/0/0"], False),
            ("nist64", "bip86", seed16, vk_s16_v1, ["--path", "m/86'/0'/0'/0/0"], False),
            ("pq100-strict", "bip86", seed64, vk_s64_v2, ["--path", "m/86'/0'/0'/0/0", "--sighash", sighash, "--sighash-type", "0", "--input-index", "0"], False),
            ("nist64", "bip84", seed16, vk_bip84, ["--lane", "bip84", "--path", "m/84'/0'/0'/0/0"], False),
            ("nist64", "batch-bip86", seed16, vk_batch4, ["--lane", "batch-bip86", "--prefix", "m/86'/0'/0'", "--batch-leaves", "0/0,1/0,0/5,1/12"], False),
            ("nist64", "hardened-xpriv", seed16, vk_xpriv, ["--lane", "hardened-xpriv", "--prefix", "m/86'/0'/0'", "--allow-post-ecc-reduced"], True),
        ]
        artifacts = {}
        for prof, lane_lbl, seed, vk_p, extra, allow_red in cases:
            tag = f"{prof}_{lane_lbl}"
            p_path = td / f"{tag}.bin"
            c_path = td / f"{tag}.json"
            subprocess.run(
                [bin_path, "prove", "--seed", seed, "--profile", prof, "--out-proof", str(p_path), "--out-claim", str(c_path)] + extra,
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            res = verify_artifact(str(p_path), str(c_path), str(vk_p), allow_post_ecc_reduced=allow_red)
            print(
                f"  [PASS] {res['lane']:<14} {res['profile']:<12} v{res['claim_version']} | {res['proof_bytes']:>6} B | "
                f"Python verify: {res['total_verify_ms']:.0f} ms (R1CS+LogUp={res['lin_eval_ms']:.0f}ms, WHIR+SKS={res['whir_ms']:.0f}ms)"
            )
            artifacts[tag] = (p_path, c_path, vk_p)

        # 6 Negative Tamper / Downgrade / Reduced-Lane-Gate Rejection Tests
        p_s, c_s, vk_s = artifacts["pq100-strict_bip86"]
        # (a) Bit-flip in proof.bin
        bad_p = td / "bad_proof.bin"
        raw_p = bytearray(p_s.read_bytes())
        raw_p[300] ^= 1
        bad_p.write_bytes(raw_p)
        try:
            verify_artifact(str(bad_p), str(c_s), str(vk_s))
            raise AssertionError("tampered proof.bin unexpectedly passed!")
        except ValueError:
            pass

        # (b) Tampered journal taproot key
        bad_c = td / "bad_claim.json"
        cd = json.loads(c_s.read_text())
        cd["taproot_output_key"] = "00" * 32
        bad_c.write_text(json.dumps(cd))
        try:
            verify_artifact(str(p_s), str(bad_c), str(vk_s))
            raise AssertionError("tampered claim journal unexpectedly passed!")
        except ValueError:
            pass

        # (c) Tampered vk_sha256
        bad_vkc = td / "bad_vk_claim.json"
        cd2 = json.loads(c_s.read_text())
        cd2["vk_sha256"] = "ff" * 32
        bad_vkc.write_text(json.dumps(cd2))
        try:
            verify_artifact(str(p_s), str(bad_vkc), str(vk_s))
            raise AssertionError("mismatched vk_sha256 unexpectedly passed!")
        except ValueError:
            pass

        # (d) Downgraded 10-part BCHKS25 SKS-FS chain length
        down_c = td / "down_claim.json"
        cd3 = json.loads(c_s.read_text())
        cd3["whir_sks_query_t_effs"] = [1, 1]
        down_c.write_text(json.dumps(cd3))
        try:
            verify_artifact(str(p_s), str(down_c), str(vk_s))
            raise AssertionError("downgraded SKS-FS t_eff unexpectedly passed!")
        except ValueError:
            pass

        # (e) Downgraded degree-9 Bit-GKR SKS-FS chain length
        down_sc9 = td / "down_sc9_claim.json"
        cd4 = json.loads(c_s.read_text())
        cd4["whir_sks_sc9_t"] = 1
        down_sc9.write_text(json.dumps(cd4))
        try:
            verify_artifact(str(p_s), str(down_sc9), str(vk_s))
            raise AssertionError("downgraded SKS-FS sc9_t unexpectedly passed!")
        except ValueError:
            pass

        # (f) Reduced post-ECC-disabled lane MUST be refused without --allow-post-ecc-reduced!
        p_red, c_red, vk_red = artifacts["nist64_hardened-xpriv"]
        try:
            verify_artifact(str(p_red), str(c_red), str(vk_red), allow_post_ecc_reduced=False)
            raise AssertionError("reduced proof unexpectedly passed without --allow-post-ecc-reduced!")
        except ValueError:
            pass

        # (g) SKS-FS u32 truncation attack (`t_eff = 2^32 + 1`) MUST be rejected!
        trunc_c = td / "trunc_teff_claim.json"
        cd5 = json.loads(c_s.read_text())
        cd5["whir_sks_query_t_effs"] = [(1 << 32) + 1, (1 << 32) + 1]
        trunc_c.write_text(json.dumps(cd5))
        try:
            verify_artifact(str(p_s), str(trunc_c), str(vk_s))
            raise AssertionError("SKS-FS u32-truncation t_eff unexpectedly passed!")
        except ValueError:
            pass

        # (h) BCHKS25 `bchks_m = 0x80000000` u32 wrap attack MUST be rejected!
        wrap_c = td / "wrap_m_claim.json"
        cd6 = json.loads(c_s.read_text())
        cd6["whir_sks_bchks_ms"] = [0x8000_0000, 0x8000_0000]
        wrap_c.write_text(json.dumps(cd6))
        try:
            verify_artifact(str(p_s), str(wrap_c), str(vk_s))
            raise AssertionError("wrapped bchks_m unexpectedly passed!")
        except ValueError:
            pass

        # (i) Tampered Claim v3 convenience field (`compressed_pubkey_hex`) MUST be rejected!
        p_b84, c_b84, vk_b84 = artifacts["nist64_bip84"]
        tamper_b84 = td / "tamper_b84_claim.json"
        cd7 = json.loads(c_b84.read_text())
        cd7["compressed_pubkey_hex"] = "02" + "11" * 32
        tamper_b84.write_text(json.dumps(cd7))
        try:
            verify_artifact(str(p_b84), str(tamper_b84), str(vk_b84))
            raise AssertionError("tampered Claim v3 compressed_pubkey_hex unexpectedly passed!")
        except ValueError:
            pass

        print(
            "  [PASS] Negative tests: 9/9 REJECTED "
            "(tampered proof, forged claim, bad vk_sha256, downgraded t_eff/sc9_t, reduced-lane gate, "
            "SKS u32-truncation, bchks_m overflow, tampered v3 field)"
        )
    if _SKS_POOL is not None:
        _SKS_POOL.shutdown(wait=False)


def main() -> None:
    ap = argparse.ArgumentParser(description="Independent pure-Python 3 cross-verifier for bip32-pq-opt")
    ap.add_argument("--proof", help="Path to proof.bin")
    ap.add_argument("--claim", help="Path to claim.json")
    ap.add_argument("--vk", help="Path to vk.bin (BPQVK004)")
    ap.add_argument("--allow-post-ecc-reduced", action="store_true", help="Explicitly allow POST-ECC-DISABLED reduced statements (flag 0x08)")
    ap.add_argument("--selftest", action="store_true", help="Run full positive + negative cross-verification suite")
    ap.add_argument("--bin", default="./rust/target/release/bip32-pq-opt", help="Path to bip32-pq-opt binary for --selftest")
    args = ap.parse_args()

    if args.selftest:
        run_selftest(args.bin)
        return
    if not (args.proof and args.claim and args.vk):
        ap.error("--proof, --claim, and --vk are required unless --selftest is specified")
    res = verify_artifact(args.proof, args.claim, args.vk, allow_post_ecc_reduced=args.allow_post_ecc_reduced)
    print(f"PYTHON CROSS-VERIFY PASS: {json.dumps(res)}")
    if _SKS_POOL is not None:
        _SKS_POOL.shutdown(wait=False)


if __name__ == "__main__":
    main()
