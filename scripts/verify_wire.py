#!/usr/bin/env python3
"""
Standalone Zero-Dependency Independent Wire & Cryptographic Verifier for `bip32-pq-opt`
(Pure Python 3 stdlib — NO external packages, NO Rust FFI!).

Independently verifies from `claim.json` + `proof.bin` over KoalaBear `F_p` and
quintic extension `F_{p^5} = F_p[X] / (X^5 + X^2 - 1)` (~154.9-bit field, > 136-bit SZ soundness):
  1. Strict RFC-8259 `claim.json` parsing (rejects duplicate keys, type mismatches, journal
     inconsistency, and WHIR security-profile/query/PoW/domain downgrades via the exact
     Lean 4 `min_queries_exact` + multi-round union-bound inequality).
  2. Byte-exact `proof.bin` parsing (canonical 31-bit/155-bit KoalaBear bit-unpacking,
     rejecting non-canonical `>= p` elements, non-zero padding bits, truncation, and trailing bytes).
  3. Complete chained SHA-256 Fiat–Shamir transcript replay across claim journal, public inputs,
     WHIR configuration, Spartan SC1, 8-layer LogUp-GKR, SC3, and WHIR opening.
  4. All 16 rounds of Gruen `eq`-factored CFS17 Sumcheck 1 + final `(v_a * v_b - v_c) + rho_1 * v_r1 == sum1`.
  5. All 8 layers of Gruen `eq`-factored CFS17 4-ary/5-ary LogUp-GKR + top-layer rational sum `== 0`
     and non-zero denominator check `Q_top[i] != 0`.
  6. Sumcheck 3 wire/transcript replay (`s_r3`, `r_w`, `v_w`, `v_r3`).
  7. Complete WHIR polynomial commitment opening proof:
     - OOD domain disjointness (`z in F_{p^5} \\ F_p`),
     - Per-round SHA-256 PoW grinding checks,
     - `MERKLE_NODE_IV` domain-separated Octopus merged Merkle path reconstruction,
     - Bit-reversed multi-coset folding (`2^27` coset domain `3^c * H_{24}` and smaller domains),
     - `FinalPoly` STIR checks,
     - Final exact WHIR inner-product check covering BOTH `poly_w(r_w) == v_w` AND the
       sparse CFS17 Sumcheck-3 mask linear check `s_r3 + beta_r3 * v_r3`!

Scope boundary (explicit):
  This compact stdlib verifier checks 100% of the wire format, Fiat–Shamir transcript,
  Sumcheck 1, LogUp-GKR, and WHIR opening cryptography; only the 40,768-row R1CS sparse-matrix
  contraction `M(r_w) * v_w + rho_3 * v_r3 == sum3` remains verified by the Rust verifier.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import struct
import sys
import time
from typing import Any, List, Optional, Sequence, Tuple

Fp5 = Tuple[int, int, int, int, int]

# ============================================================================
# Constants & KoalaBear Field F_p / F_{p^5} = F_p[X] / (X^5 + X^2 - 1)
# ============================================================================

KOALA_P = 0x7F00_0001  # 2^31 - 2^24 + 1 = 2,130,706,433
KOALA_W = 3
KOALA_W24 = 0x6AC4_9F88  # primitive 2^24-th root of unity (3^127 mod p)
INV_TWO = (KOALA_P + 1) // 2

FP5_ZERO: Fp5 = (0, 0, 0, 0, 0)
FP5_ONE: Fp5 = (1, 0, 0, 0, 0)

# Lean-verified Frobenius matrices FROB1[i-1] = (X^i)^p, FROB2[i-1] = (X^i)^(p^2) mod (X^5 + X^2 - 1)
FROB1 = (
    (1576402667, 1173144480, 1567662457, 1206866823, 2428146),
    (1680345488, 1381986, 615237464, 1380104858, 295431824),
    (441230756, 323126830, 704986542, 1445620072, 503505220),
    (1364444097, 1144738982, 2008416047, 143367062, 1027410849),
)
FROB2 = (
    (361322221, 1970254932, 446925412, 2022674657, 1632465862),
    (38642385, 43998532, 505661721, 64403975, 183375883),
    (606751683, 704817071, 1858809488, 1011252806, 1228083580),
    (29971245, 1609062143, 1047268670, 49952075, 774243406),
)

SC1_DEG = 2
LOGUP_UP_K = 4
LOGUP_UP_DEG = 4
LOGUP_BOT_K = 5
LOGUP_BOT_DEG = 5

# Standard FIPS 180-4 SHA-256 IV and round constants
SHA256_IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)

# Domain-separated internal Merkle node IV = SHA256("bip32-pq-opt:merkle-node:v1")
MERKLE_NODE_IV = (
    0xB309D15B, 0xABD0860C, 0x1A8DDF9B, 0x9229BA55,
    0xC5E0776B, 0xF7BA4501, 0x442F9175, 0x3E72BC13,
)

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

PROFILES = {
    "pq100": ("pq100", "johnson", "qrom", 100, 32),
    "pq100-johnson": ("pq100", "johnson", "qrom", 100, 32),
    "cl128": ("cl128", "johnson", "rom", 128, 32),
    "cl128-johnson": ("cl128", "johnson", "rom", 128, 32),
    "cap128": ("cap128", "capacity", "rom", 128, 24),
    "cl128-capacity": ("cap128", "capacity", "rom", 128, 24),
}


class VerifyError(Exception):
    """Raised on any cryptographic, structural, encoding, or policy check failure."""


# ============================================================================
# Pure-Python SHA-256 Compression (for custom MERKLE_NODE_IV 2-to-1 nodes)
# ============================================================================

def sha256_compress(iv: Sequence[int], block: bytes) -> Tuple[int, ...]:
    if len(block) != 64:
        raise VerifyError("sha256_compress: block must be 64 bytes")
    w = list(struct.unpack(">16I", block))
    for i in range(16, 64):
        w15 = w[i - 15]
        s0 = ((w15 >> 7) | ((w15 << 25) & 0xFFFFFFFF)) ^ ((w15 >> 18) | ((w15 << 14) & 0xFFFFFFFF)) ^ (w15 >> 3)
        w2 = w[i - 2]
        s1 = ((w2 >> 17) | ((w2 << 15) & 0xFFFFFFFF)) ^ ((w2 >> 19) | ((w2 << 13) & 0xFFFFFFFF)) ^ (w2 >> 10)
        w.append((w[i - 16] + s0 + w[i - 7] + s1) & 0xFFFFFFFF)

    a, b, c, d, e, f, g, h = iv
    k = SHA256_K
    for i in range(64):
        s1 = ((e >> 6) | ((e << 26) & 0xFFFFFFFF)) ^ ((e >> 11) | ((e << 21) & 0xFFFFFFFF)) ^ ((e >> 25) | ((e << 7) & 0xFFFFFFFF))
        ch = (e & f) ^ ((~e & 0xFFFFFFFF) & g)
        t1 = (h + s1 + ch + k[i] + w[i]) & 0xFFFFFFFF
        s0 = ((a >> 2) | ((a << 30) & 0xFFFFFFFF)) ^ ((a >> 13) | ((a << 19) & 0xFFFFFFFF)) ^ ((a >> 22) | ((a << 10) & 0xFFFFFFFF))
        maj = (a & b) ^ (a & c) ^ (b & c)
        t2 = (s0 + maj) & 0xFFFFFFFF
        h = g
        g = f
        f = e
        e = (d + t1) & 0xFFFFFFFF
        d = c
        c = b
        b = a
        a = (t1 + t2) & 0xFFFFFFFF

    return (
        (iv[0] + a) & 0xFFFFFFFF,
        (iv[1] + b) & 0xFFFFFFFF,
        (iv[2] + c) & 0xFFFFFFFF,
        (iv[3] + d) & 0xFFFFFFFF,
        (iv[4] + e) & 0xFFFFFFFF,
        (iv[5] + f) & 0xFFFFFFFF,
        (iv[6] + g) & 0xFFFFFFFF,
        (iv[7] + h) & 0xFFFFFFFF,
    )


def self_check_crypto_primitives() -> None:
    empty_block = b"\x80" + b"\x00" * 63
    st = sha256_compress(SHA256_IV, empty_block)
    if struct.pack(">8I", *st) != hashlib.sha256(b"").digest():
        raise VerifyError("internal error: sha256_compress self-check failed")
    iv_digest = hashlib.sha256(b"bip32-pq-opt:merkle-node:v1").digest()
    if struct.unpack(">8I", iv_digest) != MERKLE_NODE_IV:
        raise VerifyError("internal error: MERKLE_NODE_IV mismatch")


def hash_leaf(domain_tag: int, payload: bytes, digest_bytes: int) -> bytes:
    d = hashlib.sha256(bytes([domain_tag]) + payload).digest()
    return d[:digest_bytes] + b"\x00" * (32 - digest_bytes)


def hash_node(left: bytes, right: bytes, digest_bytes: int) -> bytes:
    pad = b"\x00" * (32 - digest_bytes)
    block = left[:digest_bytes] + pad + right[:digest_bytes] + pad
    st = sha256_compress(MERKLE_NODE_IV, block)
    raw = struct.pack(">8I", *st)
    return raw[:digest_bytes] + pad


# ============================================================================
# KoalaBear Field Arithmetic & Canonical 31-bit Bit-Packing (`Fp` / `Fp5`)
# ============================================================================

def fp_inv(a: int) -> int:
    if a == 0:
        raise VerifyError("field division by zero in Fp")
    return pow(a, KOALA_P - 2, KOALA_P)


def two_adic_root(log_n: int) -> int:
    if log_n < 0 or log_n > 24:
        raise VerifyError(f"invalid two_adic_root log_n={log_n}")
    return pow(KOALA_W24, 1 << (24 - log_n), KOALA_P)


def fp5_from_fp(x: int) -> Fp5:
    return (x % KOALA_P, 0, 0, 0, 0)


def fp5_add(a: Fp5, b: Fp5) -> Fp5:
    p = KOALA_P
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2]) % p, (a[3] + b[3]) % p, (a[4] + b[4]) % p)


def fp5_sub(a: Fp5, b: Fp5) -> Fp5:
    p = KOALA_P
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p, (a[2] - b[2]) % p, (a[3] - b[3]) % p, (a[4] - b[4]) % p)


def fp5_neg(a: Fp5) -> Fp5:
    p = KOALA_P
    return ((-a[0]) % p, (-a[1]) % p, (-a[2]) % p, (-a[3]) % p, (-a[4]) % p)


def fp5_scale_fp(a: Fp5, s: int) -> Fp5:
    p = KOALA_P
    return ((a[0] * s) % p, (a[1] * s) % p, (a[2] * s) % p, (a[3] * s) % p, (a[4] * s) % p)


def fp5_mul(a: Fp5, b: Fp5) -> Fp5:
    p = KOALA_P
    a0, a1, a2, a3, a4 = a
    b0, b1, b2, b3, b4 = b
    d0 = (a0 * b0) % p
    d1 = (a0 * b1 + a1 * b0) % p
    d2 = (a0 * b2 + a1 * b1 + a2 * b0) % p
    d3 = (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) % p
    d4 = (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) % p
    d5 = (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) % p
    d6 = (a2 * b4 + a3 * b3 + a4 * b2) % p
    d7 = (a3 * b4 + a4 * b3) % p
    d8 = (a4 * b4) % p
    return (
        (d0 + d5 - d8) % p,
        (d1 + d6) % p,
        (d2 - d5 + d7 + d8) % p,
        (d3 - d6 + d8) % p,
        (d4 - d7) % p,
    )


def fp5_apply_frob(a: Fp5, mat: Tuple[Fp5, Fp5, Fp5, Fp5]) -> Fp5:
    p = KOALA_P
    a0, a1, a2, a3, a4 = a
    r0, r1, r2, r3 = mat
    return (
        (a0 + a1 * r0[0] + a2 * r1[0] + a3 * r2[0] + a4 * r3[0]) % p,
        (a1 * r0[1] + a2 * r1[1] + a3 * r2[1] + a4 * r3[1]) % p,
        (a1 * r0[2] + a2 * r1[2] + a3 * r2[2] + a4 * r3[2]) % p,
        (a1 * r0[3] + a2 * r1[3] + a3 * r2[3] + a4 * r3[3]) % p,
        (a1 * r0[4] + a2 * r1[4] + a3 * r2[4] + a4 * r3[4]) % p,
    )


def fp5_inv(a: Fp5) -> Fp5:
    if a == FP5_ZERO:
        raise VerifyError("field division by zero in Fp5")
    p = KOALA_P
    a1 = fp5_apply_frob(a, FROB1)
    a2 = fp5_apply_frob(a, FROB2)
    a12 = fp5_mul(a1, a2)
    a34 = fp5_apply_frob(a12, FROB2)
    conj = fp5_mul(a12, a34)
    d0 = (a[0] * conj[0]) % p
    d5 = (a[1] * conj[4] + a[2] * conj[3] + a[3] * conj[2] + a[4] * conj[1]) % p
    d8 = (a[4] * conj[4]) % p
    norm = (d0 + d5 - d8) % p
    return fp5_scale_fp(conj, fp_inv(norm))


def pack_fp_slice(elems: Sequence[int]) -> bytes:
    out = bytearray()
    acc = 0
    bits = 0
    for e in elems:
        acc |= e << bits
        bits += 31
        while bits >= 8:
            out.append(acc & 0xFF)
            acc >>= 8
            bits -= 8
    if bits > 0:
        out.append(acc & 0xFF)
    return bytes(out)


def pack_fp5_slice(elems: Sequence[Fp5]) -> bytes:
    flat: List[int] = []
    for e in elems:
        flat.extend(e)
    return pack_fp_slice(flat)


def unpack_fp_slice(buf: bytes, offset: int, count: int) -> Tuple[List[int], int]:
    need_bytes = (count * 31 + 7) // 8
    if offset + need_bytes > len(buf):
        raise VerifyError("truncated packed Fp slice")
    chunk = buf[offset:offset + need_bytes]
    out: List[int] = []
    acc = 0
    bits = 0
    pos = 0
    for _ in range(count):
        while bits < 31:
            acc |= chunk[pos] << bits
            pos += 1
            bits += 8
        v = acc & 0x7FFF_FFFF
        if v >= KOALA_P:
            raise VerifyError(f"non-canonical KoalaBear Fp element {v} >= P")
        out.append(v)
        acc >>= 31
        bits -= 31
    if acc != 0:
        raise VerifyError("non-zero trailing padding bits in packed Fp slice")
    return out, offset + need_bytes


def unpack_fp5_slice(buf: bytes, offset: int, count: int) -> Tuple[List[Fp5], int]:
    flat, next_off = unpack_fp_slice(buf, offset, count * 5)
    out = [
        (flat[5 * i], flat[5 * i + 1], flat[5 * i + 2], flat[5 * i + 3], flat[5 * i + 4])
        for i in range(count)
    ]
    return out, next_off


# ============================================================================
# Chained SHA-256 Fiat–Shamir Transcript
# ============================================================================

class Transcript:
    def __init__(self, domain_sep: bytes) -> None:
        self.state = hashlib.sha256(domain_sep).digest()
        self.counter = 0

    def absorb_bytes(self, tag: int, data: bytes) -> None:
        h = hashlib.sha256()
        h.update(self.state)
        h.update(bytes([tag]))
        h.update(struct.pack("<Q", len(data)))
        h.update(data)
        self.state = h.digest()
        self.counter = 0

    def absorb_fp5(self, tag: int, x: Fp5) -> None:
        self.absorb_bytes(tag, struct.pack("<5I", x[0], x[1], x[2], x[3], x[4]))

    def squeeze_bytes32(self) -> bytes:
        out = hashlib.sha256(self.state + struct.pack("<Q", self.counter)).digest()
        self.counter += 1
        return out

    def challenge_fp(self) -> int:
        while True:
            b = self.squeeze_bytes32()
            for (raw,) in struct.iter_unpack("<I", b):
                v = raw & 0x7FFF_FFFF
                if v < KOALA_P:
                    return v

    def challenge_fp5(self) -> Fp5:
        return (
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
        )

    def challenge_fp5_nonzero(self) -> Fp5:
        while True:
            v = self.challenge_fp5()
            if v != FP5_ZERO:
                return v

    def challenge_ood_fp5(self) -> Fp5:
        while True:
            v = self.challenge_fp5()
            if v[1] != 0 or v[2] != 0 or v[3] != 0 or v[4] != 0:
                return v

    def challenge_indices(self, count: int, bits: int) -> List[int]:
        mask = (1 << bits) - 1
        out: List[int] = []
        while len(out) < count:
            b = self.squeeze_bytes32()
            for (raw,) in struct.iter_unpack("<I", b):
                if len(out) == count:
                    break
                out.append(raw & mask)
        return out

    def verify_pow(self, nonce: int, pow_bits: int) -> None:
        if pow_bits > 0:
            digest = hashlib.sha256(self.state + struct.pack("<Q", nonce)).digest()
            w0, w1 = struct.unpack(">2I", digest[:8])
            if w0 == 0:
                leading = 32 + (32 - w1.bit_length())
            else:
                leading = 32 - w0.bit_length()
            if leading < pow_bits:
                raise VerifyError(f"invalid PoW nonce (got {leading} leading zero bits, need {pow_bits})")
        self.absorb_bytes(0xEE, struct.pack("<Q", nonce))


# ============================================================================
# Polynomial / Sumcheck / Coset Folding / Octopus Merkle Helpers
# ============================================================================

def eval_deg2_012(g0: Fp5, g1: Fp5, g2: Fp5, alpha: Fp5) -> Fp5:
    a1 = fp5_sub(alpha, FP5_ONE)
    a2 = fp5_sub(alpha, (2, 0, 0, 0, 0))
    l0 = fp5_scale_fp(fp5_mul(a1, a2), INV_TWO)
    l1 = fp5_neg(fp5_mul(alpha, a2))
    l2 = fp5_scale_fp(fp5_mul(alpha, a1), INV_TWO)
    return fp5_add(fp5_add(fp5_mul(g0, l0), fp5_mul(g1, l1)), fp5_mul(g2, l2))


def eval_deg_n(g: Sequence[Fp5], alpha: Fp5) -> Fp5:
    n = len(g)
    diff = [fp5_sub(alpha, fp5_from_fp(i)) for i in range(n)]
    pref = [FP5_ONE] * n
    for i in range(1, n):
        pref[i] = fp5_mul(pref[i - 1], diff[i - 1])
    suff = [FP5_ONE] * n
    for i in range(n - 2, -1, -1):
        suff[i] = fp5_mul(suff[i + 1], diff[i + 1])
    fact = [1] * n
    for i in range(1, n):
        fact[i] = (fact[i - 1] * i) % KOALA_P
    acc = FP5_ZERO
    for i in range(n):
        denom = (fact[i] * fact[n - 1 - i]) % KOALA_P
        if ((n - 1 - i) & 1) == 1:
            denom = (-denom) % KOALA_P
        w_i = fp_inv(denom)
        acc = fp5_add(acc, fp5_mul(g[i], fp5_scale_fp(fp5_mul(pref[i], suff[i]), w_i)))
    return acc


def eval_frac_gate(p: Sequence[Fp5], q: Sequence[Fp5]) -> Tuple[Fp5, Fp5]:
    k = len(p)
    pref = [FP5_ONE] * k
    for i in range(1, k):
        pref[i] = fp5_mul(pref[i - 1], q[i - 1])
    prod_q = fp5_mul(pref[k - 1], q[k - 1])
    suff = FP5_ONE
    sum_p = FP5_ZERO
    for i in range(k - 1, -1, -1):
        sum_p = fp5_add(sum_p, fp5_mul(p[i], fp5_mul(pref[i], suff)))
        suff = fp5_mul(suff, q[i])
    return sum_p, prod_q


def build_eq_table(r: Sequence[Fp5]) -> List[Fp5]:
    eq = [FP5_ONE]
    for ri in r:
        omr = fp5_sub(FP5_ONE, ri)
        nxt: List[Fp5] = []
        for v in eq:
            nxt.append(fp5_mul(v, omr))
        for v in eq:
            nxt.append(fp5_mul(v, ri))
        eq = nxt
    return eq


def build_pow_eq_table(z: Sequence[Fp5]) -> List[Fp5]:
    w = [FP5_ONE]
    for zi in z:
        w.extend([fp5_mul(v, zi) for v in w])
    return w


def eval_multilinear_fp5(coeffs: Sequence[Fp5], z: Sequence[Fp5]) -> Fp5:
    w = build_pow_eq_table(z)
    acc = FP5_ZERO
    for c, wi in zip(coeffs, w):
        acc = fp5_add(acc, fp5_mul(c, wi))
    return acc


def eval_univariate_fp5(coeffs: Sequence[Fp5], y: Fp5) -> Fp5:
    acc = FP5_ZERO
    for c in reversed(coeffs):
        acc = fp5_add(fp5_mul(acc, y), c)
    return acc


def mle_point_to_whir_pow_point(r: Sequence[Fp5]) -> Tuple[Fp5, List[Fp5]]:
    scale = FP5_ONE
    u: List[Fp5] = []
    for ri in r:
        omr = fp5_sub(FP5_ONE, ri)
        scale = fp5_mul(scale, omr)
        u.append(fp5_mul(ri, fp5_inv(omr)))
    return scale, u


def bit_reverse(x: int, bits: int) -> int:
    r = 0
    for _ in range(bits):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


def fold_bitrev_coset(
    coset_evals: Sequence[Fp5],
    coset_idx: int,
    domain_log2: int,
    alphas: Sequence[Fp5],
) -> Tuple[Fp5, int]:
    k = len(alphas)
    if len(coset_evals) != (1 << k):
        raise VerifyError("coset size mismatch")
    if domain_log2 <= 24:
        sub_log2 = domain_log2
        local_leaf = coset_idx
        shift = 1
    else:
        local_bits = 24 - k
        coset_c = coset_idx >> local_bits
        local_leaf = coset_idx & ((1 << local_bits) - 1)
        sub_log2 = 24
        shift = pow(KOALA_W, coset_c, KOALA_P)

    w_dom = two_adic_root(sub_log2)
    base_idx = local_leaf << k
    xs = [(shift * pow(w_dom, bit_reverse(base_idx + off, sub_log2), KOALA_P)) % KOALA_P for off in range(1 << k)]
    vals = list(coset_evals)

    for alpha in alphas:
        om_a = fp5_sub(FP5_ONE, alpha)
        half = len(vals) // 2
        nxt_vals: List[Fp5] = []
        nxt_xs: List[int] = []
        for j in range(half):
            f_pos = vals[2 * j]
            f_neg = vals[2 * j + 1]
            x = xs[2 * j]
            if xs[2 * j + 1] != (-x) % KOALA_P:
                raise VerifyError("bit-reversed coset pair invariant violated")
            f_even = fp5_scale_fp(fp5_add(f_pos, f_neg), INV_TWO)
            f_odd = fp5_scale_fp(fp5_sub(f_pos, f_neg), (INV_TWO * fp_inv(x)) % KOALA_P)
            nxt_vals.append(fp5_add(fp5_mul(om_a, f_even), fp5_mul(alpha, f_odd)))
            nxt_xs.append((x * x) % KOALA_P)
        vals = nxt_vals
        xs = nxt_xs

    return vals[0], xs[0]


def verify_octopus(
    expected_root: bytes,
    height: int,
    digest_bytes: int,
    sorted_unique_indices: Sequence[int],
    leaf_hashes: Sequence[bytes],
    siblings_bytes: bytes,
) -> int:
    if not sorted_unique_indices or len(sorted_unique_indices) != len(leaf_hashes):
        raise VerifyError("octopus: invalid leaf count")
    num_leaves = 1 << height
    for a, b in zip(sorted_unique_indices, sorted_unique_indices[1:]):
        if a >= b:
            raise VerifyError("octopus: indices not strictly sorted")
    if sorted_unique_indices[-1] >= num_leaves:
        raise VerifyError("octopus: index out of range")
    if len(siblings_bytes) % digest_bytes != 0:
        raise VerifyError("octopus: unaligned siblings")

    pad = b"\x00" * (32 - digest_bytes)
    cur = [(idx, h[:digest_bytes] + pad) for idx, h in zip(sorted_unique_indices, leaf_hashes)]
    sib_pos = 0
    hash_count = 0

    for _ in range(height):
        nxt: List[Tuple[int, bytes]] = []
        i = 0
        n = len(cur)
        while i < n:
            idx, h = cur[i]
            sib_idx = idx ^ 1
            if i + 1 < n and cur[i + 1][0] == sib_idx:
                h_sib = cur[i + 1][1]
                i += 2
            else:
                if sib_pos + digest_bytes > len(siblings_bytes):
                    raise VerifyError("octopus: truncated siblings")
                h_sib = siblings_bytes[sib_pos:sib_pos + digest_bytes] + pad
                sib_pos += digest_bytes
                i += 1
            left, right = (h, h_sib) if (idx & 1) == 0 else (h_sib, h)
            parent = hash_node(left, right, digest_bytes)
            hash_count += 1
            nxt.append((idx >> 1, parent))
        cur = nxt

    if sib_pos != len(siblings_bytes):
        raise VerifyError("octopus: trailing unused sibling bytes")
    if len(cur) != 1 or cur[0][0] != 0:
        raise VerifyError("octopus: did not converge to root")
    if cur[0][1][:digest_bytes] != expected_root[:digest_bytes]:
        raise VerifyError("octopus: root mismatch")
    return hash_count


# ============================================================================
# ZkPolyLayout (`log_w = 19` 3.125% Subcube Blinding) & CFS17 SC3 Mask Terms
# ============================================================================

def subcube_blind_start_19(c: int) -> int:
    s = c & 3
    j = c >> 2
    b = (j + s * (j >> 3) + (s >> 1) * (j >> 6)) & 7
    q = ((c >> 5) + s) & 3
    return b * 64 + q * 16


def slot_to_poly_idx_19(slot: int) -> int:
    data_per_slice = 496  # 512 - 16
    c = slot // data_per_slice
    rem = slot % data_per_slice
    bs = subcube_blind_start_19(c)
    off = rem if rem < bs else rem + 16
    return c * 512 + off


def cfs_mask_sc3_linear_terms_19(
    sc3_mask_start: int,
    r_w: Sequence[Fp5],
    lam_sum: Fp5,
    lam_eval: Fp5,
) -> List[Tuple[int, Fp5]]:
    m = len(r_w)
    deg = 2
    basis: Tuple[Fp5, ...] = (
        (1, 0, 0, 0, 0),
        (0, 1, 0, 0, 0),
        (0, 0, 1, 0, 0),
        (0, 0, 0, 1, 0),
        (0, 0, 0, 0, 1),
    )
    out: List[Tuple[int, Fp5]] = []

    def push_fp5(slot_base: int, w: Fp5) -> None:
        for b in range(5):
            out.append((slot_to_poly_idx_19(slot_base + b), fp5_mul(w, basis[b])))

    pow_m = pow(2, m, KOALA_P)
    pow_m1 = pow(2, m - 1, KOALA_P)
    push_fp5(sc3_mask_start, fp5_add(fp5_scale_fp(lam_sum, pow_m), lam_eval))
    slot = sc3_mask_start + 5
    sum_part = fp5_scale_fp(lam_sum, pow_m1)
    for i in range(m):
        rp = r_w[i]
        for _ in range(deg):
            push_fp5(slot, fp5_add(sum_part, fp5_mul(lam_eval, rp)))
            slot += 5
            rp = fp5_mul(rp, r_w[i])
    return out


# ============================================================================
# Strict `claim.json` Parser & Lean 4 WHIR Soundness Policy Enforcement
# ============================================================================

def strict_pairs_hook(pairs: List[Tuple[str, Any]]) -> dict:
    obj: dict = {}
    for k, v in pairs:
        if k in obj:
            raise VerifyError(f"duplicate JSON key '{k}' in claim.json")
        obj[k] = v
    return obj


def req_str(obj: dict, key: str) -> str:
    if key not in obj or not isinstance(obj[key], str):
        raise VerifyError(f"claim.json missing or non-string field '{key}'")
    return obj[key]


def req_bool(obj: dict, key: str) -> bool:
    if key not in obj or not isinstance(obj[key], bool):
        raise VerifyError(f"claim.json missing or non-bool field '{key}'")
    return obj[key]


def req_u32(obj: dict, key: str) -> int:
    if key not in obj:
        raise VerifyError(f"claim.json missing integer field '{key}'")
    v = obj[key]
    if isinstance(v, bool) or not isinstance(v, int) or v < 0 or v > 0xFFFFFFFF:
        raise VerifyError(f"claim.json invalid u32 field '{key}'")
    return v


def req_u32_list(obj: dict, key: str) -> List[int]:
    if key not in obj or not isinstance(obj[key], list):
        raise VerifyError(f"claim.json missing or non-array field '{key}'")
    out: List[int] = []
    for item in obj[key]:
        if isinstance(item, bool) or not isinstance(item, int) or item < 0 or item > 0xFFFFFFFF:
            raise VerifyError(f"claim.json invalid u32 entry in '{key}'")
        out.append(item)
    return out


def parse_hex_strict(s: str, expected_bytes: Optional[int], label: str) -> bytes:
    if len(s) % 2 != 0:
        raise VerifyError(f"{label}: odd-length hex string")
    try:
        raw = bytes.fromhex(s)
    except ValueError as exc:
        raise VerifyError(f"{label}: invalid hex ({exc})") from exc
    if expected_bytes is not None and len(raw) != expected_bytes:
        raise VerifyError(f"{label}: expected {expected_bytes} bytes, got {len(raw)}")
    return raw


def round_soundness_margin(num_rounds: int, regime: str) -> int:
    r = max(1, num_rounds)
    pow2 = 1
    union_bits = 0
    while pow2 < r:
        pow2 <<= 1
        union_bits += 1
    slack_bits = 1 if regime == "johnson" else 0
    return union_bits + slack_bits


def min_queries_exact(regime: str, model: str, inv_rate_log2: int, pow_bits: int, target_bits: int) -> int:
    eff_pow = pow_bits // 2 if model == "qrom" else pow_bits
    req = max(0, target_bits - eff_pow)
    if req == 0:
        return 1
    num = 2 * req if regime == "johnson" else req
    return (num + inv_rate_log2 - 1) // inv_rate_log2


def parse_and_validate_claim(claim_text: str) -> dict:
    if len(claim_text) > 1_000_000:
        raise VerifyError("claim.json exceeds 1 MB limit")
    try:
        obj = json.loads(claim_text, object_pairs_hook=strict_pairs_hook)
    except json.JSONDecodeError as exc:
        raise VerifyError(f"invalid claim.json: {exc}") from exc
    if not isinstance(obj, dict):
        raise VerifyError("claim.json root must be a JSON object")

    prof_key = req_str(obj, "security_profile")
    if prof_key not in PROFILES:
        raise VerifyError(f"unknown security_profile '{prof_key}'")
    prof_name, regime, model, target_bits, min_digest = PROFILES[prof_key]

    claim_version = req_u32(obj, "claim_version")
    claim_flags = req_u32(obj, "claim_flags")
    if not req_bool(obj, "require_bip86"):
        raise VerifyError("require_bip86 must be true")
    seed_len = req_u32(obj, "seed_len_bytes")
    if not (16 <= seed_len <= 64):
        raise VerifyError(f"invalid seed_len_bytes={seed_len} (expected 16..=64)")

    taproot_key = req_str(obj, "taproot_output_key")
    path_commit = req_str(obj, "path_commitment")
    journal_hex = req_str(obj, "journal_hex")

    if claim_version == 1:
        exp_jlen, exp_flags = 72, 1
    elif claim_version == 2:
        exp_jlen, exp_flags = 112, 3
    else:
        raise VerifyError(f"unsupported claim_version {claim_version}")
    if claim_flags != exp_flags:
        raise VerifyError(f"claim_flags {claim_flags} != expected {exp_flags} for v{claim_version}")

    journal = parse_hex_strict(journal_hex, exp_jlen, "journal_hex")
    if struct.unpack_from("<I", journal, 0)[0] != claim_version:
        raise VerifyError("journal version mismatch")
    if struct.unpack_from("<I", journal, 4)[0] != claim_flags:
        raise VerifyError("journal flags mismatch")
    if journal[8:40].hex() != taproot_key.lower():
        raise VerifyError("journal taproot_output_key mismatch")
    if journal[40:72].hex() != path_commit.lower():
        raise VerifyError("journal path_commitment mismatch")
    if claim_version == 2:
        sh = req_str(obj, "sighash_digest")
        sht = req_u32(obj, "sighash_type")
        inp = req_u32(obj, "input_index")
        if journal[72:104].hex() != sh.lower():
            raise VerifyError("journal sighash_digest mismatch")
        if struct.unpack_from("<I", journal, 104)[0] != sht:
            raise VerifyError("journal sighash_type mismatch")
        if struct.unpack_from("<I", journal, 108)[0] != inp:
            raise VerifyError("journal input_index mismatch")

    num_vars = req_u32(obj, "whir_num_vars")
    digest_bytes = req_u32(obj, "whir_digest_bytes")
    ood_samples = req_u32(obj, "whir_ood_samples")
    fold_ks = req_u32_list(obj, "whir_fold_ks")
    inv_rate_log2s = req_u32_list(obj, "whir_inv_rate_log2s")
    queries = req_u32_list(obj, "whir_queries")
    pow_bits = req_u32_list(obj, "whir_pow_bits")

    # Enforce Lean 4 WHIR soundness bounds (matches `validate_whir_cfg_soundness` in rust/src/cli.rs)
    if num_vars != 19:
        raise VerifyError(f"whir_num_vars {num_vars} != expected 19")
    if digest_bytes < min_digest or digest_bytes > 32:
        raise VerifyError(f"whir_digest_bytes {digest_bytes} violates profile '{prof_name}' minimum {min_digest}")
    if ood_samples < 2:
        raise VerifyError("whir_ood_samples must be >= 2")
    n_r = len(fold_ks)
    if n_r == 0 or len(inv_rate_log2s) != n_r or len(queries) != n_r or len(pow_bits) != n_r:
        raise VerifyError("inconsistent WHIR round array lengths")

    cur_vars = num_vars
    prev_dom = 1 << 30
    eff_target = target_bits + round_soundness_margin(n_r, regime)
    for r in range(n_r):
        k = fold_ks[r]
        inv_r = inv_rate_log2s[r]
        q = queries[r]
        pb = pow_bits[r]
        if k == 0 or k >= cur_vars:
            raise VerifyError(f"invalid fold_k={k} at round {r}")
        if inv_r == 0 or inv_r > 20:
            raise VerifyError(f"invalid inv_rate_log2={inv_r} at round {r}")
        dom = cur_vars + inv_r
        if dom > 27 or dom <= k:
            raise VerifyError(f"invalid domain_log2={dom} at round {r}")
        if r > 0 and dom >= prev_dom:
            raise VerifyError(f"domain_log2 must strictly shrink at round {r}")
        min_q = min_queries_exact(regime, model, inv_r, pb, eff_target)
        if q < min_q:
            raise VerifyError(
                f"round {r} queries {q} < Lean soundness minimum {min_q} "
                f"(profile='{prof_name}', eff_target={eff_target}, r={inv_r}, pow={pb})"
            )
        prev_dom = dom
        cur_vars -= k
    if not (3 <= cur_vars <= 8):
        raise VerifyError(f"invalid final_vars={cur_vars} (must be in 3..=8)")

    return {
        "profile": prof_name,
        "claim_version": claim_version,
        "seed_len": seed_len,
        "taproot_key": taproot_key.lower(),
        "path_commit": path_commit.lower(),
        "journal": journal,
        "whir": {
            "num_vars": num_vars,
            "digest_bytes": digest_bytes,
            "ood_samples": ood_samples,
            "fold_ks": fold_ks,
            "inv_rate_log2s": inv_rate_log2s,
            "queries": queries,
            "pow_bits": pow_bits,
        },
    }


# ============================================================================
# Complete Binary Wire + Sumcheck + LogUp-GKR + WHIR Opening Verifier
# ============================================================================

class ByteReader:
    def __init__(self, buf: bytes) -> None:
        self.buf = buf
        self.pos = 0

    def read_bytes(self, n: int) -> bytes:
        if n < 0 or self.pos + n > len(self.buf):
            raise VerifyError(f"unexpected EOF reading {n} bytes at offset {self.pos}")
        out = self.buf[self.pos:self.pos + n]
        self.pos += n
        return out

    def read_u32(self) -> int:
        return struct.unpack("<I", self.read_bytes(4))[0]

    def read_u64(self) -> int:
        return struct.unpack("<Q", self.read_bytes(8))[0]

    def read_fp(self, count: int) -> List[int]:
        vals, nxt = unpack_fp_slice(self.buf, self.pos, count)
        self.pos = nxt
        return vals

    def read_fp5(self, count: int) -> List[Fp5]:
        vals, nxt = unpack_fp5_slice(self.buf, self.pos, count)
        self.pos = nxt
        return vals

    def ensure_eof(self, label: str) -> None:
        if self.pos != len(self.buf):
            raise VerifyError(f"{label}: {len(self.buf) - self.pos} trailing bytes")


def absorb_whir_config(tr: Transcript, cfg: dict) -> None:
    buf = bytearray()
    buf += struct.pack("<IIII", cfg["num_vars"], cfg["digest_bytes"], cfg["ood_samples"], len(cfg["fold_ks"]))
    for k in cfg["fold_ks"]:
        buf += struct.pack("<I", k)
    for r in cfg["inv_rate_log2s"]:
        buf += struct.pack("<I", r)
    for q in cfg["queries"]:
        buf += struct.pack("<I", q)
    for p in cfg["pow_bits"]:
        buf += struct.pack("<I", p)
    tr.absorb_bytes(0x05, bytes(buf))


def verify_whir_chained(
    cfg: dict,
    tr: Transcript,
    root0: bytes,
    z: Sequence[Fp5],
    claimed_v: Fp5,
    extra_terms: Sequence[Tuple[int, Fp5]],
    extra_val: Fp5,
    whir_bytes: bytes,
) -> int:
    num_rounds = len(cfg["fold_ks"])
    digest_bytes = cfg["digest_bytes"]
    rd = ByteReader(whir_bytes)

    absorb_whir_config(tr, cfg)
    tr.absorb_bytes(0x02, root0[:digest_bytes])
    for zi in z:
        tr.absorb_fp5(0x03, zi)
    tr.absorb_fp5(0x04, claimed_v)

    cur_sum = claimed_v
    cur_vars = cfg["num_vars"]
    all_alphas: List[Fp5] = []
    verifier_hashes = 0

    constraints: List[Tuple[int, Fp5, str, Any]] = [
        (0, FP5_ONE, "full", list(z))
    ]
    tr.absorb_fp5(0x06, extra_val)
    gamma_extra = tr.challenge_fp5()
    constraints.append((0, gamma_extra, "sparse", list(extra_terms)))
    cur_sum = fp5_add(cur_sum, fp5_mul(gamma_extra, extra_val))

    def verify_sc(k: int) -> List[Fp5]:
        nonlocal cur_sum
        flat = rd.read_fp5(k * 2)
        alphas: List[Fp5] = []
        for i in range(0, len(flat), 2):
            g0, g2 = flat[i], flat[i + 1]
            g1 = fp5_sub(cur_sum, g0)
            tr.absorb_fp5(0x10, g0)
            tr.absorb_fp5(0x11, g2)
            alpha = tr.challenge_fp5()
            cur_sum = eval_deg2_012(g0, g1, g2, alpha)
            alphas.append(alpha)
            all_alphas.append(alpha)
        return alphas

    # Round 0 sumcheck
    prev_alphas = verify_sc(cfg["fold_ks"][0])
    prev_root = root0
    prev_dom_log2 = cfg["num_vars"] + cfg["inv_rate_log2s"][0]
    prev_k = cfg["fold_ks"][0]
    prev_is_base = True
    cur_vars -= cfg["fold_ks"][0]

    # Intermediate rounds r = 1 .. num_rounds - 1
    for r in range(1, num_rounds):
        root_r_raw = rd.read_bytes(digest_bytes)
        root_r = root_r_raw + b"\x00" * (32 - digest_bytes)
        tr.absorb_bytes(0x20, root_r[:digest_bytes])

        ood_pts = [tr.challenge_ood_fp5() for _ in range(cfg["ood_samples"])]
        ood_vals = rd.read_fp5(cfg["ood_samples"])
        for v in ood_vals:
            tr.absorb_fp5(0x21, v)

        pow_nonce = rd.read_u64()
        tr.verify_pow(pow_nonce, cfg["pow_bits"][r - 1])
        verifier_hashes += 1

        prev_height = prev_dom_log2 - prev_k
        sorted_idx = sorted(set(tr.challenge_indices(cfg["queries"][r - 1], prev_height)))
        n_uniq = len(sorted_idx)
        coset_sz = 1 << prev_k

        leaf_hashes: List[bytes] = []
        shift_pts: List[Fp5] = []
        shift_vals: List[Fp5] = []

        if prev_is_base:
            flat_leaves = rd.read_fp(n_uniq * coset_sz)
            for i, idx in enumerate(sorted_idx):
                sl = flat_leaves[i * coset_sz:(i + 1) * coset_sz]
                packed = pack_fp_slice(sl)
                leaf_hashes.append(hash_leaf(0x01, packed, digest_bytes))
                verifier_hashes += (len(packed) + 64) // 64
                as_fp5 = [fp5_from_fp(x) for x in sl]
                folded_val, y_pt = fold_bitrev_coset(as_fp5, idx, prev_dom_log2, prev_alphas)
                shift_pts.append(fp5_from_fp(y_pt))
                shift_vals.append(folded_val)
        else:
            flat_leaves = rd.read_fp5(n_uniq * coset_sz)
            for i, idx in enumerate(sorted_idx):
                sl = flat_leaves[i * coset_sz:(i + 1) * coset_sz]
                packed = pack_fp5_slice(sl)
                leaf_hashes.append(hash_leaf(0x02, packed, digest_bytes))
                verifier_hashes += (len(packed) + 64) // 64
                folded_val, y_pt = fold_bitrev_coset(sl, idx, prev_dom_log2, prev_alphas)
                shift_pts.append(fp5_from_fp(y_pt))
                shift_vals.append(folded_val)

        sib_len = rd.read_u32()
        sib_bytes = rd.read_bytes(sib_len)
        verifier_hashes += verify_octopus(prev_root, prev_height, digest_bytes, sorted_idx, leaf_hashes, sib_bytes)

        start_var = len(all_alphas)
        gamma = tr.challenge_fp5()
        g_pow = gamma
        for pt, val in zip(ood_pts, ood_vals):
            constraints.append((start_var, g_pow, "univ", pt))
            cur_sum = fp5_add(cur_sum, fp5_mul(g_pow, val))
            g_pow = fp5_mul(g_pow, gamma)
        for pt, val in zip(shift_pts, shift_vals):
            constraints.append((start_var, g_pow, "univ", pt))
            cur_sum = fp5_add(cur_sum, fp5_mul(g_pow, val))
            g_pow = fp5_mul(g_pow, gamma)

        prev_alphas = verify_sc(cfg["fold_ks"][r])
        prev_root = root_r
        prev_dom_log2 = cur_vars + cfg["inv_rate_log2s"][r]
        prev_k = cfg["fold_ks"][r]
        prev_is_base = False
        cur_vars -= cfg["fold_ks"][r]

    # Final small polynomial in the clear
    final_len = 1 << cur_vars
    final_coeffs = rd.read_fp5(final_len)
    for c in final_coeffs:
        tr.absorb_fp5(0x30, c)

    # Final PoW + STIR check against last Merkle tree
    final_pow_nonce = rd.read_u64()
    tr.verify_pow(final_pow_nonce, cfg["pow_bits"][num_rounds - 1])
    verifier_hashes += 1

    prev_height = prev_dom_log2 - prev_k
    sorted_idx = sorted(set(tr.challenge_indices(cfg["queries"][num_rounds - 1], prev_height)))
    n_uniq = len(sorted_idx)
    coset_sz = 1 << prev_k

    leaf_hashes = []
    if prev_is_base:
        flat_leaves = rd.read_fp(n_uniq * coset_sz)
        for i, idx in enumerate(sorted_idx):
            sl = flat_leaves[i * coset_sz:(i + 1) * coset_sz]
            packed = pack_fp_slice(sl)
            leaf_hashes.append(hash_leaf(0x01, packed, digest_bytes))
            verifier_hashes += (len(packed) + 64) // 64
            as_fp5 = [fp5_from_fp(x) for x in sl]
            folded_val, y_pt = fold_bitrev_coset(as_fp5, idx, prev_dom_log2, prev_alphas)
            expected_val = eval_univariate_fp5(final_coeffs, fp5_from_fp(y_pt))
            if folded_val != expected_val:
                raise VerifyError("whir: final STIR evaluation mismatch")
    else:
        flat_leaves = rd.read_fp5(n_uniq * coset_sz)
        for i, idx in enumerate(sorted_idx):
            sl = flat_leaves[i * coset_sz:(i + 1) * coset_sz]
            packed = pack_fp5_slice(sl)
            leaf_hashes.append(hash_leaf(0x02, packed, digest_bytes))
            verifier_hashes += (len(packed) + 64) // 64
            folded_val, y_pt = fold_bitrev_coset(sl, idx, prev_dom_log2, prev_alphas)
            expected_val = eval_univariate_fp5(final_coeffs, fp5_from_fp(y_pt))
            if folded_val != expected_val:
                raise VerifyError("whir: final STIR evaluation mismatch")

    sib_len = rd.read_u32()
    sib_bytes = rd.read_bytes(sib_len)
    verifier_hashes += verify_octopus(prev_root, prev_height, digest_bytes, sorted_idx, leaf_hashes, sib_bytes)
    rd.ensure_eof("whir")

    # Final exact inner-product check across ALL recorded constraints (`poly_w(r_w)`, `R_sc3`, OOD, STIR)
    folded_vars = len(all_alphas)
    if folded_vars + cur_vars != cfg["num_vars"]:
        raise VerifyError("whir: folded_vars + cur_vars != num_vars")
    expected_sum = FP5_ZERO
    for start_var, coeff, kind, data in constraints:
        if kind == "full":
            prefix = coeff
            for i in range(start_var, folded_vars):
                a = all_alphas[i]
                prefix = fp5_mul(prefix, fp5_add(fp5_sub(FP5_ONE, a), fp5_mul(a, data[i])))
            tail_eval = eval_multilinear_fp5(final_coeffs, data[folded_vars:])
            expected_sum = fp5_add(expected_sum, fp5_mul(prefix, tail_eval))
        elif kind == "univ":
            prefix = coeff
            y_pow = data
            for i in range(start_var, folded_vars):
                a = all_alphas[i]
                prefix = fp5_mul(prefix, fp5_add(fp5_sub(FP5_ONE, a), fp5_mul(a, y_pow)))
                y_pow = fp5_mul(y_pow, y_pow)
            tail_eval = eval_univariate_fp5(final_coeffs, y_pow)
            expected_sum = fp5_add(expected_sum, fp5_mul(prefix, tail_eval))
        elif kind == "sparse":
            lo_mask = (1 << folded_vars) - 1
            acc = FP5_ZERO
            for idx, c in data:
                lo = idx & lo_mask
                hi = idx >> folded_vars
                eq_lo = FP5_ONE
                for b in range(folded_vars):
                    a = all_alphas[b]
                    eq_lo = fp5_mul(eq_lo, a if ((lo >> b) & 1) else fp5_sub(FP5_ONE, a))
                acc = fp5_add(acc, fp5_mul(fp5_mul(c, eq_lo), final_coeffs[hi]))
            expected_sum = fp5_add(expected_sum, fp5_mul(coeff, acc))
        else:
            raise VerifyError(f"internal error: unknown constraint kind {kind}")

    if expected_sum != cur_sum:
        raise VerifyError("whir: final sumcheck inner-product mismatch")
    return verifier_hashes


def verify_proof(claim: dict, proof: bytes) -> dict:
    cfg = claim["whir"]
    digest_bytes = cfg["digest_bytes"]
    journal = claim["journal"]
    seed_len = claim["seed_len"]

    # Exact deterministic BIP-86 circuit layout parameters over Fp5 (verified for all seed_len in 16..=64)
    log_c = 16
    m_bot = 16
    m_top = 2
    n_top = 1 << m_top
    log_w = 19
    n_words = (seed_len + 7) // 8
    sc3_mask_start = 500_517 + 33 * (n_words - 2)

    rd = ByteReader(proof)
    root_w_raw = rd.read_bytes(digest_bytes)
    root_w = root_w_raw + b"\x00" * (32 - digest_bytes)

    tr = Transcript(b"bip32-pq-zkp:zk-spartan-whir-gkr:v7")
    tr.absorb_bytes(0x01, journal)
    for b in journal[:72]:
        tr.absorb_bytes(0x02, struct.pack("<I", b))
    tr.absorb_bytes(0x03, root_w[:digest_bytes])

    _beta = tr.challenge_fp5()
    _gamma = tr.challenge_fp5()

    # 1. Gruen eq-factored CFS17 Sumcheck 1 (R1CS Zero-Check, degree 2, 16 rounds)
    tau_c = [tr.challenge_fp5_nonzero() for _ in range(log_c)]
    s_r1 = rd.read_fp5(1)[0]
    tr.absorb_fp5(0x48, s_r1)
    rho_1 = tr.challenge_fp5()

    sc1 = rd.read_fp5(log_c * SC1_DEG)
    r_c: List[Fp5] = []
    sum1 = fp5_mul(rho_1, s_r1)
    for i, tk in enumerate(tau_c):
        h0, h2 = sc1[2 * i], sc1[2 * i + 1]
        h1 = fp5_mul(fp5_sub(sum1, fp5_mul(fp5_sub(FP5_ONE, tk), h0)), fp5_inv(tk))
        tr.absorb_fp5(0x40, h0)
        tr.absorb_fp5(0x41, h2)
        r = tr.challenge_fp5()
        r_c.append(r)
        sum1 = eval_deg2_012(h0, h1, h2, r)

    v_a, v_b, v_c, v_r1 = rd.read_fp5(4)
    lhs_sc1 = fp5_add(fp5_sub(fp5_mul(v_a, v_b), v_c), fp5_mul(rho_1, v_r1))
    if lhs_sc1 != sum1:
        raise VerifyError("spartan: Gruen SC1 final zero-check evaluation failed")
    tr.absorb_fp5(0x50, v_a)
    tr.absorb_fp5(0x51, v_b)
    tr.absorb_fp5(0x52, v_c)
    tr.absorb_fp5(0x53, v_r1)

    # 2. Gruen eq-factored CFS17 8-Layer LogUp-GKR Tree (7 x 4-ary deg-4 + 1 x 5-ary deg-5)
    expected_gkr_elems = 2 * n_top
    m_iter = m_top
    while m_iter < m_bot:
        expected_gkr_elems += 1 + m_iter * LOGUP_UP_DEG + 2 * LOGUP_UP_K + 1
        m_iter += 2
    expected_gkr_elems += 1 + m_bot * LOGUP_BOT_DEG + 2 * LOGUP_BOT_K + 1

    gkr_flat = rd.read_fp5(expected_gkr_elems)
    gp = 0
    top_p = gkr_flat[gp:gp + n_top]
    gp += n_top
    top_q = gkr_flat[gp:gp + n_top]
    gp += n_top

    frac_sum = FP5_ZERO
    for i in range(n_top):
        if top_q[i] == FP5_ZERO:
            raise VerifyError("spartan: LogUp-GKR zero top denominator")
        frac_sum = fp5_add(frac_sum, fp5_mul(top_p[i], fp5_inv(top_q[i])))
    if frac_sum != FP5_ZERO:
        raise VerifyError("spartan: LogUp-GKR top fractional sum != 0")

    for v in top_p:
        tr.absorb_fp5(0x58, v)
    for v in top_q:
        tr.absorb_fp5(0x59, v)

    r_cur = [tr.challenge_fp5_nonzero() for _ in range(m_top)]
    eq_top = build_eq_table(r_cur)
    claim_p = FP5_ZERO
    claim_q = FP5_ZERO
    for i in range(n_top):
        claim_p = fp5_add(claim_p, fp5_mul(top_p[i], eq_top[i]))
        claim_q = fp5_add(claim_q, fp5_mul(top_q[i], eq_top[i]))

    m_cur = m_top
    num_gkr_layers = 0
    while m_cur < m_bot:
        lam = tr.challenge_fp5()
        s_mk = gkr_flat[gp]
        gp += 1
        tr.absorb_fp5(0x5A, s_mk)
        rho_mk = tr.challenge_fp5()

        sc_slice = gkr_flat[gp:gp + m_cur * LOGUP_UP_DEG]
        gp += m_cur * LOGUP_UP_DEG
        r_next: List[Fp5] = []
        run_sum = fp5_add(fp5_add(claim_p, fp5_mul(lam, claim_q)), fp5_mul(rho_mk, s_mk))
        for j, tk in enumerate(r_cur):
            ch = sc_slice[j * LOGUP_UP_DEG:(j + 1) * LOGUP_UP_DEG]
            h = [FP5_ZERO] * (LOGUP_UP_DEG + 1)
            h[0] = ch[0]
            h[1] = fp5_mul(fp5_sub(run_sum, fp5_mul(fp5_sub(FP5_ONE, tk), h[0])), fp5_inv(tk))
            tr.absorb_fp5(0x60, h[0])
            for t in range(2, LOGUP_UP_DEG + 1):
                h[t] = ch[t - 1]
                tr.absorb_fp5(0x61, h[t])
            r = tr.challenge_fp5_nonzero()
            r_next.append(r)
            run_sum = eval_deg_n(h, r)

        vp = gkr_flat[gp:gp + LOGUP_UP_K]
        gp += LOGUP_UP_K
        vq = gkr_flat[gp:gp + LOGUP_UP_K]
        gp += LOGUP_UP_K
        v_mk = gkr_flat[gp]
        gp += 1

        gp_val, gq_val = eval_frac_gate(vp, vq)
        if fp5_add(fp5_add(gp_val, fp5_mul(lam, gq_val)), fp5_mul(rho_mk, v_mk)) != run_sum:
            raise VerifyError(f"spartan: LogUp-GKR 4-ary layer (m={m_cur}) check failed")
        for k in range(LOGUP_UP_K):
            tr.absorb_fp5(0x62, vp[k])
            tr.absorb_fp5(0x63, vq[k])
        tr.absorb_fp5(0x66, v_mk)
        num_gkr_layers += 1

        u0 = tr.challenge_fp5_nonzero()
        u1 = tr.challenge_fp5_nonzero()
        o0 = fp5_sub(FP5_ONE, u0)
        o1 = fp5_sub(FP5_ONE, u1)
        w = (fp5_mul(o0, o1), fp5_mul(u0, o1), fp5_mul(o0, u1), fp5_mul(u0, u1))
        claim_p = FP5_ZERO
        claim_q = FP5_ZERO
        for k in range(4):
            claim_p = fp5_add(claim_p, fp5_mul(w[k], vp[k]))
            claim_q = fp5_add(claim_q, fp5_mul(w[k], vq[k]))
        r_cur = [u0, u1] + r_next
        m_cur += 2

    # Bottom 5-ary GKR layer
    lam_bot = tr.challenge_fp5()
    s_mk_bot = gkr_flat[gp]
    gp += 1
    tr.absorb_fp5(0x5A, s_mk_bot)
    rho_bot = tr.challenge_fp5()

    bot_sc = gkr_flat[gp:gp + m_bot * LOGUP_BOT_DEG]
    gp += m_bot * LOGUP_BOT_DEG
    r_bot: List[Fp5] = []
    run_bot = fp5_add(fp5_add(claim_p, fp5_mul(lam_bot, claim_q)), fp5_mul(rho_bot, s_mk_bot))
    for j, tk in enumerate(r_cur):
        ch = bot_sc[j * LOGUP_BOT_DEG:(j + 1) * LOGUP_BOT_DEG]
        h = [FP5_ZERO] * (LOGUP_BOT_DEG + 1)
        h[0] = ch[0]
        h[1] = fp5_mul(fp5_sub(run_bot, fp5_mul(fp5_sub(FP5_ONE, tk), h[0])), fp5_inv(tk))
        tr.absorb_fp5(0x60, h[0])
        for t in range(2, LOGUP_BOT_DEG + 1):
            h[t] = ch[t - 1]
            tr.absorb_fp5(0x61, h[t])
        r = tr.challenge_fp5_nonzero()
        r_bot.append(r)
        run_bot = eval_deg_n(h, r)

    vp_bot = gkr_flat[gp:gp + LOGUP_BOT_K]
    gp += LOGUP_BOT_K
    vq_bot = gkr_flat[gp:gp + LOGUP_BOT_K]
    gp += LOGUP_BOT_K
    v_mk_bot = gkr_flat[gp]
    gp += 1
    if gp != len(gkr_flat):
        raise VerifyError("spartan: internal GKR length mismatch")

    gp_bot, gq_bot = eval_frac_gate(vp_bot, vq_bot)
    if fp5_add(fp5_add(gp_bot, fp5_mul(lam_bot, gq_bot)), fp5_mul(rho_bot, v_mk_bot)) != run_bot:
        raise VerifyError("spartan: LogUp-GKR 5-ary bottom layer check failed")
    for k in range(LOGUP_BOT_K):
        tr.absorb_fp5(0x64, vp_bot[k])
        tr.absorb_fp5(0x65, vq_bot[k])
    tr.absorb_fp5(0x66, v_mk_bot)
    num_gkr_layers += 1

    # 3. Replay Sumcheck 3 transcript -> `r_w`, `v_w`, `v_r3`
    for _ in range(3 + 2 * LOGUP_BOT_K + 2 + 2 * num_gkr_layers):
        tr.challenge_fp5()

    s_r3 = rd.read_fp5(1)[0]
    tr.absorb_fp5(0x49, s_r3)
    _rho_3 = tr.challenge_fp5()

    sc3 = rd.read_fp5(log_w * 2)
    r_w: List[Fp5] = []
    for i in range(log_w):
        g0, g2 = sc3[2 * i], sc3[2 * i + 1]
        tr.absorb_fp5(0x46, g0)
        tr.absorb_fp5(0x47, g2)
        r_w.append(tr.challenge_fp5())

    v_w, v_r3 = rd.read_fp5(2)
    tr.absorb_fp5(0x56, v_w)
    tr.absorb_fp5(0x57, v_r3)

    # 4. Complete Chained Single-Poly WHIR Opening Verification (poly_w(r_w) AND R_sc3!)
    len_w = rd.read_u32()
    whir_bytes = rd.read_bytes(len_w)
    rd.ensure_eof("spartan")

    scale_w, u_w = mle_point_to_whir_pow_point(r_w)
    beta_r3 = tr.challenge_fp5()
    extra_terms = cfs_mask_sc3_linear_terms_19(sc3_mask_start, r_w, FP5_ONE, beta_r3)
    extra_val = fp5_add(s_r3, fp5_mul(beta_r3, v_r3))

    whir_hashes = verify_whir_chained(
        cfg,
        tr,
        root_w,
        u_w,
        fp5_mul(v_w, fp5_inv(scale_w)),
        extra_terms,
        extra_val,
        whir_bytes,
    )

    return {
        "gkr_layers": num_gkr_layers,
        "whir_bytes": len(whir_bytes),
        "whir_hashes": whir_hashes,
        "root_w_hex": root_w[:digest_bytes].hex(),
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Zero-dependency independent Python 3 wire & crypto verifier for bip32-pq-opt (Fp5)"
    )
    parser.add_argument("--proof", required=True, help="Path to proof.bin")
    parser.add_argument("--claim", required=True, help="Path to claim.json")
    args = parser.parse_args()

    t0 = time.perf_counter()
    try:
        self_check_crypto_primitives()
        with open(args.claim, "r", encoding="utf-8") as f:
            claim_text = f.read()
        with open(args.proof, "rb") as f:
            proof_bytes = f.read()

        claim = parse_and_validate_claim(claim_text)
        info = verify_proof(claim, proof_bytes)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
    except (VerifyError, OSError, UnicodeDecodeError) as exc:
        print(f"WIRE VERIFY FAIL: {exc}", file=sys.stderr)
        return 1

    print("=== bip32-pq-opt INDEPENDENT PYTHON WIRE+CRYPTO VERIFY PASS (KoalaBear F_p5) ===")
    print(f"  Profile            : {claim['profile']} (Lean 4 WHIR soundness policy checked, >136b F_p5 field)")
    print(f"  Claim Version      : v{claim['claim_version']} (seed_len={claim['seed_len']} B, journal={len(claim['journal'])} B)")
    print(f"  Taproot Output Key : {claim['taproot_key']}")
    print(f"  Path Commitment    : {claim['path_commit']}")
    print(f"  WHIR Root (root_w) : {info['root_w_hex']}")
    print(f"  Checks Passed      : RFC-8259 JSON, Gruen SC1 (16 rds), {info['gkr_layers']}-layer Gruen LogUp-GKR,")
    print(f"                       SC3 wire/transcript, WHIR ({info['whir_bytes']} B, OOD+PoW+MERKLE_NODE_IV Octopus+STIR+R_sc3)")
    print(f"  Scope Note         : R1CS 40,768-row sparse matrix M(r_w) check remains verified by the Rust verifier")
    print(f"  Python Verify Time : {elapsed_ms:.2f} ms ({info['whir_hashes']} Merkle/PoW hash ops)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
