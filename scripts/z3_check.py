#!/usr/bin/env python3
"""
Fast Z3 SMT bit-vector verification gate (< 150 ms) for low-level algebraic and bit-vector
identities actually used inside our BIP-86 STARK/GKR circuit:

  1. SHA-512 64-bit `Ch(e, f, g)` non-overlapping sum & XOR equivalence:
     `(e & f) + ((~e) & g) == (e & f) ^ ((~e) & g) == g ^ (e & (f ^ g))` (justifies `T_and8` linear sum!)
  2. SHA-512 64-bit `Maj(a, b, c)` algebraic equivalence:
     `(a & b) ^ (a & c) ^ (b & c) == (a & b) ^ (c & (a ^ b))`
  3. 24-bit SHA-512 `T_u3` carry modular addition (`24 + 24 + 16` limbs, `enforce_add_mod64`):
     verifies exact 64-bit modular wrap AND strict non-overflow `< KOALA_P` for 6 addends + K!
  4. 11-bit `secp256k1` `SECP_P_11` decomposition & fast `< SECP_P` complement check (`enforce_lt_secp_p_11`):
     verifies `SECP_P = 2^256 - (977 + 1024 * 2048^2)` and exact `< SECP_P` equivalence!
  5. 11-bit `secp256k1` fused chord limb-product carry bound (`enforce_fp_mul_fused_lc_11`):
     verifies max single-column product sum + carry `< KOALA_P / 2`!
  6. `< SECP_N` complement carry-out equivalence (`enforce_lt_secp_n`):
     for all 256-bit `x`, `x < SECP_N <-> x + (2^256 - SECP_N) < 2^256`!
  7. BIP-32 `(il + k) mod SECP_N` 1-bit quotient soundness (`gadget_bip32_scalar_add`):
     for all `a, b, r < SECP_N`, `q in {0, 1}`, `a + b == q * SECP_N + r -> r == (a + b) mod SECP_N`!
  8. Fused SHA-512 `S0(a)` (`h27 = hi2 + hi7`) & `s0(w)` (`h17 = hi1 + hi7`) bit-vector identities!
"""
import subprocess
import sys
import time

SMT2 = """
(set-logic QF_BV)

; 1. SHA-512 Ch(e,f,g): (e & f) and ((~e) & g) have disjoint 1-bits, so integer + equals XOR!
(declare-const e (_ BitVec 64))
(declare-const f (_ BitVec 64))
(declare-const g (_ BitVec 64))
(push)
(assert (or
  (distinct (bvadd (bvand e f) (bvand (bvnot e) g))
            (bvxor (bvand e f) (bvand (bvnot e) g)))
  (distinct (bvxor (bvand e f) (bvand (bvnot e) g))
            (bvxor g (bvand e (bvxor f g))))))
(check-sat)
(pop)

; 2. SHA-512 Maj(a,b,c) algebraic equivalence
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(declare-const c (_ BitVec 64))
(push)
(assert (distinct
  (bvxor (bvxor (bvand a b) (bvand a c)) (bvand b c))
  (bvxor (bvand a b) (bvand c (bvxor a b)))))
(check-sat)
(pop)

; 3. 24-bit SHA-512 modular addition (`24 + 24 + 16` limbs, `T_u3` carry in [0..7], `< KOALA_P`):
;    (a) Exact 64-bit `24+24+16` carry-propagation reconstruction (inductive step for any # of addends)
;    (b) Exact 7-addend 24-bit limb sum + carry-in <= 7 satisfies `carry_out < 8` AND `sum < KOALA_P`!
(declare-const u64 (_ BitVec 64))
(declare-const v64 (_ BitVec 64))
(declare-const m0 (_ BitVec 24))
(declare-const m1 (_ BitVec 24))
(declare-const m2 (_ BitVec 24))
(declare-const m3 (_ BitVec 24))
(declare-const m4 (_ BitVec 24))
(declare-const m5 (_ BitVec 24))
(declare-const m6 (_ BitVec 24))
(declare-const cin3 (_ BitVec 3))
(push)
(define-fun ext32 ((x (_ BitVec 24))) (_ BitVec 32) ((_ zero_extend 8) x))
(define-fun ext32_16 ((x (_ BitVec 16))) (_ BitVec 32) ((_ zero_extend 16) x))
(define-fun koala_p () (_ BitVec 32) (_ bv2130706433 32))
; (a) Exact 64-bit `24 + 24 + 16` limb reconstruction
(define-fun r0 () (_ BitVec 32) (bvadd (ext32 ((_ extract 23 0) u64)) (ext32 ((_ extract 23 0) v64))))
(define-fun rc0 () (_ BitVec 32) (bvlshr r0 (_ bv24 32)))
(define-fun r1 () (_ BitVec 32) (bvadd rc0 (bvadd (ext32 ((_ extract 47 24) u64)) (ext32 ((_ extract 47 24) v64)))))
(define-fun rc1 () (_ BitVec 32) (bvlshr r1 (_ bv24 32)))
(define-fun r2 () (_ BitVec 32) (bvadd rc1 (bvadd (ext32_16 ((_ extract 63 48) u64)) (ext32_16 ((_ extract 63 48) v64)))))
(define-fun recomposed () (_ BitVec 64)
  (concat ((_ extract 15 0) r2) (concat ((_ extract 23 0) r1) ((_ extract 23 0) r0))))
; (b) 7-addend 24-bit limb sum + T_u3 carry-in (`0..7`) stays `< 8*2^24 << KOALA_P` and `carry_out < 8`
(define-fun s7 () (_ BitVec 32)
  (bvadd ((_ zero_extend 29) cin3)
    (bvadd (bvadd (bvadd (ext32 m0) (ext32 m1)) (bvadd (ext32 m2) (ext32 m3)))
           (bvadd (bvadd (ext32 m4) (ext32 m5)) (ext32 m6)))))
(assert (or
  (distinct recomposed (bvadd u64 v64))
  (bvuge (bvlshr s7 (_ bv24 32)) (_ bv8 32))
  (bvuge s7 koala_p)))
(check-sat)
(pop)

; 4. 11-bit `secp256k1` `SECP_P` complement check (`enforce_lt_secp_p_11`):
;    `x < SECP_P <-> x + (977 + 1024 * 2048^2) < 2^256`
(declare-const xp (_ BitVec 256))
(push)
(define-fun secp_p () (_ BitVec 257)
  (concat #b0 #xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F))
(define-fun comp_p () (_ BitVec 257) (bvadd (_ bv977 257) (bvshl (_ bv1024 257) (_ bv22 257))))
(define-fun two256 () (_ BitVec 257) (bvshl (_ bv1 257) (_ bv256 257)))
(define-fun xp257 () (_ BitVec 257) ((_ zero_extend 1) xp))
(assert (or
  (distinct (bvadd secp_p comp_p) two256)
  (distinct (bvult xp257 secp_p) (bvult (bvadd xp257 comp_p) two256))))
(check-sat)
(pop)

; 5. 11-bit `secp256k1` fused chord carry non-overflow (`24 * 2047^2 + 24 * 2047^2 + 131072 < KOALA_P / 2`)
(declare-const l_a (_ BitVec 11))
(declare-const l_b (_ BitVec 11))
(declare-const l_q (_ BitVec 11))
(declare-const l_p (_ BitVec 11))
(declare-const cy (_ BitVec 17))
(push)
(define-fun p_ab () (_ BitVec 32)
  ((_ zero_extend 10) (bvmul ((_ zero_extend 11) l_a) ((_ zero_extend 11) l_b))))
(define-fun p_qp () (_ BitVec 32)
  ((_ zero_extend 10) (bvmul ((_ zero_extend 11) l_q) ((_ zero_extend 11) l_p))))
(define-fun prod_max () (_ BitVec 32)
  (bvadd (bvmul (_ bv24 32) (bvadd p_ab p_qp)) ((_ zero_extend 15) cy)))
(assert (bvuge prod_max (_ bv1065353216 32))) ; KOALA_P / 2
(check-sat)
(pop)

; 6. `< SECP_N` complement carry-out equivalence (`enforce_lt_secp_n`)
(declare-const xn (_ BitVec 256))
(push)
(define-fun secp_n () (_ BitVec 257)
  (concat #b0 #xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141))
(define-fun two256 () (_ BitVec 257) (bvshl (_ bv1 257) (_ bv256 257)))
(define-fun comp_n () (_ BitVec 257) (bvsub two256 secp_n))
(define-fun xn257 () (_ BitVec 257) ((_ zero_extend 1) xn))
(assert (distinct (bvult xn257 secp_n) (bvult (bvadd xn257 comp_n) two256)))
(check-sat)
(pop)

; 7. BIP-32 `(il + k) mod SECP_N` 1-bit quotient soundness (`gadget_bip32_scalar_add`)
(declare-const ka (_ BitVec 256))
(declare-const kb (_ BitVec 256))
(declare-const kr (_ BitVec 256))
(declare-const qbit (_ BitVec 1))
(push)
(define-fun secp_n () (_ BitVec 257)
  (concat #b0 #xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141))
(define-fun ka257 () (_ BitVec 257) ((_ zero_extend 1) ka))
(define-fun kb257 () (_ BitVec 257) ((_ zero_extend 1) kb))
(define-fun kr257 () (_ BitVec 257) ((_ zero_extend 1) kr))
(define-fun qn () (_ BitVec 257) (ite (= qbit #b1) secp_n (_ bv0 257)))
(define-fun sum_ab () (_ BitVec 257) (bvadd ka257 kb257))
(define-fun expected_r () (_ BitVec 257)
  (ite (bvuge sum_ab secp_n) (bvsub sum_ab secp_n) sum_ab))
(assert (and
  (bvult ka257 secp_n)
  (bvult kb257 secp_n)
  (bvult kr257 secp_n)
  (= sum_ab (bvadd qn kr257))
  (distinct kr257 expected_r)))
(check-sat)
(pop)

; 8. Fused SHA-512 `h27` & `h17` sparse-base4 byte rotation identities (all 8-bit bytes `b`)
(declare-const bv8 (_ BitVec 8))
(push)
(define-fun sp8 ((x (_ BitVec 8))) (_ BitVec 32)
  (bvadd
    (bvadd
      (bvadd (ite (= ((_ extract 0 0) x) #b1) (_ bv1 32) (_ bv0 32))
             (ite (= ((_ extract 1 1) x) #b1) (_ bv4 32) (_ bv0 32)))
      (bvadd (ite (= ((_ extract 2 2) x) #b1) (_ bv16 32) (_ bv0 32))
             (ite (= ((_ extract 3 3) x) #b1) (_ bv64 32) (_ bv0 32))))
    (bvadd
      (bvadd (ite (= ((_ extract 4 4) x) #b1) (_ bv256 32) (_ bv0 32))
             (ite (= ((_ extract 5 5) x) #b1) (_ bv1024 32) (_ bv0 32)))
      (bvadd (ite (= ((_ extract 6 6) x) #b1) (_ bv4096 32) (_ bv0 32))
             (ite (= ((_ extract 7 7) x) #b1) (_ bv16384 32) (_ bv0 32))))))
(define-fun lo1 () (_ BitVec 32) (sp8 (bvand bv8 (_ bv1 8))))
(define-fun hi1 () (_ BitVec 32) (sp8 (bvlshr bv8 (_ bv1 8))))
(define-fun lo2 () (_ BitVec 32) (sp8 (bvand bv8 (_ bv3 8))))
(define-fun hi2 () (_ BitVec 32) (sp8 (bvlshr bv8 (_ bv2 8))))
(define-fun lo7 () (_ BitVec 32) (sp8 (bvand bv8 (_ bv127 8))))
(define-fun hi7 () (_ BitVec 32) (sp8 (bvlshr bv8 (_ bv7 8))))
(define-fun spb () (_ BitVec 32) (sp8 bv8))
(assert (or
  ; h27 identity: 4^6*lo2 + 4*lo7 + 4^8*(hi2 + hi7) == 4100 * sp(b)
  (distinct (bvadd (bvadd (bvmul (_ bv4096 32) lo2) (bvmul (_ bv4 32) lo7))
                   (bvmul (_ bv65536 32) (bvadd hi2 hi7)))
            (bvmul (_ bv4100 32) spb))
  ; h17 identity: 4^7*lo1 + 4*lo7 + 4^8*(hi1 + hi7) == 16388 * sp(b)
  (distinct (bvadd (bvadd (bvmul (_ bv16384 32) lo1) (bvmul (_ bv4 32) lo7))
                   (bvmul (_ bv65536 32) (bvadd hi1 hi7)))
            (bvmul (_ bv16388 32) spb))))
(check-sat)
(pop)
"""


def main():
    t0 = time.perf_counter()
    res = subprocess.run(["z3", "-in"], input=SMT2, text=True, capture_output=True, check=True)
    lines = [ln.strip() for ln in res.stdout.strip().splitlines() if ln.strip()]
    dt_ms = (time.perf_counter() - t0) * 1000.0
    expected = ["unsat"] * 8
    if lines != expected:
        print(f"Z3_SMT_FAIL: got {lines} (expected 8x unsat)", file=sys.stderr)
        sys.exit(1)
    print(f"Z3 SMT Gate: PASS (8/8 bit-vector identities proven UNSAT) in {dt_ms:.1f} ms")


if __name__ == "__main__":
    main()
