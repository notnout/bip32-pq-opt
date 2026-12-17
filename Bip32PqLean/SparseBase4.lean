import Bip32PqLean.KoalaBear

/-!
# Sparse Base-4 Lookup Algebra (SHA-512 / SHA-256) & Non-Native Integer Soundness

Machine-checked Lean 4 proofs (zero Mathlib, zero `sorry`, zero `native_decide`) of the
exact lookup & arithmetic gadgets powering our ultra-compact BIP-86 R1CS+LogUp circuit:
1. **`sp4` (4-bit nibble -> base-4 sparse integer):**
   For ALL `4,096` triples `(x, y, z) ∈ [0..15]^3`:
   - `S = sp4(x) + sp4(y) + sp4(z) < 256` (fits in a **256-entry** lookup table!)
   - Low bit of each base-4 digit of `S` equals **`x ^^^ y ^^^ z`** (simultaneous 3-way XOR!)
   - High bit of each base-4 digit of `S` equals **`Maj(x, y, z)`** (simultaneous Majority!)
2. **Reuse of the SAME 256-entry table for `AND` and `Ch(e, f, g)`:**
   For ALL `4,096` triples `(e, f, g) ∈ [0..15]^3`:
   - `unpackMaj4 (sp4 e + sp4 f) = e &&& f`
   - `unpackMaj4 (sp4 (15 - e) + sp4 g) = (15 - e) &&& g`
   - `unpackMaj4 (sp4 e + sp4 f) + unpackMaj4 (sp4 (15 - e) + sp4 g) = Ch(e, f, g)`!
3. **Zero-overflow integer equality lifting mod `KOALA_P`:**
   For 8-bit limb 256-bit `secp256k1` multiplication (`32 × 8b` limbs), max residual is
   `< 2^23 < KOALA_P / 2`, so congruence mod `KOALA_P` lifts to **exact equality in `ℤ`**!
-/

namespace Bip32PqLean.SparseBase4

open Bip32PqLean.KoalaBear

/-- Map a 4-bit nibble `x ∈ [0..15]` to its base-4 sparse integer `∑_{j=0}^3 bit_j(x) * 4^j`. -/
def sp4 (x : Nat) : Nat :=
  (x % 2)
  + 4 * ((x / 2) % 2)
  + 16 * ((x / 4) % 2)
  + 64 * ((x / 8) % 2)

/-- Extract the 4-bit XOR (bit 0 of each base-4 digit) from `S ∈ [0..255]`. -/
def unpackXor4 (s : Nat) : Nat :=
  (s % 2)
  + 2 * ((s / 4) % 2)
  + 4 * ((s / 16) % 2)
  + 8 * ((s / 64) % 2)

/-- Extract the 4-bit Majority / Carry (bit 1 of each base-4 digit) from `S ∈ [0..255]`. -/
def unpackMaj4 (s : Nat) : Nat :=
  ((s / 2) % 2)
  + 2 * ((s / 8) % 2)
  + 4 * ((s / 32) % 2)
  + 8 * ((s / 128) % 2)

/-- Standard 4-bit `Maj(a, b, c) = (a & b) ^ (a & c) ^ (b & c)`. -/
def maj4 (a b c : Nat) : Nat :=
  ((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c)

/-- Standard 4-bit `Ch(e, f, g) = (e & f) ^ ((15 - e) & g)`. -/
def ch4 (e f g : Nat) : Nat :=
  (e &&& f) ^^^ ((15 - e) &&& g)

/-- Helper: check property over all `x < n`. -/
def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allLt k p

theorem allLt_sound {n : Nat} {p : Nat → Bool} (h : allLt n p = true) :
    ∀ x, x < n → p x = true := by
  induction n with
  | zero =>
      intro x hx; omega
  | succ k ih =>
      simp only [allLt, Bool.and_eq_true] at h
      intro x hx
      by_cases hxk : x = k
      · subst hxk; exact h.1
      · exact ih h.2 x (by omega)

/-- Exhaustive kernel-checked verification over all `4,096` triples `(x, y, z) ∈ [0..15]^3`:
    `S = sp4 x + sp4 y + sp4 z < 256`, `unpackXor4 S = x ^^^ y ^^^ z`, `unpackMaj4 S = maj4 x y z`! -/
def checkAllXorMaj : Bool :=
  allLt 16 fun x =>
    allLt 16 fun y =>
      allLt 16 fun z =>
        let s := sp4 x + sp4 y + sp4 z
        decide (s < 256 ∧ unpackXor4 s = (x ^^^ y ^^^ z) ∧ unpackMaj4 s = maj4 x y z)

theorem checkAllXorMaj_true : checkAllXorMaj = true := by decide

theorem sparse4_xor_maj_exact {x y z : Nat} (hx : x < 16) (hy : y < 16) (hz : z < 16) :
    let s := sp4 x + sp4 y + sp4 z
    s < 256 ∧ unpackXor4 s = (x ^^^ y ^^^ z) ∧ unpackMaj4 s = maj4 x y z := by
  have h1 := allLt_sound checkAllXorMaj_true x hx
  have h2 := allLt_sound h1 y hy
  have h3 := allLt_sound h2 z hz
  exact of_decide_eq_true h3

/-- Exhaustive kernel-checked verification over all `4,096` triples `(e, f, g) ∈ [0..15]^3`:
    reusing `unpackMaj4` computes `Ch(e, f, g)` with ZERO extra lookup tables! -/
def checkAllCh : Bool :=
  allLt 16 fun e =>
    allLt 16 fun f =>
      allLt 16 fun g =>
        let s1 := sp4 e + sp4 f
        let s2 := sp4 (15 - e) + sp4 g
        decide (s1 < 256 ∧ s2 < 256 ∧
                unpackMaj4 s1 = (e &&& f) ∧
                unpackMaj4 s2 = ((15 - e) &&& g) ∧
                unpackMaj4 s1 + unpackMaj4 s2 = ch4 e f g)

theorem checkAllCh_true : checkAllCh = true := by decide

theorem sparse4_ch_exact {e f g : Nat} (he : e < 16) (hf : f < 16) (hg : g < 16) :
    let s1 := sp4 e + sp4 f
    let s2 := sp4 (15 - e) + sp4 g
    s1 < 256 ∧ s2 < 256 ∧
    unpackMaj4 s1 = (e &&& f) ∧
    unpackMaj4 s2 = ((15 - e) &&& g) ∧
    unpackMaj4 s1 + unpackMaj4 s2 = ch4 e f g := by
  have h1 := allLt_sound checkAllCh_true e he
  have h2 := allLt_sound h1 f hf
  have h3 := allLt_sound h2 g hg
  exact of_decide_eq_true h3

/--
Zero-overflow lifting lemma for 8-bit-limb `secp256k1` 63-point polynomial multiplication mod `KOALA_P`:
If two nonnegative integers `a, b < KOALA_P` satisfy `a % KOALA_P = b % KOALA_P`, then `a = b`!
In our 8-bit limb multiplication, adding fixed bias `B = 8,388,608` makes both sides strictly in
`[0, 16,777,216) ⊂ [0, KOALA_P)`, lifting polynomial agreement mod `KOALA_P` to exact equality in `ℕ`!
-/
theorem mod_koala_lifts_to_eq {a b : Nat} (ha : a < KOALA_P) (hb : b < KOALA_P)
    (hmod : a % KOALA_P = b % KOALA_P) : a = b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

/-- Exact numerical bound check: `32 * 255^2 + 255 + 257 * 8192 < 8,388,608` and `2 * 8,388,608 < KOALA_P`! -/
theorem secp_8bit_limb_no_overflow :
    32 * 255 * 255 + 255 + 257 * 8192 < 8388608 ∧ 2 * 8388608 < KOALA_P := by
  decide

/--
Zero-overflow soundness for our **11-bit `Limbs24` 47-point fused chord polynomial multiplication** mod `KOALA_P`!
Even for an ADVERSARIAL witness (`a_i, q_i ∈ [0..2047]`, `b_j ∈ [-2047..2047]`, `rhs_k ∈ [-2047..6141]`,
biased carries `c_k + 131072 = lo + 2048*hi` with `lo ∈ [0..2047], hi ∈ [0..255]` -> `|c_k| <= 393,215`):
max residual is strictly `< KOALA_P / 2`, lifting polynomial agreement mod `KOALA_P` to EXACT equality in `ℤ`!
-/
theorem secp_11bit_fused_chord_no_overflow :
    let maxCarry := 255 * 2048 + 2047 - 131072
    let maxRes := 24 * 2047 * 2047 + 24 * 2047 * 2047 + 32 * 2047 + 6141 + 2049 * maxCarry
    maxRes < KOALA_P / 2 ∧ 2 * maxRes < KOALA_P := by
  decide

/-- Exact 11-bit decomposition of `SECP_P` and soundness of our **7-variable fast `< SECP_P` check**! -/
theorem secp_p_11bit_decomposition :
    let secpP := 2 ^ 256 - 2 ^ 32 - 977
    let comp33 := 977 + 1024 * (2048 ^ 2)
    1071 + 2048 * 2047 + (2048 ^ 2) * 1023 + (2048 ^ 3) * (2 ^ 223 - 1) = secpP
    ∧ 2 ^ 256 - secpP = comp33
    ∧ comp33 < 2 ^ 33 := by
  decide

theorem fast_lt_secp_p_11_sound {u_lo u_hi : Nat}
    (hlo : u_lo < 2 ^ 33) (hhi : u_hi < 2 ^ 223)
    (hcheck : u_hi < 2 ^ 223 - 1 ∨ u_lo + (977 + 1024 * (2048 ^ 2)) < 2 ^ 33) :
    u_lo + 2 ^ 33 * u_hi < 2 ^ 256 - 2 ^ 32 - 977 := by
  rcases hcheck with h1 | h2
  · omega
  · omega

/-- Zero-overflow soundness for our **3-limb (`24 + 24 + 16`-bit) SHA-512 modular addition** mod `KOALA_P`!
    Carries are tightly checked via 8-row `T_u3` (`c ∈ [0..7]`), preventing `c = 127` wrap-around mod `KOALA_P = 127*2^24 + 1`! -/
theorem sha512_24bit_add_no_overflow :
    6 * (2 ^ 24 - 1) + 7 < KOALA_P ∧ (2 ^ 24 - 1) + 7 * 2 ^ 24 < KOALA_P := by
  decide

/-- Map an 8-bit byte `b ∈ [0..255]` to its base-4 sparse integer `∑_{j=0}^7 bit_j(b) * 4^j`. -/
def sp8 (b : Nat) : Nat :=
  sp4 (b % 16) + 256 * sp4 (b / 16)

/-- Exhaustive kernel-checked verification of our **zero-`lo_s` linear rotation identity** (depth-16 factored!):
    For ALL `256` bytes `b ∈ [0..255]` and ALL bit-splits `s ∈ [1..7]`:
    `sp8 (b % 2^s) + 4^s * sp8 (b / 2^s) = sp8 b`, so `sp_lo_s(b) = sp8(b) - 4^s * sp_hi_s(b)`! -/
def checkAllSp8Split : Bool :=
  allLt 16 fun hi =>
    allLt 16 fun lo =>
      let b := lo + 16 * hi
      allLt 7 fun idx =>
        let s := idx + 1
        decide (sp8 (b % (2 ^ s)) + (4 ^ s) * sp8 (b / (2 ^ s)) = sp8 b)

theorem checkAllSp8Split_true : checkAllSp8Split = true := by decide

theorem sparse8_lo_elimination_exact {b s : Nat} (hb : b < 256) (hs1 : 1 ≤ s) (hs7 : s ≤ 7) :
    sp8 (b % (2 ^ s)) + (4 ^ s) * sp8 (b / (2 ^ s)) = sp8 b := by
  have h1 := allLt_sound checkAllSp8Split_true (b / 16) (by omega)
  have h2 := allLt_sound h1 (b % 16) (by omega)
  have h3 := allLt_sound h2 (s - 1) (by omega)
  have h4 := of_decide_eq_true h3
  have hbeq : b % 16 + 16 * (b / 16) = b := by omega
  have hseq : s - 1 + 1 = s := by omega
  simpa only [hbeq, hseq] using h4

/-- Exhaustive kernel-checked verification that 2-way `sp4 x + sp4 y` has EVERY base-4 digit `≤ 2`
    (proving `T_and8` requires ONLY `3^8 = 6,561` rows!) AND `unpackMaj4 (sp4 x + sp4 y) = x &&& y`! -/
def checkAllAnd2Way : Bool :=
  allLt 16 fun x =>
    allLt 16 fun y =>
      let s := sp4 x + sp4 y
      decide (s % 4 ≤ 2 ∧ (s / 4) % 4 ≤ 2 ∧ (s / 16) % 4 ≤ 2 ∧ (s / 64) % 4 ≤ 2 ∧ unpackMaj4 s = (x &&& y))

theorem checkAllAnd2Way_true : checkAllAnd2Way = true := by decide

theorem sha_and8_sparse_exact {x y : Nat} (hx : x < 16) (hy : y < 16) :
    let s := sp4 x + sp4 y
    s % 4 ≤ 2 ∧ (s / 4) % 4 ≤ 2 ∧ (s / 16) % 4 ≤ 2 ∧ (s / 64) % 4 ≤ 2 ∧ unpackMaj4 s = (x &&& y) := by
  have h1 := allLt_sound checkAllAnd2Way_true x hx
  have h2 := allLt_sound h1 y hy
  exact of_decide_eq_true h2

/-- **Universal SHA-512 Same-Byte-Shift Rotation Pair Fusion Identity (`rust/src/gadget_sha.rs`):**
    Because `4^(8 - s) * 4^s = 4^8 = 65,536` for EVERY bit-shift `s ∈ [1..7]`, any two
    rotations `(s1, s2)` landing on the same byte-shift `q` fuse into ONE variable
    `h = sp_hi(b, s1) + sp_hi(b, s2)` with exact low-limb identity:
      `4^(8-s1) * sp_lo(b, s1) + 4^(8-s2) * sp_lo(b, s2) + 65536 * h = (4^(8-s1) + 4^(8-s2)) * sp8(b)`.
    Saves ~22,341 private witness variables across `Σ0(a)` (`h27`) and `σ0(w)` (`h17`), fitting
    the fully HVZK-blinded BIP-86 circuit inside `log_w = 19`! -/
theorem sha512_rot_pair_fusion_exact {b s1 s2 : Nat}
    (hb : b < 256) (h1a : 1 ≤ s1) (h1b : s1 ≤ 7) (h2a : 1 ≤ s2) (h2b : s2 ≤ 7) :
    (4 ^ (8 - s1)) * sp8 (b % (2 ^ s1))
      + (4 ^ (8 - s2)) * sp8 (b % (2 ^ s2))
      + 65536 * (sp8 (b / (2 ^ s1)) + sp8 (b / (2 ^ s2)))
    = (4 ^ (8 - s1) + 4 ^ (8 - s2)) * sp8 b := by
  have he1 := sparse8_lo_elimination_exact hb h1a h1b
  have he2 := sparse8_lo_elimination_exact hb h2a h2b
  have hp1 : 4 ^ (8 - s1) * 4 ^ s1 = 65536 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : s1 ≤ 8)]
  have hp2 : 4 ^ (8 - s2) * 4 ^ s2 = 65536 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : s2 ≤ 8)]
  have hmul1 : 4 ^ (8 - s1) * sp8 (b % 2 ^ s1) + 65536 * sp8 (b / 2 ^ s1) = 4 ^ (8 - s1) * sp8 b := by
    calc 4 ^ (8 - s1) * sp8 (b % 2 ^ s1) + 65536 * sp8 (b / 2 ^ s1)
        = 4 ^ (8 - s1) * sp8 (b % 2 ^ s1) + (4 ^ (8 - s1) * 4 ^ s1) * sp8 (b / 2 ^ s1) := by rw [hp1]
      _ = 4 ^ (8 - s1) * (sp8 (b % 2 ^ s1) + 4 ^ s1 * sp8 (b / 2 ^ s1)) := by
            rw [Nat.mul_assoc, ← Nat.mul_add]
      _ = 4 ^ (8 - s1) * sp8 b := by rw [he1]
  have hmul2 : 4 ^ (8 - s2) * sp8 (b % 2 ^ s2) + 65536 * sp8 (b / 2 ^ s2) = 4 ^ (8 - s2) * sp8 b := by
    calc 4 ^ (8 - s2) * sp8 (b % 2 ^ s2) + 65536 * sp8 (b / 2 ^ s2)
        = 4 ^ (8 - s2) * sp8 (b % 2 ^ s2) + (4 ^ (8 - s2) * 4 ^ s2) * sp8 (b / 2 ^ s2) := by rw [hp2]
      _ = 4 ^ (8 - s2) * (sp8 (b % 2 ^ s2) + 4 ^ s2 * sp8 (b / 2 ^ s2)) := by
            rw [Nat.mul_assoc, ← Nat.mul_add]
      _ = 4 ^ (8 - s2) * sp8 b := by rw [he2]
  rw [Nat.mul_add 65536, Nat.add_mul]
  omega

/-- Concrete specialization for `Σ0(a)` (`ROTR34 + ROTR39`, `h27 = hi2 + hi7`, multiplier `4100`). -/
theorem sha512_sigma0_h27_fusion_exact {b : Nat} (hb : b < 256) :
    4096 * sp8 (b % 4) + 4 * sp8 (b % 128) + 65536 * (sp8 (b / 4) + sp8 (b / 128)) = 4100 * sp8 b := by
  simpa using sha512_rot_pair_fusion_exact (s1 := 2) (s2 := 7) hb (by omega) (by omega) (by omega) (by omega)

/-- Concrete specialization for `σ0(w)` bytes `1..7` (`ROTR1 + SHR7`, `h17 = hi1 + hi7`, multiplier `16388`). -/
theorem sha512_lower_sigma0_h17_fusion_exact {b : Nat} (hb : b < 256) :
    16384 * sp8 (b % 2) + 4 * sp8 (b % 128) + 65536 * (sp8 (b / 2) + sp8 (b / 128)) = 16388 * sp8 b := by
  simpa using sha512_rot_pair_fusion_exact (s1 := 1) (s2 := 7) hb (by omega) (by omega) (by omega) (by omega)

end Bip32PqLean.SparseBase4
