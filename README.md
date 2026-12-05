# `bip32-pq-opt` — Ultra-Compact Post-Quantum Bitcoin Taproot Wallet Rescue STARK

A zero-dependency Rust prover/verifier and pure Lean 4 formal verification suite for **Post-Quantum BIP-32 / BIP-86 Taproot Wallet Rescue (`m/86'/coin'/account'/change/index`)** — proving knowledge of a private BIP-32 seed and BIP-86 derivation path yielding a public 32-byte Taproot output key (plus optional **BIP-341 `sighash` spend authorization**), using a **100% hash-based STARK** (SHA-256 + KoalaBear WHIR + 4-ary `LogUp-GKR`, with no elliptic-curve cryptography in the proof system).

Directly benchmarks against [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) (RISC Zero zkVM + Metal GPU) on the exact same Full Taproot statement, exact same 72-byte public Claim v1 journal, and exact same BIP-32 / BIP-86 test vectors.

---

## Headline Verified Benchmarks (Full Taproot `m/86'/0'/0'/0/0`, FULL PoW)

Measured on Apple Silicon (18-core M5 Pro, `--release` thin LTO, **CPU-only** vs. Metal GPU baseline; **zero external Rust crate dependencies**):

| System / Profile | Cryptographic Soundness Model | **Proof Size** | Size vs. Succinct SOTA | Size vs. Composite | **Prove Time** | **Verify Time** | **Peak RAM** |
| :--- | :--- | ---: | :---: | :---: | ---: | ---: | ---: |
| [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) *(Composite, Metal GPU)* | RISC Zero STARK | `1,797,880 B` (`1.71 MB`) | `0.12×` | `1.00×` | `49.32 s` | `100.0 ms` | `11.91 GB` |
| [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) *(Succinct, Metal GPU)* | RISC Zero STARK | `222,668 B` (`217.4 KB`) | `1.00×` | `8.07×` | `64.30 s` | `30.0 ms` | `11.93 GB` |
| **`bip32-pq-opt` (`pq100`, default)** | **100-bit PQ-QROM Provable Johnson (256-bit SHA-256)** | **`44,035 B` (`43.00 KB`)** | **`5.06×` smaller** | **`40.8×` smaller** | **`1.08–1.22 s`** (**`53–60×` faster**) | **`7.31–8.30 ms`** (**`3.6–4.1×` faster**) | **`1.46 GB`** prove / **`180 MB`** verify |
| **`bip32-pq-opt` (`cl128`)** | **128-bit Classical ROM Provable Johnson (256-bit SHA-256)** | **`48,899 B` (`47.75 KB`)** | **`4.55×` smaller** | **`36.8×` smaller** | **`1.22 s`** (**`53×` faster**) | **`8.18 ms`** (**`3.7×` faster**) | **`1.46 GB`** |
| **`bip32-pq-opt` (`cap128`)** | **128-bit Classical ROM Capacity Bound (192-bit SHA-256)** | **`28,288 B` (`27.62 KB`)** | **`7.87×` smaller** | **`63.6×` smaller** | **`1.43 s`** (**`45×` faster**) | **`7.36 ms`** (**`4.1×` faster**) | **`1.46 GB`** |

> **What is proven end-to-end (every bit constrained & independently verified):**
> 1. Private `path = [86', coin', account', change, index]` satisfies the BIP-86 shape (`p0 = 86'`, `p1, p2` hardened, `p3 ∈ {0, 1}`, `p4` unhardened).
> 2. Path commitment `C = SHA256("bip32-pq-zkp:path:v1" || 5_le32 || p0..p4_le32)` matches public `journal[40..72]`.
> 3. Master key `(k0, c0) = HMAC-SHA512("Bitcoin seed", seed)` with `0 < k0 < n`.
> 4. 3 hardened + 2 unhardened BIP-32 `CKDpriv` derivations (`22` SHA-512 compressions + `2` SHA-256 compressions + `133` unconditional 11-bit `secp256k1` affine chord additions + 5 mod-$n$ scalar checks).
> 5. BIP-86 Taproot key-path tweak `P_even = normalize_even_y(P5)`, `t = TaggedHash("TapTweak", x(P_even))`, `Q = P_even + t·G`, and `x(Q)` matches public `journal[8..40]`.
> 6. *(Claim v2)* Optional **BIP-341 `sighash_digest` + `sighash_type` + `input_index`** bound directly into the 112-byte journal and Fiat-Shamir transcript (post-quantum spend authorization with **0 extra proof bytes** and **no Schnorr signature**).

---

## Quick Start & Independent Verification

### 1. Build (Zero External Crates — Pure Rust `std`)

```bash
cargo build --release --manifest-path rust/Cargo.toml
```

### 2. Prove & Independently Verify — Claim v1 (`roasbeef` Canonical Vector)

```bash
# Generate a FULL-PoW 100-bit PQ-QROM proof (44,035 B in ~1.1 s):
./rust/target/release/bip32-pq-opt prove \
  --seed 000102030405060708090a0b0c0d0e0f \
  --path "m/86'/0'/0'/0/0" \
  --profile pq100 \
  --out-proof proof.bin \
  --out-claim claim.json

# Independently verify using ONLY public proof.bin & claim.json (~8 ms, never touches seed/path!):
./rust/target/release/bip32-pq-opt verify \
  --proof proof.bin \
  --claim claim.json
```

### 3. Prove & Verify — Claim v2 (64-Byte BIP-39 Seed + BIP-341 Taproot Spend Binding)

```bash
./rust/target/release/bip32-pq-opt prove \
  --seed 5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4 \
  --path "m/86'/0'/0'/0/0" \
  --profile pq100 \
  --sighash deadbeef00112233445566778899aabbccddeeff00112233445566778899aabb \
  --sighash-type 0 \
  --input-index 0 \
  --out-proof spend.bin \
  --out-claim spend_claim.json

./rust/target/release/bip32-pq-opt verify \
  --proof spend.bin \
  --claim spend_claim.json
```

> The verifier re-checks the **Lean 4 WHIR soundness bounds** (`min_queries_exact`, digest size, domain shrinking, OOD count) on every round in `claim.json` to block parameter-downgrade attacks.

### 4. Reproduce All Benchmarks, Adversarial Forgery Tests, Z3 SMT & 52 Lean 4 Theorems

```bash
# Fast incremental verification loop (~6-8 s):
./scripts/loop.sh

# Full strict gate (release LTO + FULL PoW + 10-path BIP-86 vectors + 14 forgery tests + Z3 + 52 Lean 4 theorems, ~13 s):
./scripts/loop.sh --strict

# Or run the Lean 4 formal verification & axiom audit directly (< 1 s):
lake build && lake env lean Bip32PqLean/AxiomCheck.lean
```

---

## Architecture & Key Cryptographic Innovations

```mermaid
flowchart LR
    W["Private Witness<br/>(seed, BIP-86 path)"] --> C["Dedicated BIP-86 Circuit<br/>40,744 R1CS + 224,473 Lookups<br/>(Sparse-4 SHA + 11b secp256k1)"]
    C --> P["poly_w (2^19 F_p)<br/>Witness + Table Mults"]
    P --> SC1["Sumcheck 1<br/>R1CS Zero-Check (1.4 KB)"]
    P --> GKR["5-ary / 4-ary LogUp-GKR<br/>8 Layers, Zero tree_h (7.0 KB)"]
    SC1 --> SC3["Sumcheck 3<br/>Batched Linear Dot"]
    GKR --> SC3
    SC3 --> WHIR["Single-Poly 8-Coset 2^27 WHIR<br/>ARMv8 FEAT_SHA256 Octopus Merkle<br/>Barrett umulh + L1-Fused NTT (35.6 KB)"]
    WHIR --> PRF["44,035 B Proof + claim.json<br/>(5.06x < Succinct SOTA)"]
```

1. **Dedicated Algebraic Circuit Instead of General-Purpose zkVM (`rust/src/bip86_full_circuit.rs`, `gadget_sha.rs`, `gadget_secp256k1.rs`):**
   - **Split Sparse Base-4 SHA-512 / SHA-256 (`T_xor8`, `T_and8`, `T_maj4`)** with **zero-`lo_s` linear rotation elimination**, role-specific message-schedule tables, compile-time constant IV/padding propagation, and **24-bit multi-operand carries** (`24 + 24 + 16` = 3 carries/add).
   - **11-bit Fused Affine Chord `secp256k1` (`T_G8` 8,192-point windowed offset table):** 33 unconditional affine chord additions per scalar multiplication with **offset cancellation** (eliminating point-at-infinity and doubling branches) and **11-bit limb arithmetic** (`24` limbs, exact non-overflow mod KoalaBear `p = 2^31 - 2^24 + 1`).
   - Compresses the entire Full Taproot computation into **`40,744` R1CS constraints**, **`435,908` private witness vars**, and **`224,473` lookups** (`log_w = 19`).

2. **5-ary Bottom + Uniform 4-ary `LogUp-GKR` ([ePrint 2023/1284](https://eprint.iacr.org/2023/1284), `rust/src/spartan_whir.rs`):**
   - Completely eliminates the second committed inverse polynomial `poly_hf` and second Merkle tree `tree_h`, saving **~12–16 KB** and cutting prover RAM/time.
   - Packs `309,122` lookup/table fractions into `5`-ary buckets (`<= 2^16`), then folds via 7 uniform `4-ary` fraction-addition layers (degree-5 sumcheck, mathematically byte-optimal over binary & 8-ary!) down to 4 top fractions checked directly in the clear (`6,975 B` total).

3. **8-Coset `2^27` KoalaBear WHIR ([ePrint 2024/1586](https://eprint.iacr.org/2024/1586), `rust/src/koala.rs`, `whir_pcs.rs`, `whir_opt.rs`):**
   - KoalaBear `p = 2^31 - 2^24 + 1` has `|F_p^*| / 2^24 = 127` (an odd prime!) and primitive generator `g = 3` (`ord(3^(2^24)) = 127`). Because `gcd(2^k, 127) = 1` for every `k >= 0`, squaring `x -> x^2` is a **bijection** on the 127 disjoint cosets `3^c · H_24` while keeping `-x` in the exact same coset!
   - Unlocks smooth rate `ρ_0 = 1/256` (`2^27` domain = 8 disjoint cosets in pure 31-bit `F_p`) and `ρ_1 = 1/4096`, paired with **Octopus merged Merkle trees**, **exact division-free ARM64 `umulh` Barrett multiplication**, **L1-cache-fused 18-core DIF NTT**, **tight 31-bit/124-bit bit-packing**, and **hardware `FEAT_SHA256` (`556–698 M compressions/sec` on Apple Silicon, with automatic portable scalar fallback on x86_64)**.

4. **Exact Byte Breakdown (`pq100`, `44,035 B`, FULL PoW):**
   - Octopus Merged Merkle siblings: `18,344 B` (`41.7%`)
   - 31-bit / 124-bit packed leaf cosets: `12,896 B` (`29.3%`)
   - 5-ary / 4-ary `LogUp-GKR` (8 layers): `6,975 B` (`15.8%`)
   - Final clear polynomial (`2^8` `Fp4` elems): `3,968 B` (`9.0%`)
   - R1CS Zero-Check + Linear Sumcheck: `1,396 B` (`3.2%`)
   - Roots, OOD samples, PoW nonces, framing: `456 B` (`1.0%`)

---

## Formal Verification (`52/52` Lean 4 Theorems + Z3 SMT)

All formal proofs live in [`Bip32PqLean/`](Bip32PqLean/) in **pure Lean 4** (zero Mathlib, `< 1 s` full check), audited by [`Bip32PqLean/AxiomCheck.lean`](Bip32PqLean/AxiomCheck.lean) to guarantee **zero `sorry`**, **zero `native_decide` (`Lean.ofReduceBool`)**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`):

| Module | What Is Machine-Checked |
| :--- | :--- |
| [`KoalaBear.lean`](Bip32PqLean/KoalaBear.lean) | `KOALA_P` 2-adicity, `w24` order `2^24`, `W=3` QNR (`X^4 - 3` irreducibility), **multi-coset generator order `127` + universal squaring injectivity `∀ k`**, and **universal exactness of ARM64 `umulh` Barrett `Fp::mul` over all `4.5 × 10^18` pairs** |
| [`LogUpGkr.lean`](Bip32PqLean/LogUpGkr.lean) | Exact equivalence of prefix/suffix `eval_frac_gate::<4>` & `eval_frac_gate::<5>` with nested rational addition + exact non-zero denominator propagation (`Q_top ≠ 0 ⇔ ∀ j, q_j ≠ 0`) |
| [`SparseBase4.lean`](Bip32PqLean/SparseBase4.lean) | 11-bit fused `secp256k1` chord non-overflow, `SECP_P` 11-bit decomposition & `< SECP_P`, 24-bit SHA-512 `T_u3` carry non-overflow, zero-`lo_s` rotation elimination, `T_and8` exactness |
| [`FieldSecp256k1.lean`](Bip32PqLean/FieldSecp256k1.lean) & [`Bip86Spec.lean`](Bip32PqLean/Bip86Spec.lean) | `G` on `secp256k1`, modular witness soundness, chord slope uniqueness, 8×32 windowed offset cancellation & non-collision, Taproot even-$y$ normalization |
| [`WhirSoundness.lean`](Bip32PqLean/WhirSoundness.lean) & [`GeneratedCert.lean`](Bip32PqLean/GeneratedCert.lean) | QROM/ROM Johnson & Capacity soundness bounds, Octopus merged Merkle upper bound, and auto-emitted certificates for every active WHIR schedule |

> **Real Cryptographic Bug Caught by Lean 4 During Development:** When upgrading SHA-512 modular additions from 16-bit to 24-bit limbs, checking carries in `T_byte` (`0..255`) passed every honest test — but `SparseBase4.lean::sha512_24bit_add_no_overflow` immediately proved `2^24 - 1 + 255 * 2^24 < KOALA_P` is **FALSE** because a malicious prover could set `c = 127` (`127 * 2^24 = 2,130,706,432 ≡ -1 mod KOALA_P`!) to forge an invalid addition. Replaced with an 8-row `T_u3` carry table (`c ∈ [0..7]`) and formally proved non-overflow (`8 * 2^24 - 1 << KOALA_P`).

---

## Repository Layout

```text
.
├── .github/workflows/ci.yml    # Automated Rust, CLI tamper/downgrade, Z3 SMT & Lean 4 CI
├── Bip32PqLean.lean            # Lean 4 library root
├── Bip32PqLean/                # 52 pure Lean 4 soundness proofs + AxiomCheck.lean
├── rust/
│   ├── Cargo.toml              # Zero external crate dependencies
│   └── src/                    # Prover, verifier, CLI, SHA/secp256k1 gadgets, WHIR PCS & optimizer
├── scripts/
│   ├── loop.sh / loop.py       # One-command incremental & strict FULL-PoW verification harness
│   └── z3_check.py             # Z3 SMT bit-vector soundness checks
├── lakefile.lean               # Pure Lean 4 project config (no Mathlib)
├── lean-toolchain              # Pinned Lean 4 toolchain
└── LICENSE                     # MIT
```

## Key References

- Laolu Osuntokun (`roasbeef`), [`bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) — Post-quantum BIP-32/BIP-86 Taproot wallet rescue benchmark & `claim.json` spec
- Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, Eylon Yogev, *"WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification"* ([ePrint 2024/1586](https://eprint.iacr.org/2024/1586))
- Shahar Papini & Ulrich Haböck, *"Improving logarithmic derivative lookups using GKR"* ([ePrint 2023/1284](https://eprint.iacr.org/2023/1284))
- Srinath Setty, *"Spartan: Efficient and general-purpose zkSNARKs without trusted setup"* ([ePrint 2019/550](https://eprint.iacr.org/2019/550))

## License

[MIT](LICENSE)
