# `bip32-pq-opt` — Ultra-Compact Zero-Knowledge Post-Quantum Bitcoin Taproot Wallet Rescue STARK

A zero-dependency Rust prover/verifier and pure Lean 4 formal verification suite for **Post-Quantum BIP-32 / BIP-86 Taproot Wallet Rescue (`m/86'/coin'/account'/change/index`)** — proving knowledge of a private BIP-32 seed and BIP-86 derivation path yielding a public 32-byte Taproot output key (plus optional **BIP-341 `sighash` spend authorization**), using a **100% hash-based zero-knowledge STARK** (SHA-256 + KoalaBear WHIR + 4-ary `LogUp-GKR` + CFS17 masked sumchecks, with no elliptic-curve cryptography in the proof system).

Directly benchmarks against [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) (RISC Zero zkVM + Metal GPU) on the exact same Full Taproot statement, exact same 72-byte public Claim v1 journal, and exact same BIP-32 / BIP-86 test vectors.

---

## Headline Verified Benchmarks (Full Taproot `m/86'/0'/0'/0/0`, True ZK + FULL PoW)

Measured on Apple Silicon (18-core M5 Pro, `--release` thin LTO, **CPU-only** vs. Metal GPU baseline; **zero external Rust crate dependencies**). Because fresh randomized ZK proofs draw independent Fiat–Shamir query indices, Octopus merged Merkle sibling counts vary by ~`±0.5 KB` per run.

| System / Profile | Query-Round Soundness Model *(all over KoalaBear $\mathbb{F}_{p^4}$)* | **Proof Size** | Size vs. Succinct SOTA | Size vs. Composite | **Prove Time** | **Verify Time** | **Peak RAM** |
| :--- | :--- | ---: | :---: | :---: | ---: | ---: | ---: |
| [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) *(Composite, Metal GPU)* | RISC Zero STARK | `1,797,880 B` (`1.71 MB`) | `0.12×` | `1.00×` | `49.32 s` | `100.0 ms` | `11.91 GB` |
| [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) *(Succinct, Metal GPU)* | RISC Zero STARK | `222,668 B` (`217.4 KB`) | `1.00×` | `8.07×` | `64.30 s` | `30.0 ms` | `11.93 GB` |
| **`bip32-pq-opt` (`pq100`, default)** | **100-bit PQ-QROM Johnson + union/slack (`eff=103b`, 256b SHA-256)** | **`51,109 B` (`49.91 KB`)** | **`4.36×` smaller** | **`35.2×` smaller** | **`1.70–1.93 s`** (**`33–38×` faster**) | **`8.06–9.50 ms`** (**`3.2–3.7×` faster**) | **`2.65 GB`** prove / **`189 MB`** verify |
| **`bip32-pq-opt` (`cl128`)** | **128-bit Classical ROM Johnson + union/slack (`eff=131b`, 256b SHA-256)** | **`57,285 B` (`55.94 KB`)** | **`3.89×` smaller** | **`31.4×` smaller** | **`1.90 s`** (**`34×` faster**) | **`8.43 ms`** (**`3.6×` faster**) | **`2.65 GB`** |
| **`bip32-pq-opt` (`cap128`)** | **128-bit Classical ROM Capacity + union (`eff=130b`, 192b SHA-256)** | **`31,016 B` (`30.29 KB`)** | **`7.18×` smaller** | **`58.0×` smaller** | **`1.79 s`** (**`36×` faster**) | **`8.27 ms`** (**`3.6×` faster**) | **`2.65 GB`** |

> **What is proven end-to-end (every bit constrained & independently verified):**
> 1. Private `path = [86', coin', account', change, index]` satisfies the BIP-86 shape (`p0 = 86'`, `p1, p2` hardened, `p3 ∈ {0, 1}`, `p4` unhardened).
> 2. Path commitment `C = SHA256("bip32-pq-zkp:path:v1" || 5_le32 || p0..p4_le32)` matches public `journal[40..72]`.
> 3. Master key `(k0, c0) = HMAC-SHA512("Bitcoin seed", seed)` with `0 < k0 < n`.
> 4. 3 hardened + 2 unhardened BIP-32 `CKDpriv` derivations (`22` SHA-512 compressions + `2` SHA-256 compressions + `133` unconditional 11-bit `secp256k1` affine chord additions + 5 mod-$n$ scalar checks).
> 5. BIP-86 Taproot key-path tweak `P_even = normalize_even_y(P5)`, `t = TaggedHash("TapTweak", x(P_even))`, `Q = P_even + t·G`, and `x(Q)` matches public `journal[8..40]`.
> 6. *(Claim v2)* Optional **BIP-341 `sighash_digest` + `sighash_type` + `input_index`** bound directly into the 112-byte journal and Fiat–Shamir transcript (post-quantum spend authorization with **0 extra proof bytes** and **no Schnorr signature**).

---

## Quick Start & Independent Verification

### 1. Build (Zero External Crates — Pure Rust `std`)

```bash
cargo build --release --manifest-path rust/Cargo.toml
```

### 2. Prove & Independently Verify — Claim v1 (`roasbeef` Canonical Vector)

```bash
# Generate a FULL-PoW True-ZK 100-bit PQ-QROM proof (~50 KB in ~1.7 s):
./rust/target/release/bip32-pq-opt prove \
  --seed 000102030405060708090a0b0c0d0e0f \
  --path "m/86'/0'/0'/0/0" \
  --profile pq100 \
  --out-proof proof.bin \
  --out-claim claim.json

# Independently verify using ONLY public proof.bin & claim.json (~8-9 ms, never touches seed/path!):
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

> The verifier parses `claim.json` with a strict zero-dependency **RFC-8259 recursive-descent JSON parser** (rejecting duplicate keys, embedded-key spoofing, type mismatches, and trailing bytes) and re-checks the **Lean 4 WHIR union-bound soundness inequalities** (`min_queries_exact` with `round_soundness_margin`, digest size, domain shrinking, `final_vars ∈ 3..=8`, OOD count) on every round to block parameter-downgrade attacks.

### 4. Reproduce All Benchmarks, ZK Unlinkability, Forgery Tests, Z3 SMT & 60 Lean 4 Theorems

```bash
# Fast incremental verification loop (~13 s):
./scripts/loop.sh

# Full strict gate (release LTO + FULL PoW + 10-path BIP-86 vectors + ZK unlinkability + 14 forgery tests + Z3 + 60 Lean 4 theorems, ~18 s):
./scripts/loop.sh --strict

# Or run the Lean 4 formal verification & axiom audit directly (< 1 s):
lake build && lake env lean Bip32PqLean/AxiomCheck.lean
```

---

## Architecture & Key Cryptographic Innovations

```mermaid
flowchart LR
    W["Private Witness<br/>(seed, BIP-86 path)<br/>+ OS-CSPRNG Blinds"] --> C["Dedicated BIP-86 Circuit<br/>40,768 R1CS + 224,473 Lookups<br/>(24 Dummy ZK Rows)"]
    C --> P["ZK-Blinded poly_w (2^20 F_p)<br/>526,059 MSB-Flipped Random Blinds<br/>+ CFS17 Masks + Table Mults"]
    P --> SC1["CFS17 Masked Sumcheck 1<br/>R1CS Zero-Check (1.5 KB)"]
    P --> GKR["ZK 5-ary / 4-ary LogUp-GKR<br/>20 Cyclic Pairs + 8 Masked Layers (7.2 KB)"]
    SC1 --> SC3["CFS17 Masked Sumcheck 3<br/>Batched Linear Dot"]
    GKR --> SC3
    SC3 --> WHIR["Chained Single-Poly 8-Coset 2^27 WHIR<br/>ARMv8 FEAT_SHA256 Octopus Merkle<br/>Barrett umulh + L1-Fused NTT (42.4 KB)"]
    WHIR --> PRF["~51 KB ZK Proof + claim.json<br/>(4.36x < Succinct SOTA)"]
```

1. **Dedicated Algebraic Circuit Instead of General-Purpose zkVM (`rust/src/bip86_full_circuit.rs`, `gadget_sha.rs`, `gadget_secp256k1.rs`):**
   - **Split Sparse Base-4 SHA-512 / SHA-256 (`T_xor8`, `T_and8`, `T_maj4`)** with **zero-`lo_s` linear rotation elimination**, role-specific message-schedule tables, compile-time constant IV/padding propagation, and **24-bit multi-operand carries** (`24 + 24 + 16` = 3 carries/add).
   - **11-bit Fused Affine Chord `secp256k1` (`T_G8` 8,192-point windowed offset table):** 33 unconditional affine chord additions per scalar multiplication with **offset cancellation** (eliminating point-at-infinity and doubling branches) and **11-bit limb arithmetic** (`24` limbs, exact non-overflow mod KoalaBear $p = 2^{31} - 2^{24} + 1$).
   - Compresses the entire Full Taproot computation into **`40,768` R1CS constraints** (including 24 block-triangular ZK rows), **`435,932` private witness vars**, and **`224,473` lookups**.

2. **Zero-Knowledge 5-ary / 4-ary `LogUp-GKR` ([ePrint 2023/1284](https://eprint.iacr.org/2023/1284), `rust/src/spartan_whir.rs`):**
   - Completely eliminates the second committed inverse polynomial `poly_hf` and second Merkle tree `tree_h`, saving **~12–16 KB** and cutting prover RAM/time.
   - Packs `309,122` lookup/table fractions plus `40` cyclic cancelling random blinding entries (`20` pairs `(+m/(β-r), -m/(β-r))` spanning all 4 top subtrees and all 5 bottom lanes) into `5`-ary buckets, then folds via 7 uniform `4-ary` CFS17-masked fraction-addition layers down to 4 blinded top fractions checked in the clear (`7,223 B` total).

3. **Chained 8-Coset `2^27` KoalaBear WHIR ([ePrint 2024/1586](https://eprint.iacr.org/2024/1586), `rust/src/koala.rs`, `whir_pcs.rs`, `whir_opt.rs`):**
   - KoalaBear $p = 2^{31} - 2^{24} + 1$ has $|\mathbb{F}_p^\times| / 2^{24} = 127$ (an odd prime) and primitive generator $g = 3$ ($\operatorname{ord}(3^{2^{24}}) = 127$). Because $\gcd(2^k, 127) = 1$ for every $k \ge 0$, squaring $x \mapsto x^2$ is a **bijection** on the 127 disjoint cosets $3^c \cdot H_{24}$ while keeping $-x$ in the exact same coset.
   - Unlocks smooth rate $\rho_0 = 1/128$ (`2^27` domain = 8 disjoint cosets in pure 31-bit $\mathbb{F}_p$) and $\rho_1 = 1/4096 \to \rho_2 = 1/16384$ for `log_w = 20`, paired with **Octopus merged Merkle trees**, **exact division-free ARM64 `umulh` Barrett multiplication**, **L1-cache-fused 18-core DIF NTT**, **tight 31-bit/124-bit bit-packing**, and **hardware `FEAT_SHA256` (`556–660 M compressions/sec` on Apple Silicon, with automatic portable scalar fallback on x86_64)**.

4. **Exact Byte Breakdown (`pq100`, `51,109 B`, True ZK + FULL PoW):**
   - Octopus Merged Merkle siblings: `28,044 B` (`54.9%`)
   - 31-bit / 124-bit packed leaf cosets: `11,780 B` (`23.0%`)
   - ZK 5-ary / 4-ary `LogUp-GKR` (8 masked layers): `7,223 B` (`14.1%`)
   - Final clear polynomial (`2^7` $\mathbb{F}_{p^4}$ elems): `1,984 B` (`3.9%`)
   - CFS17-masked R1CS Zero-Check + Linear Sumcheck: `1,489 B` (`2.9%`)
   - Roots, OOD samples, PoW nonces, framing: `589 B` (`1.2%`)

---

## Security Model, Zero-Knowledge & Verification Boundaries

> **Research Prototype Disclaimer:** `bip32-pq-opt` is an unaudited research implementation of a custom STARK prover and verifier. Do not use it to custody or authorize production Bitcoin funds without an independent cryptographic and implementation audit.

### 1. True Zero-Knowledge Witness Hiding (`rust/src/rng.rs`, `spartan_whir.rs`, `bip86_full_circuit.rs`)
Every proof samples fresh entropy from the OS CSPRNG (`/dev/urandom` seeded into a SHA-256 CTR-DRBG) and blinds all four information channels:
- **R1CS evaluations `(v_a, v_b, v_c)`:** 24 block-triangular dummy R1CS constraints (`8` rows $a_k \cdot 0 = 0$, `8` rows $0 \cdot b_k = 0$, `8` rows $1 \cdot c_k = c_k$) form a full-rank linear mask on $(v_a, v_b, v_c) \in \mathbb{F}_{p^4}^3$ (rank-deficiency failure probability $< 3/p^5 < 2^{-150}$) with zero impact on real-constraint soundness.
- **Sumchecks (SC1, all 8 LogUp-GKR layers, SC3):** Every sumcheck uses **Chiesa–Forbes–Spooner (CFS17) separable masking polynomials** $R(X_0, \dots, X_{m-1}) = a_0 + \sum_{i,j} c_{i,j} X_i^j$ committed directly inside `poly_w` and opened via Sumcheck 3 / WHIR sparse linear batching.
- **LogUp-GKR top fractions & intermediate layer claims:** 20 fresh cyclic cancelling pairs $(+m_i/(\beta - r_i),\,-m_i/(\beta - r_i))$ span all 4 top subtrees (`0↔1, 1↔2, 2↔3, 3↔0`) and all 5 bottom lanes (proven in Lean 4 to cancel identically to zero).
- **WHIR polynomial & coset openings (`poly_w`, `log_w = 20`):** `526,059` independent OS-CSPRNG $\mathbb{F}_p$ blinds (`>50%` of `poly_w`) are placed across all 256 chunks (`4,096` slots/chunk) using an **MSB-flipped split** (`m < 128`: low half data / high half random; `m >= 128`: low half random / high half data). Because bit 19 (`m < 128`) remains untouched across all folding depths $K \le 14$, every Round-0 residue class (`8,192` blinds), Round-1 residue class (`512` blinds), Round-2 coset sub-polynomial (`64` independent $\mathbb{F}_{p^4}$ blinds for `final_vars = 7` vs. $q_2 \le 15$, or `32` for `final_vars = 6` vs. $q_2 \le 8$), and every `FinalPoly` entry (`>= 2,052` disjoint random $\mathbb{F}_p$s) is independently masked.

### 2. Soundness Components (Query-Round vs. Extension Field vs. QROM)
- **WHIR query-round soundness:** Every round enforces `eff_target = target_bits + ceil(log2(R)) + (1 if Johnson else 0)` (`103` bits/round for 3-round `pq100`; `131` bits/round for 3-round `cl128`; `130` bits/round for 3-round `cap128`), covering both the multi-round union bound and a $+1$-bit Johnson proximity-radius slack.
- **Extension-field ceiling (~105.7 bits):** Interactive challenges live in KoalaBear $\mathbb{F}_{p^4}$ ($|\mathbb{F}_{p^4}| = p^4 \approx 2^{123.9}$). Accounting for Schwartz–Zippel degrees across the sumchecks, degree-6 LogUp-GKR layers, and LogUp batching over `309k` entries yields **~105.7 bits of interactive field soundness** (similar to RISC Zero's BabyBear $\mathbb{F}_{p^4}$ ceiling of ~124 bits). Consequently, `pq100` achieves ~100-bit end-to-end interactive soundness, whereas `cl128` and `cap128` denote 128-bit *query-round* WHIR profiles over $\mathbb{F}_{p^4}$.
- **Transcript & OOD hygiene:** Spartan, LogUp-GKR, and WHIR share a **single chained SHA-256 Fiat–Shamir transcript** that absorbs the full `WhirConfig`. Out-of-domain sample points are explicitly rejection-sampled into $\mathbb{F}_{p^4} \setminus \mathbb{F}_p$, guaranteeing $z_{\text{ood}} \notin L \subset \mathbb{F}_p$.
- **Hash tree & QROM caveats:** Standard QROM Fiat–Shamir and BHT quantum collision caveats ($\sim 85$-bit collision vs. $128$-bit Grover preimage for 256-bit SHA-256) apply as in any SHA-256 STARK. Internal 2-to-1 Merkle nodes use domain-separated Davies–Meyer SHA-256 compression (`0x00`/`0x02` leaves vs. `0x01` internal nodes).

### 3. Formal Verification Scope (`60/60` Lean 4 Theorems + Z3 SMT)
The **60 pure Lean 4 theorems** (and 4 Z3 SMT bit-vector proofs) machine-check the *mathematical specifications, arithmetic bounds, algebraic identities, ZK blinding invariants, and WHIR query inequalities* (zero `sorry`, zero `native_decide`, zero Mathlib). They do **not** extract, synthesize, or formally prove semantic equivalence of the Rust implementation itself — the Rust prover and verifier are validated by deterministic BIP-32/BIP-86 test vectors, witness-oblivious verification, ZK unlinkability checks, and 14 adversarial forgery/tamper/downgrade/JSON-spoofing tests.

### 4. Benchmark & Comparison Caveats vs. `roasbeef/bip32-pq-zkp`
- **Fixed circuit vs. zkVM:** `bip32-pq-opt` uses a dedicated algebraic circuit fixed to the 5-component BIP-86 path (`m/86'/coin'/account'/change/index`), whereas `roasbeef/bip32-pq-zkp` executes inside the general-purpose RISC Zero zkVM (which easily supports arbitrary derivation paths or custom spending policies).
- **Hardware comparison:** Proving wall-clock speed (`1.70–1.93 s` CPU-only on an 18-core Apple M5 Pro) is compared against `roasbeef/bip32-pq-zkp`'s published Apple Silicon Metal GPU numbers; **proof size (`4.36×` smaller)** and **peak RAM (`4.5×` lower)** are hardware-independent.
- **Public seed length:** `seed_len_bytes` (`16..=64`) is public in `claim.json` (standard BIP-39 seeds are uniformly 64 bytes).

---

## Formal Verification (`60/60` Lean 4 Theorems + Z3 SMT)

All formal proofs live in [`Bip32PqLean/`](Bip32PqLean/) in **pure Lean 4** (zero Mathlib, `< 1 s` full check), audited by [`Bip32PqLean/AxiomCheck.lean`](Bip32PqLean/AxiomCheck.lean) to guarantee **zero `sorry`**, **zero `native_decide` (`Lean.ofReduceBool`)**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`):

| Module | What Is Machine-Checked |
| :--- | :--- |
| [`KoalaBear.lean`](Bip32PqLean/KoalaBear.lean) | `KOALA_P` 2-adicity, `w24` order `2^24`, `W=3` QNR ($X^4 - 3$ irreducibility), **multi-coset generator order `127` + universal squaring injectivity `∀ k`**, and **universal exactness of ARM64 `umulh` Barrett `Fp::mul` over all $4.5 \times 10^{18}$ pairs** |
| [`LogUpGkr.lean`](Bip32PqLean/LogUpGkr.lean) | Exact equivalence of prefix/suffix `eval_frac_gate::<4>` & `eval_frac_gate::<5>` with nested rational addition, exact non-zero denominator propagation (`Q_top ≠ 0 ⇔ ∀ j, q_j ≠ 0`), and **exact cancellation & sum invariance of cyclic ZK LogUp blinding pairs** |
| [`SparseBase4.lean`](Bip32PqLean/SparseBase4.lean) | 11-bit fused `secp256k1` chord non-overflow, `SECP_P` 11-bit decomposition & `< SECP_P`, 24-bit SHA-512 `T_u3` carry non-overflow, zero-`lo_s` rotation elimination, `T_and8` exactness |
| [`FieldSecp256k1.lean`](Bip32PqLean/FieldSecp256k1.lean) & [`Bip86Spec.lean`](Bip32PqLean/Bip86Spec.lean) | `G` on `secp256k1`, modular witness soundness, chord slope uniqueness, 8×32 windowed offset cancellation & non-collision, Taproot even-$y$ normalization |
| [`WhirSoundness.lean`](Bip32PqLean/WhirSoundness.lean) & [`GeneratedCert.lean`](Bip32PqLean/GeneratedCert.lean) | QROM/ROM Johnson & Capacity soundness bounds, **multi-round union-bound + Johnson slack margin**, Octopus merged Merkle upper bound, **MSB-flipped `poly_w` blinding injectivity, disjointness, and per-round capacity margins**, and auto-emitted certificates for every active WHIR schedule |

---

## Repository Layout

```text
.
├── .github/workflows/ci.yml    # Automated Rust, CLI ZK/tamper/JSON-spoofing/downgrade, Z3 SMT & Lean 4 CI
├── Bip32PqLean.lean            # Lean 4 library root
├── Bip32PqLean/                # 60 pure Lean 4 soundness & ZK invariant proofs + AxiomCheck.lean
├── rust/
│   ├── Cargo.toml              # Zero external crate dependencies
│   └── src/                    # ZK prover, verifier, RFC-8259 CLI, OS-CSPRNG, SHA/secp256k1 gadgets, WHIR PCS & optimizer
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
- Alessandro Chiesa, Michael A. Forbes, Nicholas Spooner, *"A Zero Knowledge Sumcheck and its Applications"* ([ePrint 2017/305](https://eprint.iacr.org/2017/305))
- Srinath Setty, *"Spartan: Efficient and general-purpose zkSNARKs without trusted setup"* ([ePrint 2019/550](https://eprint.iacr.org/2019/550))

## License

[MIT](LICENSE)
