# `bip32-pq-opt` — Ultra-Compact Zero-Knowledge Post-Quantum Bitcoin Taproot Wallet Rescue STARK

A zero-dependency Rust prover/verifier and pure Lean 4 formal verification suite for **Post-Quantum BIP-32 / BIP-86 Taproot Wallet Rescue (`m/86'/coin'/account'/change/index`)** — proving knowledge of a private BIP-32 seed and BIP-86 derivation path yielding a public 32-byte Taproot output key (plus optional **BIP-341 `sighash` spend authorization**), using a **100% hash-based zero-knowledge STARK** (SHA-256 + KoalaBear WHIR + 4-ary `LogUp-GKR` + CFS17 masked sumchecks, with no elliptic-curve cryptography in the proof system).

Directly benchmarks against [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) (RISC Zero zkVM + Metal GPU) on the exact same Full Taproot statement, exact same 72-byte public Claim v1 journal, and exact same BIP-32 / BIP-86 test vectors.

---

## Headline Verified Benchmarks (Full Taproot `m/86'/0'/0'/0/0`, True ZK + FULL PoW)

Measured on Apple Silicon (18-core M5 Pro, `--release` thin LTO, **CPU-only** vs. Metal GPU baseline; **zero external Rust crate dependencies**). Because fresh randomized ZK proofs draw independent Fiat–Shamir query indices, Octopus merged Merkle sibling counts vary by ~`±0.5 KB` per run.

| System / Profile | Soundness Model *(KoalaBear $\mathbb{F}_{p^5}$, `~136.7`-bit interactive field soundness)* | **Proof Size** | Size vs. Succinct SOTA | Size vs. Composite | **Prove Time** | **Verify Time** | **Peak RAM** |
| :--- | :--- | ---: | :---: | :---: | ---: | ---: | ---: |
| [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) *(Composite, Metal GPU)* | RISC Zero STARK | `1,797,880 B` (`1.71 MB`) | `0.12×` | `1.00×` | `49.32 s` | `100.0 ms` | `11.91 GB` |
| [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) *(Succinct, Metal GPU)* | RISC Zero STARK | `222,668 B` (`217.4 KB`) | `1.00×` | `8.07×` | `64.30 s` | `30.0 ms` | `11.93 GB` |
| **`bip32-pq-opt` (`pq100`, default)** | **100-bit PQ-QROM Johnson + union/slack (`eff=102b`, 256b SHA-256)** | **`47,358 B` (`46.25 KB`)** | **`4.70×` smaller** | **`38.0×` smaller** | **`1.19–1.50 s`** (**`43–54×` faster**) | **`8.36–9.73 ms`** (**`3.1–3.6×` faster**) | **`906 MB`** prove / **`180 MB`** verify |
| **`bip32-pq-opt` (`cl128`)** | **TRUE 128-bit end-to-end Classical ROM Johnson (`eff=130b`, 256b SHA-256)** | **`52,186 B` (`50.96 KB`)** | **`4.27×` smaller** | **`34.5×` smaller** | **`1.46–1.52 s`** (**`42–44×` faster**) | **`8.42 ms`** (**`3.6×` faster**) | **`1.00 GB`** |
| **`bip32-pq-opt` (`cap128`)** | **TRUE 128-bit end-to-end Classical ROM Capacity (`eff=130b`, 192b SHA-256)** | **`30,062 B` (`29.36 KB`)** | **`7.41×` smaller** | **`59.8×` smaller** | **`1.32–1.34 s`** (**`48–49×` faster**) | **`8.00 ms`** (**`3.7×` faster**) | **`1.13 GB`** |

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
# Generate a FULL-PoW True-ZK 100-bit PQ-QROM proof (~46 KB in ~1.2-1.5 s, 906 MB RAM):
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

# Optional: cross-verify wire format, Fiat-Shamir transcript, Gruen SC1/LogUp-GKR & full WHIR
# opening in pure zero-dependency Python 3 stdlib (~60-90 ms, no Rust code involved!):
python3 scripts/verify_wire.py \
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

### 4. Reproduce All Benchmarks, Witness-Mutation Audit, Multi-Round ZK Joint-Rank/Unlinkability, Panic-Free Fuzz, Z3 SMT & 86 Lean 4 Theorems

```bash
# Fast incremental verification loop (~12 s):
./scripts/loop.sh

# Full strict gate (release LTO + FULL PoW + 10-path BIP-86 vectors + 50+ under-constrained witness mutations
# + 3×16 L1 Fp & L2 F_p5 + SC3 WHIR ZK joint-rank + 16/32/64B even/odd-y E2E matrix + ZK unlinkability
# + 386+ panic-free fuzz cases + 14 forgery tests + 8 Z3 SMT proofs + 86 Lean 4 theorems, ~22 s):
./scripts/loop.sh --strict

# Or run the Lean 4 formal verification & axiom audit directly (< 1 s):
lake build && lake env lean Bip32PqLean/AxiomCheck.lean
```

---

## Architecture & Key Cryptographic Innovations

```mermaid
flowchart LR
    W["Private Witness<br/>(seed, BIP-86 path)<br/>+ OS-CSPRNG Blinds"] --> C["Dedicated BIP-86 Circuit<br/>40,768 R1CS + 224,473 Lookups<br/>(24 Dummy ZK Rows)"]
    C --> P["1+o(1) HVZK poly_w (2^19 F_p)<br/>16,384 Subcube Blinds (3.1%)<br/>+ CFS17 Masks + Table Mults"]
    P --> SC1["Gruen eq-Factored SC1<br/>Fp Round-0 Zero-Check (1.5 KB)"]
    P --> GKR["Gruen ZK 5-ary / 4-ary LogUp-GKR<br/>20 Cyclic Pairs + 8 Masked Layers (7.6 KB)"]
    SC1 --> SC3["CFS17 Masked Sumcheck 3<br/>Fp Round-0 Linear Dot"]
    GKR --> SC3
    SC3 --> WHIR["2-Round Streaming 2^27 WHIR (F_p5)<br/>ARMv8 FEAT_SHA256 / x86 SHA-NI Octopus<br/>4-Wide NEON Montgomery NTT (38.2 KB)"]
    WHIR --> PRF["~47.4 KB ZK Proof + claim.json<br/>(4.70x < Succinct SOTA, 906 MB RAM)"]
```

1. **Dedicated Algebraic Circuit Instead of General-Purpose zkVM (`rust/src/bip86_full_circuit.rs`, `gadget_sha.rs`, `gadget_secp256k1.rs`):**
   - **Split Sparse Base-4 SHA-512 / SHA-256 (`T_xor8`, `T_and8`, `T_maj4`)** with **zero-`lo_s` linear rotation elimination**, **fused `h27 = hi2 + hi7` (`S0`) & `h17 = hi1 + hi7` (`s0`) rotation columns** (eliminating `22,341` witness vars), role-specific message-schedule tables, compile-time constant IV/padding propagation, and **24-bit multi-operand carries** (`24 + 24 + 16` = 3 carries/add).
   - **11-bit Fused Affine Chord `secp256k1` (`T_G8` 8,192-point windowed offset table):** 33 unconditional affine chord additions per scalar multiplication with **offset cancellation** (eliminating point-at-infinity and doubling branches) and **11-bit limb arithmetic** (`24` limbs, exact non-overflow mod KoalaBear $p = 2^{31} - 2^{24} + 1$).
   - Compresses the entire Full Taproot computation into **`40,768` R1CS constraints** (including 24 block-triangular ZK rows), **`413,591` private witness vars**, and **`224,473` lookups**.

2. **Gruen `eq`-Factored Zero-Knowledge 5-ary / 4-ary `LogUp-GKR` & Small-Field Sumchecks ([ePrint 2023/1284](https://eprint.iacr.org/2023/1284), [ePrint 2024/108](https://eprint.iacr.org/2024/108), [ePrint 2024/1046](https://eprint.iacr.org/2024/1046), `rust/src/spartan_whir.rs`):**
   - Eliminates the second committed inverse polynomial `poly_hf` and second Merkle tree `tree_h`, saving **~12–16 KB** and cutting prover RAM/time.
   - Applies **Gruen's `eq`-factoring** combined with separable CFS17 masks across **both Sumcheck 1 (`deg 3 → 2`, 2 `Fp5`s/round)** and **all 8 `LogUp-GKR` layers (`deg 5 → 4` and `6 → 5`)**, saving **`88` `Fp5`s (`1,705 B`)** and ~30% of GKR/SC1 prover work (`LogUp-GKR` = **`7,634 B`**, `R1CS+Lin SC` = **`1,514 B`**).
   - Runs Round 0 of both Sumcheck 1 and Sumcheck 3 directly in the **base field $\mathbb{F}_p$** (`ePrint 2024/1046`) before promoting to $\mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 + X^2 - 1)$ (`~154.9`-bit extension with zero-scalar-multiplication reduction $X^5 \equiv 1 - X^2$ and 2-mul Frobenius-norm inversion), while skipping redundant $t = 1$ evaluations via the verifier sum relation.

3. **Structured 3.125% Subcube Blinding at `log_w = 19` + Streaming 8-Coset `2^27` Commitments ([ePrint 2024/1586](https://eprint.iacr.org/2024/1586), [ePrint 2026/391](https://eprint.iacr.org/2026/391), `rust/src/koala.rs`, `whir_pcs.rs`, `whir_opt.rs`, `sha_hw.rs`):**
   - Reclaims **`log_w = 19` (`2^19 = 524,288`)** using structured 3.125% subcube blinding inspired by $1 + o(1)$ HVZK-WHIR (`ePrint 2026/391`), validated by multi-round joint-rank verification (`1,024` distributed `16`-element pure OS-CSPRNG $\mathbb{F}_p$ subcubes = `16,384` structured blinds, fitting all `500,910` witness/table/mask slots in `2^19`!). At `log_w = 19`, WHIR unlocks a **2-round `ρ = 1/256 → 1/8192`** schedule (`2^27` = 8 cosets of `2^24`), eliminating an entire Merkle round.
   - KoalaBear $p = 2^{31} - 2^{24} + 1$ has $|\mathbb{F}_p^\times| / 2^{24} = 127$ (an odd prime) and primitive generator $g = 3$ ($\mathrm{ord}(3^{2^{24}}) = 127$). Because $\gcd(2^k, 127) = 1$ for every $k \ge 0$, squaring $x \mapsto x^2$ is a **bijection** on the 127 disjoint cosets $3^c \cdot H_{24}$ while keeping $-x$ in the exact same coset.
   - **Streaming coset-by-coset commitment + on-demand queried coset evaluation:** hashes one `2^24` coset at a time (`64 MB` for `Fp`, `320 MB` for `Fp5`) instead of materializing full `537 MB` / `1.34 GB` codewords in RAM, dropping prover Peak RSS to **`906 MB` (`0.88 GB`, `13.2×` lower than SOTA)** while evaluating queried leaves directly from `coeffs` in `< 2 ms`.
   - **4-wide ARM64 NEON SIMD Montgomery DIF NTT** (with pre-scaled Montgomery twiddles, zero conversion overhead, Lean-verified exact over all $4.5 \times 10^{18}$ pairs), **Octopus merged Merkle trees**, **tight 31-bit/155-bit bit-packing**, and **hardware `FEAT_SHA256` on Apple Silicon / `SHA-NI` on x86_64** (with portable scalar fallback).

4. **Exact Byte Breakdown (`pq100`, `47,358 B`, True ZK + FULL PoW, `> 136`-bit $\mathbb{F}_{p^5}$ field):**
   - Octopus Merged Merkle siblings: `17,448 B` (`36.8%`)
   - 31-bit / 155-bit packed leaf cosets: `15,252 B` (`32.2%`)
   - Gruen-masked ZK 5-ary / 4-ary `LogUp-GKR` (8 layers): `7,634 B` (`16.1%`)
   - Final clear polynomial (`2^8` $\mathbb{F}_{p^5}$ elems): `4,960 B` (`10.5%`)
   - Gruen-masked R1CS Zero-Check + Linear Sumcheck: `1,514 B` (`3.2%`)
   - Roots, OOD samples, PoW nonces, framing: `550 B` (`1.2%`)

---

## Security Model, Zero-Knowledge & Verification Boundaries

> **Research Prototype Disclaimer:** `bip32-pq-opt` is an unaudited research implementation of a custom STARK prover and verifier. Do not use it to custody or authorize production Bitcoin funds without an independent cryptographic and implementation audit.

### 1. True Zero-Knowledge Witness Hiding & Secret Hygiene (`rust/src/rng.rs`, `bip32.rs`, `spartan_whir.rs`, `whir_pcs.rs`, `bip86_full_circuit.rs`, `cli.rs`)
Every proof samples fresh entropy from the OS CSPRNG (`/dev/urandom` on Unix/macOS, `BCryptGenRandom` on Windows, seeded into a SHA-256 CTR-DRBG), wipes sensitive prover buffers (`seed`, derived BIP-32 keys & intermediate HMAC arrays, `cs.z`, `poly_w`, `CfsMask` on `Drop`, `logup_blind_mr`, WHIR folded polynomials, and `ZkRng` state on `Drop`) via `write_volatile` + `SeqCst` compiler fences, and blinds all four information channels:
- **R1CS evaluations `(v_a, v_b, v_c)`:** 24 block-triangular dummy R1CS constraints (`8` rows $a_k \cdot 0 = 0$, `8` rows $0 \cdot b_k = 0$, `8` rows $1 \cdot c_k = c_k$) form a full-rank linear mask on $(v_a, v_b, v_c) \in \mathbb{F}_{p^5}^3$ (rank-deficiency failure probability $< 3/p^4 < 2^{-120}$) with zero impact on real-constraint soundness.
- **Sumchecks (Gruen SC1, all 8 Gruen LogUp-GKR layers, SC3):** Every sumcheck uses **Chiesa–Forbes–Spooner (CFS17) separable masking polynomials** $R(X_0, \dots, X_{m-1}) = a_0 + \sum_{i,j} c_{i,j} X_i^j$ committed inside `poly_w` and opened via Sumcheck 3 / WHIR sparse linear batching. SC1 and all 8 `LogUp-GKR` layers compose CFS17 directly with **Gruen's `eq`-factoring** ($\sum_x \mathrm{eq}(\tau, x)(F(x) + \rho R(x))$ with $S_R(\tau) = a_0 + \sum_i (\sum_j c_{i,j})\tau_i$ and nonzero $\tau_i$), with exact hypercube-sum, `eq`-weighted sum, round-sum, and round-folding identities formally proven in Lean 4.
- **LogUp-GKR top fractions & intermediate layer claims:** 20 fresh cyclic cancelling pairs $(+m_i/(\beta - r_i),\,-m_i/(\beta - r_i))$ span all 4 top subtrees (`0↔1, 1↔2, 2↔3, 3↔0`) and all 5 bottom lanes (proven in Lean 4 to cancel identically to zero).
- **WHIR polynomial & multi-round openings (`poly_w`, `log_w = 19`):** Uses **structured 3.125% subcube blinding inspired by $1 + o(1)$ HVZK-WHIR (`ePrint 2026/391`), validated by multi-round joint-rank verification** (rather than worst-case MDS mask oracles): `poly_w` (`2^19 = 524,288` $\mathbb{F}_p$s) is partitioned into `1,024` slices of `512` $\mathbb{F}_p$s, each reserving one `16`-element pure OS-CSPRNG $\mathbb{F}_p$ subcube (`16,384` structured blinds, plus all unused tail slots randomized → `23,576` total blinds) placed via `b(c) = (j + s*(j>>3) + (s>>1)*(j>>6)) & 7`, `q(c) = ((c>>5) + s) & 3`. `verify_whir_zk_joint_rank` runs **both** Layer-1 exact Gaussian elimination over $\mathbb{F}_p$ (Round-0 orthogonal cosets + Round-0 internal folding sumchecks + Round-0 OOD + `SC3` `poly_w(r_w)` restricted to the `11,264`-dim $\mathbb{F}_p$ kernel orthogonal to `f_1`) **and** Layer-2 exact multi-round Gaussian elimination over $\mathbb{F}_{p^5}$ (Round-0 quarter-folded consistency + `SC3` `poly_w(r_w)` + all intermediate/final orthogonal cosets + all WHIR internal folding sumchecks + all OOD evaluations + `FinalPoly` across all `1,024` `f_1` blind columns) over **16 independent randomized query/challenge trials per profile**, confirming 100% full row rank across all 3 profiles and slow-CPU schedules. *(Note: the prover is not constant-time against local cache-timing side channels on shared hosts.)*

### 2. Soundness Components (Query-Round vs. Extension Field vs. QROM)
- **WHIR query-round soundness:** Every round enforces `eff_target = target_bits + ceil(log2(R)) + (1 if Johnson else 0)` (`102` bits/round for 2-round `pq100`; `130` bits/round for 2-round `cl128`; `130` bits/round for 3-round `cap128`), covering both the multi-round union bound and a $+1$-bit Johnson proximity-radius slack.
- **True `> 136`-bit (`~136.7`-bit) extension-field soundness (machine-checked in Lean 4):** Interactive challenges live in the KoalaBear quintic extension $\mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 + X^2 - 1)$ ($|\mathbb{F}_{p^5}| = p^5 \approx 2^{154.94}$, irreducibility machine-checked in `KoalaBear.lean` via Rabin's criterion and explicit Bézout certificates). Accounting for Schwartz–Zippel degrees across every interactive step (`SC1 + 8 Gruen LogUp-GKR layers + LogUp batching over 309k entries + SC3 + WHIR folding/OOD`) is machine-checked directly in Lean 4 (`koala_ext5_interactive_soundness_gt_136`, proving `> 136` bits, ~`136.7` bits; plus `koala_ext5_ood2_soundness_gt_270` proving `> 270` bits for $s = 2$ OOD samples over $\mathbb{F}_{p^5} \setminus \mathbb{F}_p$). Consequently, **all three profiles (`pq100`, `cl128`, `cap128`) exceed their stated end-to-end interactive soundness targets** with `+8.7` bits of extension-field margin above 128 bits!
- **Transcript & OOD hygiene:** Spartan, LogUp-GKR, and WHIR share a **single chained SHA-256 Fiat–Shamir transcript** that absorbs the full `WhirConfig`. Out-of-domain sample points are explicitly rejection-sampled into $\mathbb{F}_{p^5} \setminus \mathbb{F}_p$, guaranteeing $z_{\text{ood}} \notin L \subset \mathbb{F}_p$.
- **Hash tree & QROM caveats:** Standard QROM Fiat–Shamir and BHT quantum collision caveats ($\sim 85$-bit collision vs. $128$-bit Grover preimage for 256-bit SHA-256) apply as in any SHA-256 STARK. Internal 2-to-1 Davies–Meyer Merkle nodes use a nothing-up-my-sleeve domain-separated IV (`MERKLE_NODE_IV = SHA256("bip32-pq-opt:merkle-node:v1") ≠ SHA256_IV`, runtime self-checked on startup and proven in Lean 4), while leaves use padded SHA-256 with tags `0x01`/`0x02`.

### 3. Formal Verification & Automated Security Audit Scope (`86/86` Lean 4 Theorems + `8/8` Z3 SMT)
The **86 pure Lean 4 theorems** and **8 Z3 SMT bit-vector proofs** machine-check the *mathematical specifications, arithmetic bounds, algebraic identities, $\mathbb{F}_{p^5}$ irreducibility & Frobenius tables, composed $\mathbb{F}_{p^5}$ `> 136`-bit Schwartz–Zippel soundness bound, structured subcube ZK blinding invariants, Gruen `eq`-factored & standard CFS17 sumcheck exactness, and WHIR query inequalities* (zero `sorry`, zero `native_decide`, zero Mathlib). They do **not** extract, synthesize, or formally prove semantic equivalence of the Rust implementation itself — the Rust prover, circuit, and verifier (compiled with **zero warnings** under `RUSTFLAGS="-D warnings"` and no `#![allow(dead_code)]`) are validated by:
- **Independent zero-dependency Python 3 wire & crypto verifier ([`scripts/verify_wire.py`](scripts/verify_wire.py)):** independently parses `claim.json` (rejecting duplicate keys and WHIR query downgrades) and `proof.bin` byte-for-byte (canonical 31-bit KoalaBear unpacking, zero trailing bytes), replays the chained SHA-256 Fiat–Shamir transcript, and independently verifies Gruen `SC1`, all 8 Gruen `LogUp-GKR` layers (`Q_top ≠ 0` and top rational sum `= 0`), `SC3` wire/transcript replay, and the entire WHIR opening proof (OOD domain disjointness, PoW grinding, `MERKLE_NODE_IV` Octopus Merkle paths, bit-reversed coset folding, `FinalPoly` STIR checks, and the final WHIR inner product including the `R_sc3` sparse linear check); only the `40,768`-row R1CS sparse matrix evaluation `M(r_w)` remains verified by the Rust verifier.
- **Deterministic BIP-32/BIP-86 cross-checks & expanded E2E matrix:** 10 official BIP-86 reference double-and-add cross-checks plus witness-oblivious E2E `prove`/`verify` coverage across `16`, `32`, and `64`-byte seeds, `change ∈ {0, 1}`, non-zero hardened `coin'`/`account'`, max unhardened index `2^31 - 1`, and **both even and odd `P5.y` parities**.
- **50+ under-constrained witness-mutation audit:** systematically perturbs critical internal witness wires (single-wire and correlated multi-wire attacks across seed, path bytes, SHA-256, SHA-512 carries/words, `< SECP_N`, BIP-32 `mod n` quotient/limbs, `secp256k1` 11-bit limbs/chords/`< SECP_P`, even-$y$ normalization, TapTweak, final `Q`) while keeping the 72-byte public journal fixed — asserting 100% R1CS/LogUp rejection.
- **Full Layer-1 `Fp` + Layer-2 `F_{p^5}` multi-round WHIR ZK joint-rank & unlinkability audits:** exact Layer-1 $\mathbb{F}_p$ kernel Gaussian elimination AND Layer-2 multi-round $\mathbb{F}_{p^5}$ Gaussian elimination (including `SC3` `poly_w(r_w)`, all coset openings, WHIR internal sumchecks, OOD evaluations, and `FinalPoly`) across **16 independent randomized query/challenge trials per profile** (validated on both fast Apple Silicon and slow-CPU `12/25/100 M/s` x86_64 schedules) plus proof-level unlinkability assertions.
- **386+ `catch_unwind` panic-freedom fuzz cases + 14 adversarial forgery/tamper tests:** feeds `258` malformed, truncated, oversized (`256 KB` `0xFF`), `0xFFFF_FFFF`-length-prefixed, and bit-flipped `proof.bin` buffers plus `128+` malformed/oversized/integer-overflow/duplicate-key/spoofed `claim.json` inputs into the verifier and RFC-8259 parser — asserting zero panics and 100% clean rejection.

### 4. Benchmark & Comparison Caveats vs. `roasbeef/bip32-pq-zkp`
- **Fixed circuit vs. zkVM:** `bip32-pq-opt` uses a dedicated algebraic circuit fixed to the 5-component BIP-86 path (`m/86'/coin'/account'/change/index`), whereas `roasbeef/bip32-pq-zkp` executes inside the general-purpose RISC Zero zkVM (which easily supports arbitrary derivation paths or custom spending policies).
- **Hardware comparison:** Proving wall-clock speed (`1.19–1.50 s` CPU-only on an 18-core Apple M5 Pro) is compared against `roasbeef/bip32-pq-zkp`'s published Apple Silicon Metal GPU numbers; **proof size (`4.70×` smaller)** and **peak RAM (`13.2×` lower, `< 1 GB`)** are hardware-independent.
- **Public seed length:** `seed_len_bytes` (`16..=64`) is public in `claim.json` (standard BIP-39 seeds are uniformly 64 bytes).

---

## Formal Verification (`86/86` Lean 4 Theorems + `8/8` Z3 SMT)

All formal proofs live in [`Bip32PqLean/`](Bip32PqLean/) in **pure Lean 4** (zero Mathlib, `< 1 s` full check), audited by [`Bip32PqLean/AxiomCheck.lean`](Bip32PqLean/AxiomCheck.lean) to guarantee **zero `sorry`**, **zero `native_decide` (`Lean.ofReduceBool`)**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`):

| Module | What Is Machine-Checked |
| :--- | :--- |
| [`KoalaBear.lean`](Bip32PqLean/KoalaBear.lean) | `KOALA_P` 2-adicity, `w24` order `2^24`, **Rabin irreducibility certificate + explicit Bézout witnesses for $\mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 + X^2 - 1)$**, **exact verification of `FROB1`/`FROB2` Frobenius tables**, **multi-coset generator order `127` + universal squaring injectivity `∀ k`**, **universal exactness of full-`u64` ARM64 `umulh` Barrett reduction (`∀ x < 2^64`) & 4-term non-overflow**, and **universal exactness & non-overflow of 4-wide NEON Montgomery `montMul` over all $4.5 \times 10^{18}$ pairs** |
| [`LogUpGkr.lean`](Bip32PqLean/LogUpGkr.lean) | Exact equivalence of prefix/suffix `eval_frac_gate::<4>` & `eval_frac_gate::<5>` with nested rational addition, exact non-zero denominator propagation (`Q_top ≠ 0 ⇔ ∀ j, q_j ≠ 0`), and **exact cancellation & sum invariance of cyclic ZK LogUp blinding pairs** |
| [`SparseBase4.lean`](Bip32PqLean/SparseBase4.lean) | 11-bit fused `secp256k1` chord non-overflow, `SECP_P` 11-bit decomposition & `< SECP_P`, 24-bit SHA-512 & 16-bit SHA-256 carry non-overflow, zero-`lo_s` rotation elimination, **fused SHA-512 `h27` (`S0`) & `h17` (`s0`) rotation column identities**, `T_and8` exactness |
| [`FieldSecp256k1.lean`](Bip32PqLean/FieldSecp256k1.lean) & [`Bip86Spec.lean`](Bip32PqLean/Bip86Spec.lean) | `G` on `secp256k1`, modular witness soundness, chord slope uniqueness, **`< SECP_N` complement soundness, BIP-32 `mod SECP_N` scalar addition, nonzero scalar witness soundness**, 8×32 windowed offset cancellation & non-collision, Taproot even-$y$ normalization |
| [`WhirSoundness.lean`](Bip32PqLean/WhirSoundness.lean) & [`GeneratedCert.lean`](Bip32PqLean/GeneratedCert.lean) | QROM/ROM Johnson & Capacity soundness bounds, **multi-round union-bound + Johnson slack margin**, **composed $\mathbb{F}_{p^5}$ Schwartz–Zippel soundness (`> 136` bits interactive, `> 270` bits for `s = 2` OOD samples)**, Octopus merged Merkle upper bound, **`log_w = 19` structured 3.125% subcube blinding alignment, injectivity, disjointness, pairwise-distinct `f_1` folding (`∀ k_0 ∈ 4..=8`) & multi-round joint-rank capacity margins**, **Gruen `eq`-factored + standard CFS17 separable sumcheck exactness**, **`MERKLE_NODE_IV ≠ SHA256_IV`**, and auto-emitted certificates for every active WHIR schedule |

In addition, [`scripts/z3_check.py`](scripts/z3_check.py) proves **8 SMT bit-vector identities** UNSAT in `< 0.2 s` covering current circuit gadgets: SHA-512 `Ch`/`Maj`, 24-bit `T_u3` carry & `24+24+16` reconstruction, 11-bit `SECP_P` complement (`< SECP_P`) & chord carry non-overflow, `< SECP_N` complement, BIP-32 `mod SECP_N` 1-bit quotient, and fused `h27`/`h17` rotation columns.

---

## Repository Layout

```text
.
├── .github/workflows/ci.yml    # Automated Rust, CLI matrix/Python wire verifier/ZK/panic-free/tamper/JSON-spoof, Z3 SMT & Lean 4 CI
├── Bip32PqLean.lean            # Lean 4 library root
├── Bip32PqLean/                # 86 pure Lean 4 soundness & ZK invariant proofs + AxiomCheck.lean
├── rust/
│   ├── Cargo.toml              # Zero external crate dependencies
│   └── src/                    # ZK prover, verifier, RFC-8259 CLI, OS-CSPRNG, SHA/secp256k1 gadgets, WHIR PCS & optimizer
├── scripts/
│   ├── loop.sh / loop.py       # One-command incremental & strict FULL-PoW verification harness
│   ├── verify_wire.py          # Zero-dependency standalone Python 3 wire, transcript, SC1/LogUp-GKR & WHIR verifier
│   └── z3_check.py             # 8 Z3 SMT bit-vector soundness checks
├── lakefile.lean               # Pure Lean 4 project config (no Mathlib)
├── lean-toolchain              # Pinned Lean 4 toolchain
└── LICENSE                     # MIT
```

## Key References

- Laolu Osuntokun (`roasbeef`), [`bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) — Post-quantum BIP-32/BIP-86 Taproot wallet rescue benchmark & `claim.json` spec
- Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, Eylon Yogev, *"WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification"* ([ePrint 2024/1586](https://eprint.iacr.org/2024/1586))
- Alessandro Chiesa, Giacomo Fenzi, Guy Weissenberg, *"Zero-Knowledge IOPPs for Constrained Interleaved Codes"* ([ePrint 2026/391](https://eprint.iacr.org/2026/391))
- Angus Gruen, *"Some Improvements for the PIOP for ZeroCheck"* ([ePrint 2024/108](https://eprint.iacr.org/2024/108))
- Suyash Bagad, Yuval Domb, Justin Thaler, *"The Sum-Check Protocol over Fields of Small Characteristic"* ([ePrint 2024/1046](https://eprint.iacr.org/2024/1046))
- Shahar Papini & Ulrich Haböck, *"Improving logarithmic derivative lookups using GKR"* ([ePrint 2023/1284](https://eprint.iacr.org/2023/1284))
- Alessandro Chiesa, Michael A. Forbes, Nicholas Spooner, *"A Zero Knowledge Sumcheck and its Applications"* ([ePrint 2017/305](https://eprint.iacr.org/2017/305))
- Srinath Setty, *"Spartan: Efficient and general-purpose zkSNARKs without trusted setup"* ([ePrint 2019/550](https://eprint.iacr.org/2019/550))

## License

[MIT](LICENSE)
