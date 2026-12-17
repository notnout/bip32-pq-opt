# Technical Architecture & Protocol Deep Dive

This document collects the low-level cryptographic, algebraic, and implementation details behind `bip32-pq-opt`. For the high-level overview, headline benchmarks, and CLI quick start, see [`README.md`](../README.md).

---

## 1. Dedicated BIP-86 Circuit Internals

Instead of executing a general-purpose RISC-V zkVM over SHA-512, SHA-256, and `secp256k1`, `bip32-pq-opt` compiles the fixed BIP-32/BIP-86 Taproot wallet-rescue relation directly into a Rank-1 Constraint System (R1CS) plus logarithmic-derivative lookup arguments over the 31-bit KoalaBear prime field $p = 2^{31} - 2^{24} + 1 = \texttt{0x7f000001}$:

- **Circuit dimensions (`rust/src/bip86_full_circuit.rs`):** `25,959` R1CS constraints, `199,222` private witness variables, `58,545` lookup queries (`L + T = 69,297`), and `10,752` table rows (`log_w = 18`, packing `262,144` base-field elements — half the prior `log_w = 19` witness polynomial). The final BIP-32 derivation hop (`m/purpose'/coin'/account'/change/index`) trims the unused child chain code `I_R` (words 4–7) via `Sha512OutKind::FinalLeft32Bytes`, saving 24 R1CS constraints, 44 private variables, and 32 lookups.
- **Dynamic 3-Bit Packed SHA-512 and SHA-256 Virtual Bit-GKR (`rust/src/sha_bitgkr.rs`, `rust/src/bitgkr_prover.rs`):**
  - Replaces the prior 8-bit sparse-base-4 SHA lookup tables (`T_xor8`, `T_and8`, `T_maj4`) with 3-bit packed limbs (`x ∈ [0..7]`) aligned to `24 + 24 + 16` bits (SHA-512, 22 limbs/word) and `24 + 8` bits (SHA-256, 11 limbs/word), giving carry-free 1-constraint byte bridges (`lcm(3, 8) = 24`).
  - Evaluates all SHA-512 and SHA-256 compressions across any statement lane (e.g., 22 SHA-512 + 2 SHA-256 for single-UTXO BIP-86, or up to 144+ SHA-512 + multi-block batch path SHA-256 for `N = 64` batches) in a dynamic-dimension 2-layer parallel Bit-GKR protocol (`log_r` and `scb_vars` derived from schedule size and absorbed into the Fiat–Shamir `dims` frame):
    - **Sumcheck A (`2^{log_r} × 64`):** `log_r` row variables (Gruen `eq`-factored degree 3) + 6 bit-index variables (degree 4) proving all 3-way XOR (`Σ_0, Σ_1, σ_0, σ_1`), Choose (`Ch`), Majority (`Maj`), and 24-bit modular-addition RHS equations in one batched sumcheck (`11` row vars = `2^17` for single-UTXO BIP-86; scales automatically for `log_w ∈ 17..=22`).
    - **Sumcheck B (`2^{scb_vars}`):** degree-9 sumcheck over all 3-bit limbs and carries simultaneously unpacking virtual bits via exact KoalaBear Lagrange polynomials `b1(x)`, `b2(x)`, `b0(x) = x - 2·b1(x) - 4·b2(x)`, enforcing `range8(x) = ∏_{v=0}^7 (x - v) = 0`, and enforcing top-limb bit truncation (`x < 2` for SHA-512 bit 63 via `b1 = b2 = 0`, `x < 4` for SHA-256 bits 30..31 via `b2 = 0`).
  - Carries remain 3-bit (`c ∈ [0..7]`) and are checked directly inside Sumcheck B's `range8(x) = 0`, preventing mod-$p$ wrap-around (`127 · 2^24 ≡ -1 mod p`).
- **11-Bit Fused Affine Chord `secp256k1` (`rust/src/gadget_secp256k1.rs`, `rust/src/secp256k1.rs`):**
  - Performs fixed-base scalar multiplication $k \cdot G$ via `33` unconditional affine chord additions per scalar multiplication (`133` total across the full BIP-86 derivation and Taproot tweak) using an 8,192-point windowed offset table `T_G8` (32 windows × 256 entries, plus fixed random offset cancellation so no point-at-infinity or doubling edge cases arise).
  - Represents 256-bit `secp256k1` coordinates in `24` limbs of 11 bits each, proven never to overflow KoalaBear's prime modulus $p$ during fused chord slope and coordinate checks.

### 1.1 Multi-Lane Circuits, Multi-UTXO Batching & Claim v3 (`rust/src/lanes.rs`, `rust/src/bip32.rs`)

While BIP-86 single-UTXO proofs preserve the exact backwards-compatible Claim v1 (`72 B`) and Claim v2 (`112 B`) binary journals, all additional statement lanes use a unified **Claim v3** binary journal committed inside R1CS:

```text
[0..4]   version = 3 (le32)
[4..8]   flags (le32):
           0x01 = CLAIM_V3_FLAG_FULL_ZK (mutually exclusive with 0x08)
           0x02 = CLAIM_V3_FLAG_SPEND_V2 (appends 40B spend binding)
           0x04 = CLAIM_V3_FLAG_BATCH
           0x08 = CLAIM_V3_FLAG_POST_ECC_REDUCED (opt-in only; requires --allow-post-ecc-reduced)
[8..12]  lane_id (le32: 1=bip44, 2=bip49, 3=bip84, 4..7=batch-bip86/44/49/84,
                  16=leaf-scalar, 17=hardened-xpriv, 18=hardened-xpub)
[12..16] purpose (le32: 44, 49, 84, or 86)
[16..20] batch_n (le32: 1 for single-UTXO, N >= 1 for batch lanes)
[20..52] path_commitment (32B SHA-256; batch lanes use "bip32-pq-zkp:batch-path:v1")
[52..]   outputs_payload (33B compressed P5 for legacy, 32*N or 33*N for batches,
                          32B k5 for leaf-scalar, 64B k3||c3 or 65B P3||c3 for hardened)
[tail]   optional 40B spend_v2 (sighash_32 || spend_flags_le32 || expiry_height_le32)
```

- **Legacy Reused-Address Lanes (`bip44`, `bip49`, `bip84`):** Prove `seed -> compressed P5 [33 B]` (`19,871` R1CS, `179,831` priv, `44,004` lookups, `log_w = 18`), omitting Taproot `TapTweak` SHA-256 and `t·G` (`~25%` less `secp256k1` work). The verifier checks `Hash160(P5)` (zero-dependency pure-Rust/pure-Python RIPEMD-160) and the exact `P2PKH` / `P2SH-P2WPKH` / `P2WPKH` scriptPubKey in plaintext.
- **Native Multi-UTXO Same-Seed Batching (`batch-bip86`, `batch-bip44/49/84`):** Derives the master seed and hardened account `m/purpose'/coin'/account'` once, precomputes **both** change-branch parents `(P4_0, c4_0, mid_0)` and `(P4_1, c4_1, mid_1)` plus their HMAC-SHA512 `ipad`/`opad` midstates once, and boolean-muxes (`sel · (b - a) = out - a`) per leaf `change_i ∈ {0, 1}`. Each additional UTXO costs only **2 SHA-512 compressions** instead of 8, plus 1 `secp256k1` mul (legacy) or 2 muls + 1 `TapTweak` SHA-256 (Taproot). `claim.json` also records `outputs_merkle_root` over domain-separated leaves (`"bip32-pq-zkp:output-leaf:v1"` / `"bip32-pq-zkp:output-node:v1"`).
- **Opt-In Post-ECC-Disabled Reduced Lanes (`leaf-scalar`, `hardened-xpriv`, `hardened-xpub`):** Enforce `CLAIM_V3_FLAG_POST_ECC_REDUCED (0x08)` inside R1CS (`claim_v3_reduced_disjoint_from_full_zk` in Lean 4) and refuse both proving and verification unless `--allow-post-ecc-reduced` is explicitly passed. `hardened-xpriv` requires 0 `secp256k1` multiplications (`512` lookup table rows, `83,893` priv, `log_w = 17`) and `hardened-xpub` requires 1 `secp256k1` multiplication (`100,319` priv, `log_w = 17`); the verifier checks unhardened `CKDpriv`/`CKDpub` and script/Taproot derivation in plaintext.

---

## 2. Zero-Knowledge Sumcheck, LogUp-GKR, Bit-GKR & SC3-Fusion Layout

All prover secrets are committed inside a single base-field multilinear polynomial `poly_w` of size $2^{\log_w}$ over $\mathbb{F}_p$ (`log_w = 17` for reduced hardened lanes, `log_w = 18` for single-UTXO lanes, and `log_w = 19..22` for multi-UTXO batches; `rust/src/spartan_whir.rs`):

1. **Gruen `eq`-Factored CFS17 Masked Sumchecks:**
   - Applies Gruen's equality-polynomial factoring (Gruen, ePrint 2024/108) together with Chiesa–Forbes–Spooner separable masking polynomials (CFS17, ePrint 2017/305) across:
     - **SC1 (R1CS Zero-Check):** degree-2 factored sumcheck reducing all R1CS constraints (`25,959` for BIP-86) to a single evaluation claim.
     - **LogUp-GKR:** masked 5-ary/4-ary tree layers (Papini & Haböck, ePrint 2023/1284) proving all lookup queries against the lookup tables with zero auxiliary inverse-commitment tree (`tree_h`). Twenty fresh OS-CSPRNG cyclic cancelling blinding pairs `(+m/(β-r), -m/(β-r))` hide every intermediate fraction and bottom-lane evaluation while summing algebraically to zero.
     - **SHA Bit-GKR (Sumcheck A + Sumcheck B):** masked by separable CFS17 polynomials (`mask_sca`, `mask_scb`), `7` R1CS-verified $\mathbb{F}_p$ blinding rows at the top of the row domain (`Fp^7 → G` surjective across all 18 bit streams), and `128` fresh random 3-bit limbs in the `D` witness tail (`384` bits of entropy hiding `v_d` to `< 2^{-198}`).
2. **SC3-Fusion Directly into WHIR Round 0 (`rust/src/spartan_whir.rs`, `rust/src/whir_pcs.rs`):**
   - Eliminates the legacy `log_w`-round `SC3` batched linear sumcheck completely. Instead, the prover opens ONE fresh random HVZK point `v_zk = poly_w(r_zk)` and folds the entire batched dense linear claim `<M, poly_w> = target_lin` (combining R1CS, LogUp-GKR, Bit-GKR, and all CFS17 masks) directly into WHIR Round 0 via `whir_prove_chained_mixed_dense`.
   - The verifier evaluates `<lift(gamma_extra · M), eq_lo · final_coeffs>` at the end of WHIR (`whir_verify_chained_mixed_fused`) in 18-core parallel without allocating a $2^{\log_w}$-element `eq_w` vector.
3. **Structured Subcube Blinding (`log_w ∈ 17..=22`) + `K_extra` Zero-Sum `a_0` Splits:**
   - Inspired by $1 + o(1)$-overhead HVZK-WHIR (Chiesa, Fenzi & Weissenberg, ePrint 2026/391), `poly_w` reserves `1,024` structured OS-CSPRNG subcubes across the witness domain (16-element subcubes per 256-element slice at `log_w = 18`, plus all unused tail slots randomized). For `log_w = 17` and `log_w >= 20`, subcube indices are scrambled via the exact 10-bit bijection `subcubePerm10(c) = ((613*c) & 1023) ^ (((613*c) & 1023) >> 5)` (formally proven bijective in `ShaBitGkr.lean` with inverse `877 mod 1024`), preventing final-polynomial block alignment at smaller `fold_ks` while preserving `log_w = 18, 19` bit-exact.
   - `mask_sc1`'s constant term `a_0` is secret-shared across `1 + 19` odd-stride (`13`) zero-sum splits (`K_extra`), eliminating all Round-0 dense-`M` SC3-Fusion `g_r(2)` residual leakage at zero extra proof bytes.
   - Verified automatically in tests (`verify_whir_zk_joint_rank`) via 16 randomized trials per profile across all 6 profiles AND across `log_w ∈ {17, 19, 20, 21, 22}` against a **worst-case dense `M`** using exact Gaussian elimination at three layers:
     - **Layer 1 (`ker(E)`):** base-field $\mathbb{F}_p$ nullspace elimination covering Round-0 coset openings and first-4-round folding polynomials.
     - **Layer 1B (`K_extra`):** exact $\mathbb{F}_p$ row-space equality `rank_blind == rank_full` proving zero leakage on Round-0 dense-`M` `g_r(2)` rows.
     - **Layer 2 (`f_1`):** multi-round extension-field elimination across all `1,024` blind coordinates, out-of-domain samples, shifted queries, folding sumchecks, and the final clear polynomial.

---

## 3. Mixed-Field WHIR, State-Salted `SKS-FS`, Multi-Cosets & Explicit `BCHKS25` Checks

### 3.1 Mixed-Field Base-Field Decomposition (`rust/src/koala.rs`, `rust/src/whir_pcs.rs`)
Because `poly_w` has base-field coefficients in $\mathbb{F}_p$, the interactive GKR/Spartan sumchecks can run in a smaller extension field $E_{\mathrm{gkr}}$ while the WHIR polynomial commitment runs in a larger extension field $E_{\mathrm{pcs}}$ without requiring $\deg(E_{\mathrm{gkr}}) \mid \deg(E_{\mathrm{pcs}})$:
- `pq100-strict`: $E_{\mathrm{gkr}} = \mathbb{F}_{p^6} = \mathbb{F}_p[X]/(X^6 + X^3 + 1)$ (Frobenius $X^p = X^2$, zero scalar multiplications) paired with $E_{\mathrm{pcs}} = \mathbb{F}_{p^7} = \mathbb{F}_p[X]/(X^7 + X^3 + X + 1)$.
- `nist64` (and optional `nist64-224`): $E_{\mathrm{gkr}} = \mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 + X^2 - 1)$ paired with $E_{\mathrm{pcs}} = \mathbb{F}_{p^6}$.
- Legacy profiles (`pq100`, `cl128`, `cap128`): single-field $\mathbb{F}_{p^5}$.

Decomposing an $E_{\mathrm{gkr}}$ evaluation claim into $\deg(E_{\mathrm{gkr}})$ base-field inner products and folding them into $E_{\mathrm{pcs}}$ yields $O(m)$ tensor-algebra verifier checks in $E_{\mathrm{pcs}}[X]/(f_{\mathrm{gkr}}(X))$ and saves 2.1–4.9 KB compared to running the entire protocol over the larger field.

### 3.2 144-Bit State-Salted Single-Block `SKS-FS` (`rust/src/transcript.rs`)
In the Quantum Random Oracle Model (QROM), standard Fiat–Shamir challenges without sequential work are vulnerable to Grover search over cheating transcripts. For the strict post-quantum profiles (`pq100-strict`, `nist64`), each Fiat–Shamir challenge is preceded by a sequential hash chain (`SKS-FS`):
- Each chain step hashes a 55-byte preimage `(0x10 + branch) || state[0..18] || step_u32_le || y_step` (`1 + 18 + 4 + 32 = 55 B ≤ 55 B`), fitting inside a **single** FIPS 180-4 SHA-256 compression block with zero padding-block overhead.
- The 144-bit transcript state salt (`state[0..18]`) blocks auxiliary-input QROM (AI-QROM) precomputation.
- Continuous proof-of-work grinding is strictly nested *inside* the chain output `y_final` (never before the chain, which would lose ~13 bits to Variable-Time Amplitude Amplification / VTAA).
- Parallel branch count $K$ is chosen by depth model:
  - Under unbounded quantum circuit depth (`pq100-strict`), running $K = 16$ parallel branches preserves total quantum work (matching Chung–Fehr–Huang–Liao parallel compressed-oracle depth-work monotonicity) while saturating 18 CPU cores (~53 ms verify).
  - Under NIST's `MAXDEPTH = 2^64` circuit-depth cap (`nist64`), parallel branches incur a factor-$K$ depth penalty, so $K = 1$ single-chain is optimal (~88 ms single-core verify).

### 3.3 Non-Power-of-Two Multi-Coset Domains & Deduplicated Merkle Trees (`rust/src/octopus_merkle.rs`)
KoalaBear's multiplicative group has order $p - 1 = 127 \cdot 2^{24}$. The generator $W = 3$ generates $127$ disjoint cosets $3^c \cdot H_m$ ($0 \le c < 127$, $m \le 24$) that remain pairwise disjoint under every squaring/folding step $x \mapsto x^{2^k}$ (formally proven in `ZeroGapQrom.lean`).
- Strict post-quantum profiles evaluate over multi-coset domains $C \cdot H_{23} \to C' \cdot H_{20}$ (at `log_w = 18`: `64 · 2^23 → 64 · 2^20`, effective rates `1/2048 → 1/16384`), tuning Reed–Solomon rate tightly while staying within KoalaBear's `127`-coset bound.
- `OctopusMerkleTree` merges all queried leaf paths into a single deduplicated multi-query authentication set with deterministic odd-node promotion for arbitrary non-power-of-two leaf counts.

### 3.4 10-Part Explicit `BCHKS25` Theorem 1.5 Verifier Firewall (`rust/src/whir_opt.rs`, `Bip32PqLean/ZeroGapQrom.lean`)
Both Rust (`verify`) and pure Python (`scripts/verify_wire.py`) enforce the exact division-free integer inequalities from `Bip32PqLean/ZeroGapQrom.lean::checkZeroGapProtocol` before accepting any strict post-quantum proof:
1. QROM Merkle collision binding (`BHT`, `Liu–Zhandry`, `Parallel-BHT`, or NIST `MAXDEPTH = 2^64` QRAM-bounded regimes).
2. Interactive Schwartz–Zippel + $\mu$SKS-FS checks for degree-9 (Bit-GKR Sumcheck B: `sc9_t = 558` for `Fp6+Fp7`, `99` for `Fp5+Fp6`), degree-5, degree-3, and degree-2 GKR/Spartan sumchecks.
3. Dynamic LogUp denominator check (`logup_denom >= L + T` carried in `ZeroGapProtocolSpec`, e.g., `69,297` for single-UTXO BIP-86, `1,840` for `hardened-xpriv`, or `2.3M+` for `N = 64` batches, enforced directly by both Rust and Python verifiers).
4. Mixed-field batching check over $E_{\mathrm{pcs}}$.
5. HVZK subcube capacity guard (`f1_rows ≤ 960`, final-round 7/8 cap).
6. Per-round explicit `BCHKS25` Theorem 1.5 folding error bounds (Ben-Sasson, Carmon, Haböck, Kopparty & Saraf, ePrint 2025/2055).
7. Independent affine shift-combiner mutual correlated agreement (MCA) bounds.
8. Out-of-domain (OOD) collision bounds ($s \ge 2$ samples in $E_{\mathrm{pcs}} \setminus \mathbb{F}_p$).
9. Johnson-slack query + nested PoW bounds with slack factor $\frac{2m+1}{2m}$.
10. Exact `vk_sha256` content-hash binding between `claim.json` and `vk.bin`.

---

## 4. Complete Security Profile Matrix (Including Optional Truncated-Hash Variant)

| CLI Profile | Field(s) | Hash / Digest | Quantum Depth & Memory Model | Proximity Bound | Proof Size | Prove (18-core CPU) | Verify (Rust) | Cold Verify Peak RAM |
| :--- | :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| `pq100-strict` | `Fp6 + Fp7` | 256-bit SHA-256 (`K=16` `SKS-FS`) | 100-bit QROM, unbounded depth, QRAM $S \le 2^{56}$ | Explicit `BCHKS25` Thm 1.5 (Johnson) | `65,425 B` (`63.89 KB`) | `1.32–1.46 s` | `83.9–85.7 ms` | `40.7 MB` |
| `nist64` | `Fp5 + Fp6` | 256-bit SHA-256 (`K=1` `SKS-FS`) | 100-bit QROM, NIST `MAXDEPTH = 2^64`, QRAM $S \le 2^{88}$ | Explicit `BCHKS25` Thm 1.5 (Johnson) | `51,881 B` (`50.67 KB`) | `0.96–2.00 s` | `99.8–101.0 ms` | `39.3 MB` |
| `nist64-224` *(optional)* | `Fp5 + Fp6` | 224-bit truncated SHA-256 (`K=1` `SKS-FS`) | 100-bit QROM, NIST `MAXDEPTH = 2^64`, QRAM $S \le 2^{56}$ | Explicit `BCHKS25` Thm 1.5 (Johnson) | `49,105 B` (`47.95 KB`) | `1.20–1.22 s` | `100.1–101.6 ms` | `39.3 MB` |
| `pq100` | `Fp5` | 256-bit SHA-256 (PoW only) | 100-bit Grover-adjusted STIR query rounds (no `SKS-FS`) | Provable Johnson | `69,600 B` (`67.97 KB`) | `0.27–0.41 s` | `16.4–18.3 ms` | `39.2 MB` |
| `cl128` | `Fp5` | 256-bit SHA-256 (PoW only) | 128-bit Classical ROM | Provable Johnson | `48,744 B` (`47.60 KB`) | `0.34–0.37 s` | `16.1–17.2 ms` | `39.3 MB` |
| `cap128` | `Fp5` | 192-bit truncated SHA-256 (PoW only) | 128-bit Classical ROM | Conjectured Capacity | `30,568 B` (`29.85 KB`) | `0.37–0.55 s` | `15.7–18.6 ms` | `39.2 MB` |

---

## 5. Compact Verifier Key (`BPQVK004`) & Pure-Python Wire Cross-Verifier

- **Verifier Key Binary (`rust/src/vk.rs`, magic `BPQVK004`):** Strips the private witness vector `z` and lookup `HashMap` indexes from `ConstraintSystem`, canonicalizes linear combinations, interns unique KoalaBear coefficients into a `u16` constant palette, binds `(seed_len, claim_version, lane_id, purpose, batch_n)` in an 80-byte (20-word) header, serializes the dynamic `ShaBitGkrSchedule`, and packs all sections into one 4-byte-aligned `Vec<u32>` (`28.3 MB` on disk for BIP-86) authenticated by a trailing FIPS 180-4 SHA-256 digest checked via hardware SHA-256 in `~12 ms`. Loading directly into one aligned buffer eliminates the second allocation copy and drops cold CLI verify Peak Memory from `180 MB` to `39.2–40.7 MB`.
- **Independent Python Cross-Verifier (`scripts/verify_wire.py`):** Zero-dependency Python 3 stdlib implementation deserializing `proof.bin`, `claim.json`, and `vk.bin` (`BPQVK004`) across Claim v1, v2, and v3, all 11 statement lanes (`bip86`, `bip44/49/84`, `batch-*`, and opt-in `--allow-post-ecc-reduced` lanes with pure-Python RIPEMD-160 / `Hash160` / script checking), and both legacy `v7` (`Fp5`) and strict-QROM `v7` (Mixed-Field `Fp5+Fp6` / `Fp6+Fp7` + dynamic Bit-GKR + SC3-Fusion + `SKS-FS` + `BCHKS25`) proofs.

---

## 6. Lean 4 Formal Verification Details (`111/111` Theorems)

All formal proofs live in [`Bip32PqLean/`](../Bip32PqLean/) in pure Lean 4 (zero Mathlib). [`Bip32PqLean/AxiomCheck.lean`](../Bip32PqLean/AxiomCheck.lean) audits every theorem at compile time via `run_cmd collectAxioms` and via `#print axioms` to guarantee zero `sorry`, zero `native_decide` (`Lean.ofReduceBool`), zero compiler warnings (`--strict-warnings`), and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

| Lean 4 Module | Formalized Properties |
| :--- | :--- |
| [`KoalaBear.lean`](../Bip32PqLean/KoalaBear.lean) & [`Primality.lean`](../Bip32PqLean/Primality.lean) | Pratt/Pocklington primality of `KOALA_P`, `SECP_P`, and `SECP_N`; primitive root `w24` of order `2^24`; multi-coset generator order `127` + universal squaring injectivity `∀ k`; universal exactness of ARM64 `umulh` Barrett `Fp::mul` across all $4.5 \times 10^{18}$ pairs; Frobenius & Rabin irreducibility for `Fp5` (`X^5+X^2-1`) |
| [`ShaBitGkr.lean`](../Bip32PqLean/ShaBitGkr.lean) | Exactness of 3-bit Lagrange polynomials `b1(x)`, `b2(x)`, `b0(x) = x - 2·b1 - 4·b2` over `x ∈ 0..8`; unconditional `range8(x) = 0 ↔ x < 8` using `koala_p_prime`; top-limb truncation (`x < 2`, `x < 4`); exactness of arithmetic `XOR3`, `Ch`, `Maj` gates; 3-bit carry non-overflow; algebraic 1-step folding identity for SC3-Fusion; exactness of batch boolean mux (`mux_sel_exact`); bijectivity of `subcubePerm10` (`subcube_perm10_bijective`); mutual exclusivity of Claim v3 full-ZK and post-ECC-reduced flags (`claim_v3_reduced_disjoint_from_full_zk`) |
| [`ZeroGapQrom.lean`](../Bip32PqLean/ZeroGapQrom.lean) | Zero-axiom Rabin irreducibility for `Fp6` (`X^6+X^3+1`), `Fp7` (`X^7+X^3+X+1`), and `Fp8` (`X^8-3`); parallel-query CFHL depth-work monotonicity & `K`-branch `SKS-FS` identities; VTAA disproof of PoW-before-SKS; 144-bit single-block `SKS-FS` (`55 ≤ 55 B`); QROM Merkle collision regimes; complete 10-part `BCHKS25` Theorem 1.5 checker (`zeroGapProtocolSound_of_check`, supporting `log_w >= 17`, dynamic `logupDenom`, and degree-9 `sc9_t`) |
| [`TranscriptFraming.lean`](../Bip32PqLean/TranscriptFraming.lean) & [`HvzkMask.lean`](../Bip32PqLean/HvzkMask.lean) | Byte-level injectivity and pairwise domain disjointness of `absorbFrame`, `squeezePreimage` (41 B), `powPreimage` (49 B), `sksInitPreimage` (53 B), and `sksStepPreimage` (55 B); universal full-rank HVZK perfect hiding & cyclic LogUp blind cancellation |
| [`LogUpGkr.lean`](../Bip32PqLean/LogUpGkr.lean) & [`SparseBase4.lean`](../Bip32PqLean/SparseBase4.lean) | Exact equivalence of prefix/suffix `eval_frac_gate::<4>` & `eval_frac_gate::<5>` plus non-zero denominator propagation; 11-bit fused `secp256k1` chord non-overflow; 24-bit SHA-512 `T_u3` carry non-overflow; zero-`lo_s` rotation elimination; `h27`/`h17` rotation-pair fusion |
| [`FieldSecp256k1.lean`](../Bip32PqLean/FieldSecp256k1.lean) & [`Bip86Spec.lean`](../Bip32PqLean/Bip86Spec.lean) | Generator $G$ on `secp256k1`, modular witness soundness, chord slope uniqueness, 8×32 windowed offset cancellation & non-collision, Taproot even-$y$ normalization |
| [`WhirSoundness.lean`](../Bip32PqLean/WhirSoundness.lean) & [`GeneratedCert.lean`](../Bip32PqLean/GeneratedCert.lean) | Legacy QROM/ROM Johnson & Capacity soundness bounds, Octopus merged Merkle bound, and auto-generated certificates for all 6 legacy + 7 strict-QROM schedules (`log_w = 17` reduced, `log_w = 18` single-UTXO, and `log_w = 22` `N = 64` batch) |
| [`RefinementOracle.lean`](../Bip32PqLean/RefinementOracle.lean) | Compiled native Lean 4 oracle differentially cross-checked bit-for-bit against Rust (`bip32-pq-opt oracle-eval`) and pure Python across `1,822` boundary & random test vectors (`scripts/check_refinement_oracle.py`, ~25 ms) |

### Bugs Caught During Formal Verification, HVZK & Security Auditing
1. **SHA-512 24-Bit Carry Wrap-Around (`SparseBase4.lean`):** Range-checking 24-bit carries in `T_byte` (`0..255`) passed all honest test vectors, but attempting to prove `sha512_24bit_add_no_overflow` caught that `127 · 2^24 ≡ -1 mod KOALA_P`, allowing a malicious prover to forge carries. Fixed by introducing the 8-row `T_u3` (`c ∈ [0..7]`) table (later subsumed by Bit-GKR's exact degree-9 `range8(x) = 0`).
2. **Round-0 `extra_terms` `g_r(2)` HVZK Residual (`spartan_whir.rs`):** Full witness-space Gaussian elimination caught that placing `mask_sc3` in `extra_terms` without `a_0` secret-sharing left Round-0 `g_r(2)` residuals unmasked by the WHIR subcube blinds. Fixed with 19 odd-stride zero-sum `a_0` splits (`K_extra`), reaching exact `rank_blind == rank_full` (zero leakage) across all profiles at 0 extra proof bytes.
3. **`SKS-FS` Step-Count Truncation & Fixed-Width `U1024` Firewall Overflow (`transcript.rs`, `whir_opt.rs`):** Adversarial verifier review caught two parameter-validation bypasses on crafted `claim.json` inputs: (a) passing `t_eff = 2^32 + 1` bypassed `debug_assert!` in release mode and wrapped `(t_branch - 1) as u32` to `0` hash iterations; (b) fixed-width `U1024` silently truncated high bits and `(2 * bchks_m + 1) as u64` wrapped `u32` at `bchks_m = 0x8000_0000`. Replaced `U1024` with exact arbitrary-precision `BigUint`, enforced `t_branch <= 2^31`, `3 <= bchks_m <= 1024`, and strict bounds across Rust and Python verifiers, with regression tests confirming rejection.

---

## 7. Glossary

| Term | Meaning |
| :--- | :--- |
| **BCHKS25** | Ben-Sasson, Carmon, Haböck, Kopparty & Saraf (*On Proximity Gaps for Reed–Solomon Codes*, ePrint 2025/2055) — explicit-constant Reed–Solomon proximity gap bounds up to the Johnson bound. |
| **CFS17** | Chiesa, Forbes & Spooner (*A Zero Knowledge Sumcheck and its Applications*, ePrint 2017/305) — separable random masking polynomials for zero-knowledge sumchecks. |
| **CFHL** | Chung, Fehr, Huang & Liao (*On the Compressed-Oracle Technique, and Post-Quantum Security of Proofs of Sequential Work*, EUROCRYPT 2021 / ePrint 2020/1305). |
| **GKR** | Goldwasser, Kalai & Rothblum (*Delegating Computation: Interactive Proofs for Muggles*, STOC 2008) — layered sumcheck protocol used here for logarithmic-derivative lookups (LogUp-GKR). |
| **HVZK** | Honest-Verifier Zero-Knowledge — a proof reveals nothing about the private witness (seed and derivation path) to a verifier that follows the protocol. |
| **KoalaBear** | 31-bit STARK-friendly prime $p = 2^{31} - 2^{24} + 1$ with 2-adicity 24 and 127 multiplicative cosets. |
| **QRAM ($S$)** | Quantum Random Access Memory — quantum hardware memory bound (e.g., $S \le 2^{56}$ or $S \le 2^{88}$ qubits/entries) relevant to quantum Merkle collision attacks. |
| **QROM / ROM** | Quantum Random Oracle Model / classical Random Oracle Model — idealized hash-function security models where attackers make quantum superposition queries or classical queries, respectively. |
| **R1CS** | Rank-1 Constraint System — arithmetic circuit representation of the form $(A \cdot z) \circ (B \cdot z) = C \cdot z$. |
| **SKS-FS** | Sequential Key-Stretched Fiat–Shamir — inserting sequential SHA-256 hash chains before Fiat–Shamir challenges to defeat quantum Grover grinding. |
| **STIR / WHIR** | Reed–Solomon Interactive Oracle Proofs of Proximity (Arnon, Chiesa, Fenzi & Yogev, ePrint 2024/390 and 2024/1586). |
| **VTAA** | Variable-Time Amplitude Amplification — quantum attack that weakens proofs if Proof-of-Work is executed *before* rather than *inside* a sequential hash chain. |
