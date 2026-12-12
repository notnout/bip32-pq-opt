# `bip32-pq-opt` Research & Engineering Journal

A chronological lab notebook tracking hypotheses, formal proofs, empirical measurements, **disproved/rejected directions**, and next-horizon work for `bip32-pq-opt` (zero-dependency post-quantum BIP-32/BIP-86 Taproot wallet rescue STARK + pure Lean 4 verification suite).

---

## Baseline & Historical Progression

Reference target: [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) (RISC Zero zkVM + Apple Metal GPU, 72-byte Claim v1 journal):
- Composite: `1,797,880 B` (`1.71 MB`), `49.32 s` prove, `100.0 ms` verify, `11.91 GB` RAM
- Succinct: `222,668 B` (`217.4 KB`), `64.30 s` prove, `30.0 ms` verify, `11.93 GB` RAM

| Milestone / Commit | Key Architecture | `pq100` Proof | `cl128` Proof | Prove (`pq100`) | Verify | Prove / Verify RAM | Lean 4 |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `30dcc3e` | Dedicated BIP-86 circuit + 5-ary/4-ary `LogUp-GKR` + WHIR (`Fp4`, non-ZK) | `~44 KB` | `~49 KB` | `~2.1 s` | `~10 ms` | `~2.6 GB` | `52` |
| `a68b9a1` → `a3c9833` | True ZK: CFS17 masks + 20 cyclic LogUp pairs + 50% `log_w=20` blinding + RFC-8259 JSON + witness-mutation/fuzz audits | `51,109 B` | `56,000 B` | `1.70–1.93 s` | `8.06 ms` | `2.65 GB` / `180 MB` | `75` |
| `12fa82c` | Streaming 8-coset `2^27` WHIR + NEON Montgomery NTT + Gruen `eq`-factored SC1/GKR + `log_w=19` 3.125% subcube blinding | `42,357 B` | `47,349 B` | `1.37–1.67 s` | `9.16 ms` | `915 MB` / `178 MB` | `80` |
| `2eb2694` | `3×16` L1 `Fp` + L2 `Fp4` + SC3 ZK joint-rank, Lean 4 `> 105b` SZ bound, standalone `scripts/verify_wire.py` | `42,869 B` | `47,221 B` | `1.56 s` | `9.49 ms` | `915 MB` / `178 MB` | `82` |
| `9232b69` | **KoalaBear $\mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 + X^2 - 1)$**: `> 136b` SZ soundness, Rabin irreducibility + `FROB1`/`FROB2` proofs | `47,358 B` | `52,186 B` | `1.15–1.50 s` | `8.36 ms` | `906 MB` / `180 MB` | `86` |
| **Current `main`** | + In-place zero-copy Merkle leaf build (`from_nodes_in_place`) + whole-circuit `413,567`-wire structural soundness auditor + `JOURNAL.md` | `47,042–47,138 B` | `51,706 B` | `1.52–1.85 s` | `9.1–9.8 ms` | `938 MB` / `180 MB` | `86` |

---

## Things Proved (Formally Machine-Checked or Algebraically Established)

1. **KoalaBear Base Field & Multi-Coset Structure (`KoalaBear.lean`):**
   - $p = 2^{31} - 2^{24} + 1$, $p - 1 = 2^{24} \cdot 127$, primitive $2^{24}$-th root `w24`, and coset generator $g = 3$ with $\mathrm{ord}(3^{2^{24}}) = 127$.
   - Universal squaring injectivity $\forall k,\; x \mapsto x^{2^k}$ is bijective across all 127 cosets (`koala_multicoset_squaring_injective`).
   - Universal exactness of ARM64 `umulh` Barrett reduction over **all** `x < 2^64` (`koala_barrett_u64_exact`) and 4-wide NEON Montgomery multiplication over all $4.5 \times 10^{18}$ pairs (`koala_mont_mul_exact`).
2. **Breaking the ~105.7-Bit $\mathbb{F}_{p^4}$ Ceiling via KoalaBear $\mathbb{F}_{p^5}$ (`KoalaBear.lean`, `WhirSoundness.lean`):**
   - **Proved:** $f(X) = X^5 + X^2 - 1$ is irreducible over KoalaBear via Rabin's criterion ($X^{p^5} \equiv X \pmod f$ plus explicit Bézout witnesses for $\gcd(X^p - X, f) = 1$ and $\gcd(X^{p^2} - X, f) = 1$, zero axioms!).
   - **Proved:** Exactness of precomputed `FROB1`/`FROB2` matrices (2-mul Frobenius-norm inversion) and zero-scalar-mul reduction ($X^5 \equiv 1 - X^2$).
   - **Proved:** Composed interactive Schwartz–Zippel soundness across `SC1 + 8 Gruen LogUp-GKR layers + 309,674-term LogUp + SC3 + WHIR` exceeds **`136` bits (`~136.7` bits)** (`koala_ext5_interactive_soundness_gt_136`), and two-sample OOD soundness exceeds **`270` bits** (`koala_ext5_ood2_soundness_gt_270`).
   - **Empirical bonus:** Upgrading `Fp4 → Fp5` accelerated `pq100` proving (`1.56 s → 1.15–1.50 s`) and lowered Peak RSS (`915 MB → 906 MB`) because the Pareto optimizer shifted Round 0 to `k_0 = 7` (`h = 20` vs `21`).
3. **Algebraic & Whole-Circuit Structural Soundness (`SparseBase4.lean`, `FieldSecp256k1.lean`, `Bip86Spec.lean`, `LogUpGkr.lean`, `z3_check.py`, `audit_circuit_structural_soundness`):**
   - 11-bit fused `secp256k1` chord non-overflow, `< SECP_P`, `< SECP_N`, BIP-32 `(il + k) mod n`, windowed offset cancellation, Taproot even-$y$ normalization, 24-bit SHA-512 carries, fused `h27`/`h17` rotation columns, 4-ary/5-ary `LogUp-GKR` exactness & cyclic blinding cancellation, and `MERKLE_NODE_IV ≠ SHA256_IV`.
   - Automated whole-circuit structural auditor over the actual emitted `40,768` R1CS constraints + `224,473` LogUp lookups verifying **0 dangling/unconstrained real private wires**, **0 degenerate real constraints**, and **0 orphan lookup-only input wires** across all `413,567` real private wires (outside the 24 intentional ZK dummy rows, with `5,274` verified functional auxiliary lookup outputs).
4. **Gruen `eq`-Factored + Standard CFS17 Sumchecks (`WhirSoundness.lean`):**
   - Exact hypercube-sum, `eq`-weighted sum, round-sum, and round-folding transition identities for CFS17 separable sumcheck masks.

---

## Things Disproved, Rejected, or Guardrailed Against

1. **Disproved — Relying on `ePrint 2026/858` (Above-Johnson FRI via Threshold Halving) for PQ Soundness:**
   - **Why rejected:** `ePrint 2026/858` is un-peer-reviewed and exhibits ~`2×` query overhead / vacuous correlated-agreement regimes at typical STARK rates and field sizes.
   - **Policy:** All post-quantum soundness claims stay **strictly under the proven Johnson bound** ($\delta = 1 - \sqrt{\rho}$).
2. **Rejected — XORing Attacker-Influenced Journal Bytes into SHA-256's Davies–Meyer IV:**
   - **Why rejected:** Feeding attacker-influenced inputs into the IV register of raw SHA-256 compression invokes non-standard related-key / free-start assumptions not reduced to standard FIPS 180-4 SHA-256.
   - **Policy:** Keep the fixed nothing-up-my-sleeve `MERKLE_NODE_IV = SHA256("bip32-pq-opt:merkle-node:v1")` for 2-to-1 internal nodes and use **standard FIPS 180-4 padded SHA-256** everywhere domain separation or key stretching is needed.
3. **Identified — Parallel PoW Grinding Alone (`pow/2`) vs. Strict Joint-Grover QROM:**
   - Under strict query-only QROM joint-Grover search over `PoW + WHIR queries` ($p_{\mathrm{mark}} = 2^{-\mathrm{pow}} \cdot \varepsilon_{\mathrm{query}}$), Grover takes the square root of the *entire* joint predicate ($W = 2^{\mathrm{pow}/2} \cdot \varepsilon_{\mathrm{query}}^{-1/2}$). Adding Sequential Key-Stretched Fiat–Shamir (**SKS-FS**) with standard FIPS 180-4 SHA-256 (`y_{t+1} = SHA256(dom || t || y_t)`) gives $W = T_{\mathrm{seq}} \cdot 2^{\mathrm{pow}/2} \cdot \varepsilon_{\mathrm{query}}^{-1/2}$ with zero Grover speedup on $T_{\mathrm{seq}}$.
4. **Identified — Empirical Subcube Joint-Rank vs. Unconditional `ePrint 2026/391` Interleaved HVZK:**
   - `main` uses structured 3.125% subcube blinding (`log_w = 19`) verified by `3×16` randomized L1 $\mathbb{F}_p$ + L2 $\mathbb{F}_{p^5}$ + `SC3` Gaussian-elimination trials. Upgrading to 38-row interleaved `ePrint 2026/391` HVZK (`32` data rows + `r3_row` + `5` uniform mask rows `m_0..m_4` + contiguous `[0..192)` Vandermonde prefixes) eliminates empirical checks entirely and supports high-query `pq100-strict`.
5. **Disproved — KoalaBear Binomial Quintic $X^5 - c$:**
   - Since $p_{\text{Koala}} - 1 = 2^{24} \cdot 127 \equiv 2 \pmod 5$, $\gcd(5, p - 1) = 1$, so every $c \in \mathbb{F}_p$ is a 5th power and $X^5 - c$ always splits. Using the irreducible unit-coefficient trinomial $X^5 + X^2 - 1$ achieves zero scalar multiplications in reduction.
6. **Disproved — 50%-of-`poly_w` Doubling (`log_w = 20`):**
   - Doubling `poly_w` from `2^{19}` to `2^{20}` forced a 3rd WHIR Merkle round (`+8.9 KB`) and `2.65 GB` Peak RSS; streaming cosets at `log_w = 19` cut RAM by nearly `3×`.

---

## Future Frontier Work (Preserved on Local Branch `wip/frontier-sks-hvzk`)

An in-progress prototype of the next 3 frontier upgrades is preserved on local branch `wip/frontier-sks-hvzk` (not pushed, keeping `main` clean and wire-stable):
1. **Strict-QROM `SKS-FS` + `pq100-strict` profile** (standard FIPS 180-4 SHA-256 sequential stretching `T_seq = 2^{18}` on LogUp `(β, γ)` and WHIR rounds, strictly under the proven Johnson bound) + Lean 4 work theorems.
2. **Unconditional Worst-Case `ePrint 2026/391` 38-Row Interleaved HVZK-WHIR** + Lean 4 polynomial root-counting / Vandermonde full-rank & one-time-pad bijection theorems.
3. **`CompactVk` (`< 25 MB` verify Peak RSS) + 100% end-to-end `scripts/verify_wire.py --vk`** verifying the `40,768`-row R1CS + `224,473`-lookup `M(r_w)` contraction independently in pure Python.
