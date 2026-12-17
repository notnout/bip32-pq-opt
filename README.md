# `bip32-pq-opt` — Compact Post-Quantum Bitcoin Wallet Rescue zk-STARK

A zero-dependency Rust prover/verifier and Lean 4 formal verification suite for **Post-Quantum BIP-32 Bitcoin Wallet Rescue** — covering **BIP-86 Taproot**, **Legacy Reused-Address lanes (`BIP-44` P2PKH, `BIP-49` P2SH-P2WPKH, `BIP-84` P2WPKH)**, **native same-seed multi-UTXO batching (up to 64+ outputs in one proof without recursion)**, and **opt-in post-ECC-disabled reduced lanes**. It generates a zero-knowledge Scalable Transparent Argument of Knowledge (zk-STARK) proving knowledge of a private BIP-32 seed and derivation path — plus optional **BIP-341 `sighash` spend authorization** — using **no elliptic-curve cryptography inside the proof system** (100% hash-based SHA-256 + 31-bit KoalaBear field arithmetic).

This project directly targets and benchmarks against [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) (a RISC Zero zkVM implementation running on an Apple Metal GPU) on the exact same Taproot wallet-rescue statement, the exact same 72-byte public Claim v1 journal, and the exact same BIP-32 / BIP-86 test vectors — and extends it with legacy address recovery, multi-UTXO batching, and post-ECC-disabled reduced statements informed by the Delving Bitcoin Post-Quantum Recovery Framework.

> [!WARNING]
> **Research prototype — not audited, not for production use.** The soundness and zero-knowledge of the composed protocol rest on written arguments and automated checks, not on a peer-reviewed or machine-checked security proof. Read [Limitations & Open Questions](#limitations--open-questions) before relying on any number in this README.

---

## Benchmarks (Full BIP-86 Taproot Wallet Rescue)

Measured on Apple Silicon (18-core M5 Pro, `--release` with thin LTO, **CPU-only** vs. the Metal GPU baseline; **zero external Rust crate dependencies**).

- **Baseline modes (`roasbeef/bip32-pq-zkp`):** *Composite* outputs raw unmerged RISC Zero segment proofs (faster to prove, larger on disk); *Succinct* recursively compresses those segments into a single proof (smaller on disk, slower to prove).
- **Security terminology:** **QROM** = Quantum Random Oracle Model (attackers may query SHA-256 in quantum superposition); **ROM** = classical Random Oracle Model; **HVZK** = Honest-Verifier Zero-Knowledge (proofs reveal nothing about the private seed or derivation path); **PoW** = Proof-of-Work grinding. Every `bip32-pq-opt` row below includes full HVZK, full PoW grinding, and full sequential hash-chain hardening where applicable.

| System / Profile | Security Model & Assumptions | **Proof Size** | vs. Succinct Baseline | vs. Composite Baseline | **Prove Time** | **Verify Time** | **Cold Verify Peak RAM** |
| :--- | :--- | ---: | :---: | :---: | ---: | ---: | ---: |
| [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) *(Composite — raw segment proofs, Metal GPU)* | RISC Zero STARK baseline | `1,797,880 B` (`1.71 MB`) | `0.12×` | `1.00×` | `49.32 s` | `100.0 ms` | `11.91 GB` |
| [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) *(Succinct — recursively compressed, Metal GPU)* | RISC Zero STARK baseline | `222,668 B` (`217.4 KB`) | `1.00×` | `8.07×` | `64.30 s` | `30.0 ms` | `11.93 GB` |
| **`bip32-pq-opt` (`pq100-strict`)** | **Post-quantum (100-bit QROM)**, holds against arbitrary quantum circuit depth, provable Reed–Solomon proximity bounds (Johnson bound), 256-bit SHA-256 | **`65,425 B` (`63.89 KB`)** | **`3.40×` smaller** | **`27.5×` smaller** | **`1.32–1.46 s`** (**`44–49×` faster**) | **`83.9–85.7 ms`** *(+`12.3 ms` key load)* | **`40.7 MB`** *(RSS `42.3 MB`)* |
| **`bip32-pq-opt` (`nist64`)** | **Post-quantum (100-bit QROM)**, assumes NIST `MAXDEPTH = 2^64` quantum circuit-depth limit, provable Reed–Solomon proximity bounds (Johnson bound), 256-bit SHA-256 | **`51,881 B` (`50.67 KB`)** | **`4.29×` smaller** | **`34.7×` smaller** | **`0.96–2.00 s`** (**`32–67×` faster**) | **`99.8–101.0 ms`** *(+`12.3 ms` key load)* | **`39.3 MB`** *(RSS `40.8 MB`)* |
| **`bip32-pq-opt` (`pq100`)** | **Post-quantum (100-bit QROM query rounds)**, Grover-adjusted PoW and provable Johnson bound, without sequential hash-chain Fiat–Shamir hardening, 256-bit SHA-256 | **`69,600 B` (`67.97 KB`)** | **`3.20×` smaller** | **`25.8×` smaller** | **`0.27–0.41 s`** (**`156–243×` faster**) | **`16.4–18.3 ms`** *(+`12.9 ms` key load)* | **`39.2 MB`** *(RSS `40.8 MB`)* |
| **`bip32-pq-opt` (`cl128`)** | **Classical (128-bit ROM)**, provable Reed–Solomon proximity bounds (Johnson bound), 256-bit SHA-256 | **`48,744 B` (`47.60 KB`)** | **`4.57×` smaller** | **`36.9×` smaller** | **`0.34–0.37 s`** (**`172–191×` faster**) | **`16.1–17.2 ms`** (**`1.7–1.9×` faster**) | **`39.3 MB`** *(RSS `40.9 MB`)* |
| **`bip32-pq-opt` (`cap128`)** | **Classical (128-bit ROM)**, conjectured Reed–Solomon capacity bound, 192-bit truncated SHA-256 | **`30,568 B` (`29.85 KB`)** | **`7.28×` smaller** | **`58.8×` smaller** | **`0.37–0.55 s`** (**`117–173×` faster**) | **`15.7–18.6 ms`** (**`1.6–1.9×` faster**) | **`39.2 MB`** *(RSS `40.8 MB`)* |

For exact quantum memory assumptions, field parameters, and an optional 224-bit truncated-hash CLI variant, see [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md). All sizes in KB use binary kibibytes ($1\text{ KB} = 1{,}024\text{ B}$); because zero-knowledge blinding randomizes Merkle query positions, individual proof sizes vary by roughly $\pm 0.5\text{–}1\text{ KB}$ across runs.

> **What is proven end-to-end for BIP-86 Taproot (every bit constrained and independently verified):**
> 1. Private `path = [86', coin', account', change, index]` satisfies the BIP-86 shape (`p0 = 86'`, `p1, p2` hardened, `p3 ∈ {0, 1}`, `p4` unhardened).
> 2. Path commitment `C = SHA256("bip32-pq-zkp:path:v1" || 5_le32 || p0..p4_le32)` matches public `journal[40..72]`.
> 3. Master key `(k0, c0) = HMAC-SHA512("Bitcoin seed", seed)` with `0 < k0 < n`.
> 4. Three hardened and two unhardened BIP-32 `CKDpriv` derivations (`22` SHA-512 compressions with unused final-hop child chain code trimmed, `2` SHA-256 compressions, `133` unconditional `secp256k1` elliptic-curve point additions, and 5 scalar range checks modulo the curve order $n$).
> 5. BIP-86 Taproot key-path tweak `P_even = normalize_even_y(P5)`, `t = TaggedHash("TapTweak", x(P_even))`, `Q = P_even + t·G`, and `x(Q)` matches public `journal[8..40]`.
> 6. *(Claim v2)* Optional **BIP-341 `sighash_digest`, `sighash_type`, and `input_index`** bound directly into a 112-byte public journal and the Fiat–Shamir transcript (post-quantum spend authorization with **0 extra proof bytes** and **no Schnorr signature**). Claim v1 uses the original 72-byte journal without spend binding.

---

## Recovery Lanes, Multi-UTXO Batching & Ecosystem Positioning

All new lanes use a versioned **Claim v3** binary journal and are independently verified in both Rust (`verify`) and pure Python (`scripts/verify_wire.py`) with full PoW grinding, full sequential hash-chain hardening, and full HVZK. Reproduce every row below via `./rust/target/release/bip32-pq-opt bench-lanes --full-pow`.

### 1. Legacy Reused-Address Lanes (`BIP-44` / `BIP-49` / `BIP-84`)

On-chain exposure analysis (`duncan0k/btc-exposure-index`) estimates roughly **4.48M exposed BTC** sit in reused hashed outputs (`P2PKH`, `P2SH-P2WPKH`, `P2WPKH` — ~20× more than Taproot's ~222K BTC), where the public key was already revealed on-chain and no accidental secret remains.

The `bip44`, `bip49`, and `bip84` lanes prove `seed -> compressed pubkey P5` directly for `m/{44,49,84}'/coin'/account'/change/index`, omitting the Taproot `TapTweak` SHA-256 and `t·G` multiplication (~25% less `secp256k1` circuit work: `179,831` private variables and `44,004` lookups vs. `199,222` and `58,545` for BIP-86). Both the Rust and Python verifiers check `Hash160(P5) = RIPEMD160(SHA256(P5))` and the exact `P2PKH` / `P2SH-P2WPKH` / `P2WPKH` script commitment in plaintext:

| Lane (`m/{p}'/0'/0'/0/0`) | Public Output (+ Plaintext Check) | `nist64` Size (Prove / Verify) | `pq100-strict` Size (Prove / Verify) | `cl128` Size (Prove / Verify) |
| :--- | :--- | ---: | ---: | ---: |
| `bip86` (Taproot) | `x(Q)` (`32 B`) | `52,457 B` (`1.30 s` / `98.7 ms`) | `65,265 B` (`1.13 s` / `84.7 ms`) | `49,160 B` (`0.24 s` / `15.7 ms`) |
| `bip44` (`P2PKH`) | `P5` (`33 B`) + `Hash160` + P2PKH script | `51,945 B` (`1.75 s` / `99.8 ms`) | `64,657 B` (`0.94 s` / `81.4 ms`) | `48,008 B` (`0.27 s` / `14.1 ms`) |
| `bip49` (`P2SH-P2WPKH`) | `P5` (`33 B`) + nested witness script hash | `52,457 B` (`1.64 s` / `100.8 ms`) | `65,585 B` (`1.02 s` / `84.1 ms`) | `48,552 B` (`0.30 s` / `14.5 ms`) |
| `bip84` (`P2WPKH`) | `P5` (`33 B`) + `Hash160` + P2WPKH script | `52,361 B` (`0.93 s` / `103.8 ms`) | `65,009 B` (`1.15 s` / `81.8 ms`) | `48,584 B` (`0.50 s` / `15.0 ms`) |

### 2. Native Multi-UTXO Same-Seed Batching (No Recursion)

Instead of generating one STARK per UTXO or paying recursive proof overhead, `batch-bip86` and `batch-bip44/49/84` prove **`N` UTXOs derived from the same BIP-32 seed and hardened account** (`m/purpose'/coin'/account'`, supporting arbitrary mixed external `change = 0` and internal `change = 1` leaves) inside a **single WHIR proof**. Precomputing both `change = 0` and `change = 1` HMAC-SHA512 midstates once per account cuts each additional UTXO to **2 SHA-512 compressions**, driving amortized post-quantum proof size down to **`1.12–1.26 KB` per UTXO** (`1,149–1,286 B/UTXO`) at `N = 64`:

| Batch Lane (`N` Mixed-Change UTXOs) | Witness `log_w` | `nist64` Total (**Per UTXO**) | `nist64` Prove / Verify | `pq100-strict` Total (**Per UTXO**) | `pq100-strict` Prove / Verify | `cl128` Total (**Per UTXO**) |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: |
| `batch-bip86` (`N = 1`) | `19` | `57,649 B` (`56.30 KB`) | `2.43 s` / `143.6 ms` | `73,256 B` (`71.54 KB`) | `1.81 s` / `90.5 ms` | `55,332 B` (`54.04 KB`) |
| `batch-bip86` (`N = 4`) | `19` | `58,577 B` (**`14.30 KB/UTXO`**) | `2.02 s` / `160.5 ms` | `73,936 B` (**`18.05 KB/UTXO`**) | `1.81 s` / `109.3 ms` | `55,844 B` (**`13.63 KB/UTXO`**) |
| `batch-bip86` (`N = 16`) | `20` | `66,632 B` (**`4.07 KB/UTXO`**) | `3.20 s` / `277.1 ms` | `85,237 B` (**`5.20 KB/UTXO`**) | `3.22 s` / `194.4 ms` | `62,849 B` (**`3.84 KB/UTXO`**) |
| `batch-bip86` (`N = 32`) | `21` | `73,773 B` (**`2.25 KB/UTXO`**) | `6.42 s` / `365.2 ms` | `93,871 B` (**`2.86 KB/UTXO`**) | `5.45 s` / `331.5 ms` | `70,704 B` (**`2.16 KB/UTXO`**) |
| `batch-bip86` (`N = 64`) | `22` | **`82,305 B` (`1.26 KB/UTXO`)** | `6.60 s` / `473.1 ms` | **`111,168 B` (`1.70 KB/UTXO`)** | `6.32 s` / `527.0 ms` | **`82,077 B` (`1.25 KB/UTXO`)** |
| `batch-bip84` (`N = 1`) | `18` | `52,561 B` (`51.33 KB`) | `1.43 s` / `105.4 ms` | `65,128 B` (`63.60 KB`) | `1.10 s` / `95.8 ms` | `48,240 B` (`47.11 KB`) |
| `batch-bip84` (`N = 4`) | `19` | `57,271 B` (**`13.98 KB/UTXO`**) | `2.98 s` / `147.7 ms` | `73,270 B` (**`17.89 KB/UTXO`**) | `2.01 s` / `97.2 ms` | `55,466 B` (**`13.54 KB/UTXO`**) |
| `batch-bip84` (`N = 16`) | `20` | `65,766 B` (**`4.01 KB/UTXO`**) | `3.31 s` / `227.8 ms` | `84,590 B` (**`5.16 KB/UTXO`**) | `3.52 s` / `149.6 ms` | `62,527 B` (**`3.82 KB/UTXO`**) |
| `batch-bip84` (`N = 32`) | `21` | `71,741 B` (**`2.19 KB/UTXO`**) | `4.73 s` / `315.4 ms` | `92,321 B` (**`2.82 KB/UTXO`**) | `4.84 s` / `254.0 ms` | `68,544 B` (**`2.09 KB/UTXO`**) |
| `batch-bip84` (`N = 64`) | `21` | **`73,517 B` (`1.12 KB/UTXO`)** | `5.61 s` / `377.4 ms` | **`94,447 B` (`1.44 KB/UTXO`)** | `4.94 s` / `335.3 ms` | **`70,000 B` (`1.07 KB/UTXO`)** |

### 3. Opt-In Post-ECC-Disabled Reduced Lanes

> **SAFETY WARNING — Post-ECC-Disabled Only:** Reduced lanes (`leaf-scalar`, `hardened-xpriv`, `hardened-xpub`) reveal elliptic-curve key material in the public claim (`k5`, `(k3, c3)`, or `(P3, c3)`). They are **ONLY safe after Bitcoin has disabled legacy ECDSA/Schnorr spending on-chain** (and the hardened-account lanes also link sibling addresses under the same account). All reduced proofs are domain-separated with Claim v3 flag bit `0x08` enforced inside R1CS and are **refused by default** on both `prove` and `verify` (Rust and Python) unless `--allow-post-ecc-reduced` is explicitly passed.

| Reduced Lane (All Prove Full Root `seed -> ...`) | EC Muls in Circuit | `nist64` Size (Prove / Verify) | `pq100-strict` Size (Prove / Verify) | `cl128` Size (Prove / Verify) | Reference Baseline |
| :--- | :---: | ---: | ---: | ---: | :--- |
| `leaf-scalar` (`seed -> k5`, no sibling linking) | `2` (`log_w=18`) | `51,580 B` (`0.99 s` / `109.4 ms`) | `64,212 B` (`1.13 s` / `83.3 ms`) | `47,931 B` (`0.35 s` / `13.8 ms`) | Verifier checks `k5·G` + TapTweak in plaintext |
| `hardened-xpub` (`seed -> P3, c3` at `m/p'/c'/a'`) | `1` (`log_w=17`) | `46,505 B` (`0.84 s` / `112.6 ms`) | `58,321 B` (`0.73 s` / `69.7 ms`) | `43,876 B` (`0.18 s` / `10.9 ms`) | `roasbeef` 1-hop `hardened-xpub`: `222,668 B` (`17.29 s` Metal GPU) |
| `hardened-xpriv` (`seed -> k3, c3` at `m/p'/c'/a'`) | `0` (`log_w=17`) | `43,207 B` (`1.22 s` / `99.7 ms`) | `55,406 B` (`0.98 s` / `51.5 ms`) | `41,282 B` (`0.23 s` / `4.0 ms`) *(23.9 KB `cap128`)* | `roasbeef` 1-hop `hardened-xpriv`: `222,668 B` (`2.84 s`); `voleith-minikey` 1-hop non-EC: `25–53 KiB` |

### 4. Ecosystem Comparison (Bitcoin Post-Quantum Recovery Landscape)

| Approach / Project | Proof System | Typical Size (1 UTXO) | Scaling to 64 UTXOs | Witness Privacy & Interactivity | Best-Fit Recovery Niche |
| :--- | :--- | ---: | :--- | :--- | :--- |
| **`bip32-pq-opt`** *(this repo)* | Dedicated R1CS + Bit-GKR + WHIR STARK | **`50.7–63.9 KB`** full BIP-86/84; **`42.2 KB`** 4-hop `hardened-xpriv` | **Polylogarithmic:** `73.5–82.3 KB` total (**`1.12–1.26 KB/UTXO`**) | Full zero-knowledge, non-interactive (single-block spend) | Era 1 essential-secret recovery without witness disclosure; reused legacy addresses (`4.48M BTC`); multi-UTXO sweeps; DropKick aggregator anti-DoS witness filtering |
| [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) | RISC Zero general-purpose zkVM | `217.4 KB` Succinct (`1.71 MB` Composite) | Recursive aggregation (`~217 KB` per merged proof; GPU-heavy) | Full zero-knowledge, non-interactive | General-purpose zkVM reference specification & canonical Claim v1/v2 benchmark |
| [`BlockstreamResearch/voleith-minikey`](https://github.com/BlockstreamResearch/voleith-minikey) | VOLE-in-the-Head (FAEST-style) | `25–53 KiB` (1-hop non-EC BIP-32 / single-hash P2PKH) | **Linear** in circuit gates (heavy blowup on `secp256k1` scalar muls and multi-hop batches) | Full zero-knowledge, non-interactive | Smallest proofs for pure single-hash preimage / 1-hop non-EC statements (no `secp256k1` inside circuit) |
| **Commit / Reveal** (`DropKick`, `SHRINC-ray`) | Hash commitment + delayed witness reveal | **`< 1 KB`** on-chain | Linear (`< 1 KB/UTXO`) | **Reveals witness/key material on-chain**; requires interactive multi-block commit-to-reveal delay | Single-use outputs that still hold an unrevealed accidental secret (e.g., unspent Taproot script-tree or single-use `Hash160` preimage) once ECC is disabled |

---

## Limitations & Open Questions

The results above are strong for a prototype, but several aspects are weaker than the headline numbers suggest:

1. **The Lean 4 proofs do not prove the protocol secure.** The `111` theorems machine-check *building blocks*: primality and field irreducibility, gadget arithmetic (no overflow, range and rotation soundness), transcript byte framing, and that each profile's parameters satisfy the published Reed–Solomon proximity and WHIR query bounds. They do **not** prove that the composed R1CS + LogUp-GKR + Bit-GKR + WHIR protocol is sound or zero-knowledge, and they do **not** prove the Rust implementation correct. The 3-way Lean ↔ Rust ↔ Python oracle is differential testing over `1,822` vectors, not refinement proof.
2. **Zero-knowledge is checked empirically, not proven.** The masking scheme (subcube blinding, cyclic lookup blinds, zero-sum splits) is custom. It is validated by randomized Gaussian-elimination rank audits, which have already caught one real leak (see [Formal Verification](#formal-verification-111111-lean-4-theorems--z3-smt--3-way-differential-testing)). A written HVZK proof does not exist yet.
3. **Post-quantum profiles rely on our own security arguments.** Fiat–Shamir security in the Quantum Random Oracle Model is subtle. The `pq100-strict` (unbounded-depth) and `nist64` (NIST `MAXDEPTH = 2^64`) claims, and in particular the sequential hash-chain Fiat–Shamir hardening that shrinks proofs under depth-bounded quantum adversaries, have not been independently reviewed. Treat them as conjectural until they are.
4. **The baseline comparison is not like-for-like.** [`roasbeef/bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) is an unoptimized general-purpose zkVM prototype; a dedicated circuit beating a zkVM by `~4×` in size is expected. Hardware (18-core CPU vs. Metal GPU) and security parameters are not matched bit-for-bit. A fair state-of-the-art comparison would need dedicated SHA-512 / `secp256k1` circuits on Plonky3, Binius, Stwo, or Expander, which has not been done.
5. **Verification is far heavier than a signature.** A single-UTXO proof takes `~85–100 ms` to verify (post-quantum profiles) and needs a `~28 MB` precomputed verifier key — roughly three orders of magnitude more than a Schnorr check. A 64-UTXO batch takes `~470–530 ms` (`~7–8 ms` per UTXO). Each lane and each batch size `N` is a different circuit with its own verifier key, so a consensus deployment would have to fix a small set of supported shapes.
6. **Batching only helps one owner.** The `~1.1–1.3 KB/UTXO` figure applies only when all `N` outputs derive from the same seed and hardened account. Unrelated users cannot share a proof without recursion or aggregation, which this repo does not implement.
7. **Reduced lanes are not a clear win.** `hardened-xpriv` / `hardened-xpub` (`41–58 KB`) prove three hardened hops from the seed, but are in the same size range as `voleith-minikey`'s single-hop proofs (`25–53 KiB`), and they reveal key material that is only safe after ECC spending is disabled.
8. **Everything is hand-rolled and unaudited.** Zero external dependencies means custom SHA-2, RIPEMD-160, field arithmetic, Merkle trees, transcript, and RNG. This aids reproducibility but enlarges the attack surface; no third-party audit has been performed.
9. **Recovery coverage is inherently partial.** Proofs require the original BIP-32 seed (an essential secret). Coins from non-BIP-32 wallets, imported raw keys, or pre-2012 P2PK outputs cannot be recovered this way, and outputs below a leaked account `xpub` are protected only by the hardened hops above it.

---

## Quick Start & Independent Verification

### 1. Build (Zero External Crates — Pure Rust `std`)

```bash
cargo build --release --manifest-path rust/Cargo.toml
```

### 2. Prove & Independently Verify — Claim v1 with a Precomputed Verifier Key (`vk.bin`)

```bash
# Optional: precompute a compact verifier key (`vk.bin`, 28.3 MB, SHA-256 authenticated):
./rust/target/release/bip32-pq-opt vk-export --seed-len 16 --claim-version 1 --out-vk vk_s16_v1.bin

# Generate a post-quantum proof (for example, `nist64` at ~50.7 KB or `pq100-strict` at ~63.9 KB):
./rust/target/release/bip32-pq-opt prove \
  --seed 000102030405060708090a0b0c0d0e0f \
  --path "m/86'/0'/0'/0/0" \
  --profile nist64 \
  --out-proof proof.bin \
  --out-claim claim.json

# Independently verify in Rust (~39-41 MB peak RAM, ~12 ms key load; never reads the seed or path):
./rust/target/release/bip32-pq-opt verify \
  --proof proof.bin \
  --claim claim.json \
  --vk vk_s16_v1.bin

# Or cross-verify independently using only the Python 3 standard library:
python3 scripts/verify_wire.py \
  --proof proof.bin \
  --claim claim.json \
  --vk vk_s16_v1.bin
```

### 3. Prove & Verify — Claim v2 (64-Byte BIP-39 Seed + BIP-341 Taproot Spend Binding)

```bash
./rust/target/release/bip32-pq-opt prove \
  --seed 5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4 \
  --path "m/86'/0'/0'/0/0" \
  --profile pq100-strict \
  --sighash deadbeef00112233445566778899aabbccddeeff00112233445566778899aabb \
  --sighash-type 0 \
  --input-index 0 \
  --out-proof spend.bin \
  --out-claim spend_claim.json

./rust/target/release/bip32-pq-opt verify \
  --proof spend.bin \
  --claim spend_claim.json
```

> Both the Rust verifier (`verify`) and the pure-Python verifier (`scripts/verify_wire.py`) run an automated verifier parameter check enforcing published Reed–Solomon proximity and soundness bounds (plus the SHA-256 hash of `vk.bin`) before accepting any proof, blocking parameter-downgrade and key-substitution attacks.

### 4. Legacy BIP-44/49/84, Multi-UTXO Batching, and Opt-In Reduced Lanes (Claim v3)

```bash
# Legacy reused-address native SegWit (BIP-84) recovery proof + plaintext Hash160/P2WPKH verification:
./rust/target/release/bip32-pq-opt prove --seed 000102030405060708090a0b0c0d0e0f \
  --lane bip84 --path "m/84'/0'/0'/0/0" --profile nist64 --out-proof b84.bin --out-claim b84.json
./rust/target/release/bip32-pq-opt verify --proof b84.bin --claim b84.json

# Native multi-UTXO same-seed batch (mixed change=0 and change=1 outputs in ONE proof):
./rust/target/release/bip32-pq-opt prove --seed 000102030405060708090a0b0c0d0e0f \
  --lane batch-bip86 --prefix "m/86'/0'/0'" --batch-leaves "0/0,1/0,0/5,1/12" \
  --profile nist64 --out-proof batch.bin --out-claim batch.json
./rust/target/release/bip32-pq-opt verify --proof batch.bin --claim batch.json

# Opt-in POST-ECC-DISABLED reduced lane (refused without --allow-post-ecc-reduced!):
./rust/target/release/bip32-pq-opt prove --seed 000102030405060708090a0b0c0d0e0f \
  --lane hardened-xpriv --prefix "m/86'/0'/0'" --profile nist64 \
  --allow-post-ecc-reduced --out-proof red.bin --out-claim red.json
./rust/target/release/bip32-pq-opt verify --proof red.bin --claim red.json \
  --allow-post-ecc-reduced --unhardened "0/0"

# Benchmark ALL single-UTXO, N=1..64 batch, and reduced lanes with full PoW + full hash chains:
./rust/target/release/bip32-pq-opt bench-lanes --full-pow
```

### 5. Reproduce Benchmarks, Forgery Tests, Formal Proofs & Differential Checks

```bash
# Fast incremental verification loop (~4.2 s):
./scripts/loop.sh

# Full strict verification gate (release LTO, full PoW & hash-chain hardening, 10-path BIP-86,
# Rust unit & zero-knowledge rank tests, Z3 SMT solver checks, 111 Lean 4 theorems,
# 3-way Lean/Rust/Python differential testing, and pure-Python wire cross-verification):
./scripts/loop.sh --strict

# Run the Lean 4 proof checker and axiom audit directly:
./toolkit/scripts/check_lean.sh . --src-dir Bip32PqLean --audit-file Bip32PqLean/AxiomCheck.lean --expected-count 111 --strict-warnings

# Run the 3-way Lean 4 / Rust / Python differential arithmetic & soundness oracle (1,822 vectors, ~25 ms):
python3 scripts/check_refinement_oracle.py

# Run the pure-Python wire verifier self-test (BIP-86, BIP-84, batch N=4, reduced log_w=17 + 9 negative tests):
python3 scripts/verify_wire.py --selftest
```

---

## How It Works

```mermaid
flowchart LR
    W["Private Witness<br/>(BIP-32 seed and derivation path)"] --> C["Dedicated BIP-86 Circuit<br/>(3-bit SHA-512/256 + secp256k1)"]
    C --> B["Zero-Knowledge Polynomial<br/>Commitment (with random blinding)"]
    B --> R["R1CS Constraint Check<br/>(Masked Sumcheck)"]
    B --> L["Lookup Table Proof<br/>(Layered GKR Sumcheck)"]
    B --> S["Bitwise SHA Proof<br/>(2-Layer Bit-GKR Sumcheck)"]
    R --> P["Fused WHIR Proximity Proof<br/>(Deduplicated Merkle Proofs +<br/>Sequential Hash-Chain Hardening)"]
    L --> P
    S --> P
    P --> O["Compact Proof + Claim<br/>(50.7 KB NIST64 / 63.9 KB Strict PQ)"]
```

1. **Dedicated BIP-86 Circuit Instead of a General-Purpose zkVM (`rust/src/bip86_full_circuit.rs`, `sha_bitgkr.rs`, `gadget_secp256k1.rs`):**
   - Rather than emulating a general-purpose RISC-V processor inside a zkVM, `bip32-pq-opt` encodes BIP-32/BIP-86 derivation directly as a **Rank-1 Constraint System (R1CS)** plus lookup tables and a dedicated bitwise SHA sumcheck over the 31-bit KoalaBear prime field ($p = 2^{31} - 2^{24} + 1$).
   - All 22 SHA-512 compressions and 2 SHA-256 compressions pack message and state words into compact 3-bit limbs (`24 + 24 + 16` for SHA-512 and `24 + 8` for SHA-256) and prove all bitwise rotations, XORs, Choose/Majority gates, and 3-bit carry range bounds via a parallel 2-layer virtual-bit sumcheck instead of materializing large byte-lookup tables. Fixed-base `secp256k1` scalar multiplication uses an 8-bit windowed precomputed point table with unconditional affine additions and 11-bit limb arithmetic proven never to overflow the KoalaBear field.
   - The entire Taproot derivation compiles to `25,959` R1CS constraints, `199,222` private witness variables, `58,545` lookup queries, and `10,752` lookup table rows, fitting the entire witness polynomial inside $2^{18} = 262,144$ base-field elements (half the prior witness polynomial size). Legacy BIP-44/49/84 lanes drop further to `179,831` private variables and `44,004` lookups; hardened-account reduced lanes fit inside $2^{17} = 131,072$ elements.

2. **Full Honest-Verifier Zero-Knowledge (HVZK) with Fused Layered Sumchecks (`rust/src/spartan_whir.rs`, `bitgkr_prover.rs`):**
   - **Constraint, lookup, and SHA proving:** R1CS constraints are checked via a Spartan zero-check sumcheck, all `secp256k1`/range lookup queries are checked via a 7-layer **Goldwasser–Kalai–Rothblum (GKR)** logarithmic-derivative lookup proof (LogUp-GKR) without an auxiliary lookup-inverse Merkle tree, and all SHA-512/SHA-256 bitwise gates and 3-bit range bounds are proved via a 2-layer virtual-bit sumcheck.
   - **Direct fusion into WHIR:** Instead of running a separate batched linear sumcheck over all $2^{18}$ witness variables, all linear claims from R1CS, LogUp-GKR, SHA Bit-GKR, and zero-knowledge masks fold directly into Round 0 of WHIR alongside one random witness-evaluation point, saving proof bytes and avoiding a $2^{18}$-element verifier equality-table allocation.
   - **Zero-knowledge masking:** Every sumcheck uses separable random masking polynomials (Chiesa–Forbes–Spooner masking with Gruen's equality-polynomial factoring), lookup fractions are hidden by cancelling random blinding pairs, SHA bit streams are blinded by 7 randomized R1CS-checked rows plus 128 random 3-bit tail limbs, and the committed witness polynomial mixes structured random blinding blocks with secret-shared mask terms. Full zero-knowledge hiding is audited across all profiles via worst-case randomized linear-algebra rank tests.

3. **Quantum-Hardened WHIR Polynomial Commitments (`rust/src/whir_pcs.rs`, `transcript.rs`, `octopus_merkle.rs`, `whir_opt.rs`):**
   - **WHIR proximity testing:** Polynomial openings use WHIR (a Reed–Solomon proximity proof with fast verification), paired with **non-power-of-two evaluation domains** for tighter code rates and **deduplicated multi-query Merkle proofs** that merge shared tree siblings across queries.
   - **Mixed extension fields:** Because the committed witness lives in the 31-bit base field, sumcheck rounds run in a smaller extension field while WHIR proximity rounds run in a larger extension field, saving proof bytes without compromising algebraic soundness.
   - **Sequential hash-chain Fiat–Shamir:** In the strict post-quantum profiles (`pq100-strict` and `nist64`), each Fiat–Shamir challenge is derived after a short sequential SHA-256 hash chain salted with the transcript state. Forcing sequential hashing between rounds prevents a quantum attacker from speeding up challenge grinding with Grover's algorithm.
   - **Automated parameter firewall:** Both the Rust and Python verifiers enforce an automated verifier parameter check grounded in published Reed–Solomon proximity bounds (Ben-Sasson, Carmon, Haböck, Kopparty & Saraf, 2025).

4. **Precomputed Compact Verifier Key (`vk.bin`) & Independent Python Cross-Verifier (`rust/src/vk.rs`, `scripts/verify_wire.py`):**
   - `vk-export` strips witness values and builder-side hash maps into a single 28.3 MB SHA-256-authenticated verifier key (`vk.bin`) loaded directly into memory, reducing cold CLI verification peak RAM from `180 MB` to `39.2–40.7 MB` (`~4.5×` less memory, `~12 ms` load time).
   - `scripts/verify_wire.py` independently parses and verifies real `proof.bin`, `claim.json`, and `vk.bin` files across both classical and post-quantum profiles using only the Python 3 standard library.

For the underlying extension fields, lookup-table decompositions, masking equations, binary key layout, and complete parameter matrix, see [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md).

---

## Formal Verification (`111/111` Lean 4 Theorems + Z3 SMT + 3-Way Differential Testing)

All formal proofs live in [`Bip32PqLean/`](Bip32PqLean/) in **pure Lean 4** (zero Mathlib dependency). Every theorem is audited automatically by [`Bip32PqLean/AxiomCheck.lean`](Bip32PqLean/AxiomCheck.lean) to guarantee **no unproved assumptions (`sorry`)**, **no trusted evaluator escape hatches**, **zero compiler warnings**, and **standard Lean axioms only**:

> [!NOTE]
> **Scope:** these theorems verify arithmetic building blocks and parameter bounds. They are not an end-to-end soundness or zero-knowledge proof of the protocol, and they do not verify the Rust code. See [Limitations & Open Questions](#limitations--open-questions).

| Module | What Is Machine-Checked |
| :--- | :--- |
| [`KoalaBear.lean`](Bip32PqLean/KoalaBear.lean) & [`Primality.lean`](Bip32PqLean/Primality.lean) | Primality proofs for KoalaBear and `secp256k1` moduli, multiplicative subgroup and non-power-of-two coset disjointness across every folding round, exactness of fast 64-bit modular field multiplication across all input pairs, and irreducibility of the base extension field |
| [`ShaBitGkr.lean`](Bip32PqLean/ShaBitGkr.lean) | Exactness of 3-bit Lagrange bit-unpacking polynomials, unconditional 3-bit range-polynomial soundness over KoalaBear, top-limb truncation bounds for SHA-512/SHA-256, exactness of arithmetic 3-way XOR / Choose / Majority gates, 3-bit carry non-overflow, SC3-Fusion one-step folding, shared-change Boolean mux soundness, 10-bit bijective subcube permutation for `log_w = 17` and `log_w ≥ 20`, and Claim v3 reduced-vs-full-ZK flag disjointness |
| [`ZeroGapQrom.lean`](Bip32PqLean/ZeroGapQrom.lean) | Irreducibility of the larger extension fields used in strict post-quantum profiles, quantum parallel-query hash-chain work bounds, disproof of unsafe PoW-before-chain ordering, single-block SHA-256 hash-chain framing, quantum Merkle collision regimes, and the complete verifier parameter check for published Reed–Solomon proximity bounds (including degree-9 SHA bit-unpacking sumcheck bounds) |
| [`TranscriptFraming.lean`](Bip32PqLean/TranscriptFraming.lean) & [`HvzkMask.lean`](Bip32PqLean/HvzkMask.lean) | Byte-level injectivity and domain separation across all Fiat–Shamir transcript messages, plus full-rank zero-knowledge hiding and lookup blinding cancellation |
| [`LogUpGkr.lean`](Bip32PqLean/LogUpGkr.lean) & [`SparseBase4.lean`](Bip32PqLean/SparseBase4.lean) | Equivalence of the batched lookup fraction gates and non-zero denominator propagation, non-overflow bounds for 11-bit `secp256k1` arithmetic and 24-bit SHA-512 carries, and soundness of SHA rotation optimizations |
| [`FieldSecp256k1.lean`](Bip32PqLean/FieldSecp256k1.lean) & [`Bip86Spec.lean`](Bip32PqLean/Bip86Spec.lean) | Generator point validity on `secp256k1`, modular witness soundness, chord-addition uniqueness, windowed-table offset cancellation without point collisions, and Taproot even-$y$ normalization |
| [`WhirSoundness.lean`](Bip32PqLean/WhirSoundness.lean) & [`GeneratedCert.lean`](Bip32PqLean/GeneratedCert.lean) | Classical and post-quantum WHIR query-soundness bounds, deduplicated Merkle sibling bounds, and auto-generated machine-checked parameter certificates for all active profiles |
| [`RefinementOracle.lean`](Bip32PqLean/RefinementOracle.lean) | Compiled Lean 4 reference evaluator differentially tested bit-for-bit against Rust and pure Python across `1,822` boundary and random vectors (`scripts/check_refinement_oracle.py`, ~25 ms) |

> **Real Bugs Caught During Formal Verification & Zero-Knowledge Auditing:**
> 1. **SHA-512 Carry Range Wrap-Around:** Range-checking 24-bit carries as full bytes (`0..255`) passed every honest test vector, but the Lean non-overflow proof caught that a carry of `127` wraps modulo the 31-bit KoalaBear prime (`127 · 2^24 ≡ -1 mod p`). Tightening carries to 3 bits (`0..7`) closed the soundness hole.
> 2. **Round-0 Zero-Knowledge Masking Residual:** Automated Gaussian-elimination rank auditing caught that an unsplit constant mask term left a small Round-0 sumcheck residual outside the polynomial blinding space. Secret-sharing that constant term across 19 zero-sum positions eliminated the residual (exact full-rank hiding across all profiles) at zero extra proof bytes.

---

## Repository Layout

- [`rust/src/`](rust/src/) — Zero-dependency Rust prover, verifier, compact `vk.bin` codec, CLI, cryptographic gadgets, WHIR polynomial commitment, and parameter optimizer
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — Deep technical protocol specification, complete profile matrix, and cryptographic glossary
- [`Bip32PqLean/`](Bip32PqLean/) — 111 pure Lean 4 soundness theorems, automated axiom audit, and compiled differential oracle
- [`scripts/`](scripts/) — Incremental/strict verification harness (`loop.sh`, `loop.py`), Z3 SMT check (`z3_check.py`), pure-Python wire cross-verifier (`verify_wire.py`), and 3-way differential oracle runner (`check_refinement_oracle.py`)
- [`toolkit/`](toolkit/) — Standalone Lean 4 audit modules (`AxiomAudit`, `TranscriptFraming`, `WideScalarBias`, `P521OrderPrimeCert`) and verification scripts (`check_lean.sh`, `check_hygiene.py`)
- [`JOURNAL.md`](JOURNAL.md) — Chronological engineering log, milestones, disproved directions, and formal-audit history

## Key References

- Delving Bitcoin, *"Post-Quantum Recovery Framework"* (thread [#3099](https://delvingbitcoin.org/t/3099)) — Era 1/Era 2 recovery framing, commit/reveal designs (`DropKick`, `SHRINC-ray`), and UTXO exposure analysis (`duncan0k/btc-exposure-index`)
- Laolu Osuntokun (`roasbeef`), [`bip32-pq-zkp`](https://github.com/roasbeef/bip32-pq-zkp) — Post-quantum BIP-32/BIP-86 Taproot wallet rescue benchmark, reduced variants, and `claim.json` specification
- Blockstream Research, [`voleith-minikey`](https://github.com/BlockstreamResearch/voleith-minikey) — VOLE-in-the-Head post-quantum Bitcoin key/BIP-32 recovery proofs (`25–53 KiB` for 1-hop non-EC statements)
- Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, Eylon Yogev, *"WHIR: Reed–Solomon Proximity Testing with Super-Fast Verification"* ([ePrint 2024/1586](https://eprint.iacr.org/2024/1586))
- Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, Eylon Yogev, *"STIR: Reed–Solomon Proximity Testing with Fewer Queries"* ([ePrint 2024/390](https://eprint.iacr.org/2024/390))
- Eli Ben-Sasson, Dan Carmon, Ulrich Haböck, Swastik Kopparty, Shubhangi Saraf, *"On Proximity Gaps for Reed–Solomon Codes"* ([ePrint 2025/2055](https://eprint.iacr.org/2025/2055))
- Alessandro Chiesa, Giacomo Fenzi, Guy Weissenberg, *"Zero-Knowledge IOPPs for Constrained Interleaved Codes"* ([ePrint 2026/391](https://eprint.iacr.org/2026/391))
- Alessandro Chiesa, Michael A. Forbes, Nicholas Spooner, *"A Zero Knowledge Sumcheck and its Applications"* ([ePrint 2017/305](https://eprint.iacr.org/2017/305))
- Angus Gruen, *"Some Improvements for the PIOP for ZeroCheck"* ([ePrint 2024/108](https://eprint.iacr.org/2024/108))
- Shahar Papini, Ulrich Haböck, *"Improving logarithmic derivative lookups using GKR"* ([ePrint 2023/1284](https://eprint.iacr.org/2023/1284))
- Srinath Setty, *"Spartan: Efficient and general-purpose zkSNARKs without trusted setup"* ([ePrint 2019/550](https://eprint.iacr.org/2019/550))
- Shafi Goldwasser, Yael Tauman Kalai, Guy N. Rothblum, *"Delegating Computation: Interactive Proofs for Muggles"* (STOC 2008)
- Kai-Min Chung, Serge Fehr, Yu-Hsuan Huang, Tai-Ning Liao, *"On the Compressed-Oracle Technique, and Post-Quantum Security of Proofs of Sequential Work"* (EUROCRYPT 2021, [ePrint 2020/1305](https://eprint.iacr.org/2020/1305))

## License

[MIT](LICENSE)
