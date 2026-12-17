//! 18-Core Apple M5 Pro `FEAT_SHA256` Octopus Merged Merkle Tree.
//!
//! - Supports `digest_bytes` in `1..=32` (32 bytes = full 256-bit PQ collision-resistant SHA-256;
//!   24 bytes = 192-bit truncated for Capacity comparison).
//! - Parallel bottom-up tree construction across all 18 cores using ARMv8 hardware SHA-256.
//! - Exact minimal deduplicated **Octopus Merged Merkle** opening & strict independent verification
//!   (rejects trailing siblings, out-of-order indices, or root mismatch).

use crate::sha::sha256;
use crate::sha_hw::sha256_compress_fast;
use std::thread;

const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// Nothing-up-my-sleeve domain-separated IV for 2-to-1 Davies-Meyer internal Merkle nodes:
/// `MERKLE_NODE_IV = SHA256("bip32-pq-opt/WHIR/MerkleNode/IV/v1")` — strictly distinct from
/// `SHA256_IV` so internal 64-byte compressions can NEVER
/// domain-collide with padded leaf hashes or raw SHA-256!
pub const MERKLE_NODE_IV: [u32; 8] = [
    0x38728d92, 0xcbe8b6a3, 0xd68e0f4d, 0x11a6b3c7,
    0x1485365c, 0x7efe1c7b, 0xf01b6d9c, 0x2beff81e,
];

/// Runtime self-check confirming `MERKLE_NODE_IV == SHA256("bip32-pq-opt/WHIR/MerkleNode/IV/v1")`.
pub fn verify_merkle_node_iv() {
    let digest = sha256(b"bip32-pq-opt/WHIR/MerkleNode/IV/v1");
    for i in 0..8 {
        let w = u32::from_be_bytes(digest[4 * i..4 * i + 4].try_into().unwrap());
        assert_eq!(w, MERKLE_NODE_IV[i], "MERKLE_NODE_IV mismatch!");
    }
}

/// Domain-separated hardware SHA-256 hash of a leaf payload (arbitrary length -> 32B digest).
#[inline]
pub fn hash_leaf_hw(domain_tag: u8, payload: &[u8]) -> [u8; 32] {
    let mut st = SHA256_IV;
    let total_len = 1 + payload.len();
    let total_bits = (total_len as u64) * 8;

    let mut pos = 0usize;
    let mut first = true;
    loop {
        let mut block = [0u8; 64];
        let mut off = 0usize;
        if first {
            block[0] = domain_tag;
            off = 1;
            first = false;
        }
        let take = (64 - off).min(payload.len() - pos);
        block[off..off + take].copy_from_slice(&payload[pos..pos + take]);
        pos += take;
        off += take;
        if pos == payload.len() {
            block[off] = 0x80;
            if off >= 56 {
                sha256_compress_fast(&mut st, &block);
                block = [0u8; 64];
            }
            block[56..64].copy_from_slice(&total_bits.to_be_bytes());
            sha256_compress_fast(&mut st, &block);
            break;
        } else {
            sha256_compress_fast(&mut st, &block);
        }
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&st[i].to_be_bytes());
    }
    out
}

/// Hardware 2-to-1 internal node hash (1 single ARMv8 `FEAT_SHA256` / x86 SHA-NI compression!)
/// using domain-separated `MERKLE_NODE_IV` so internal nodes can never collide with leaf hashes.
#[inline]
pub fn hash_node_hw(left: &[u8; 32], right: &[u8; 32], digest_bytes: usize) -> [u8; 32] {
    let mut block = [0u8; 64];
    block[0..digest_bytes].copy_from_slice(&left[0..digest_bytes]);
    block[32..32 + digest_bytes].copy_from_slice(&right[0..digest_bytes]);
    let mut st = MERKLE_NODE_IV;
    sha256_compress_fast(&mut st, &block);
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&st[i].to_be_bytes());
    }
    // Zero unused trailing bytes so truncated digests compare canonically
    for b in &mut out[digest_bytes..32] {
        *b = 0;
    }
    out
}

/// Binary Merkle tree supporting ANY `num_leaves >= 1` (both exact power-of-2 and
/// non-power-of-2 multi-coset domains `C * 2^hc` with deterministic odd-node promotion!).
/// When `num_leaves` is a power of 2, every node hash and Octopus sibling byte is bit-exact
/// identical to a complete binary heap tree.
pub struct OctopusMerkleTree {
    pub height: u32,
    pub num_leaves: usize,
    pub digest_bytes: usize,
    /// `layers[0]` = leaf hashes (`len = num_leaves`), `layers[d+1]` = parents (`len = (len_d + 1) / 2`),
    /// `layers.last()` = `[root]` (`len = 1`).
    pub layers: Vec<Vec<[u8; 32]>>,
}

impl OctopusMerkleTree {
    /// Build tree in parallel across 18 Apple M5 Pro cores from pre-hashed leaf digests (`n >= 1`,
    /// supports BOTH power-of-2 AND non-power-of-2 multi-coset leaf counts!).
    pub fn from_leaf_hashes(mut leaf_hashes: Vec<[u8; 32]>, digest_bytes: usize) -> Self {
        let n = leaf_hashes.len();
        assert!(n >= 1, "merkle tree must have >= 1 leaf");
        assert!((1..=32).contains(&digest_bytes));
        if digest_bytes < 32 {
            for leaf in &mut leaf_hashes {
                for b in &mut leaf[digest_bytes..32] {
                    *b = 0;
                }
            }
        }
        let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
        let mut layers: Vec<Vec<[u8; 32]>> = Vec::with_capacity(32);
        layers.push(leaf_hashes);

        while layers.last().unwrap().len() > 1 {
            let child = layers.last().unwrap();
            let c_len = child.len();
            let pairs = c_len / 2;
            let has_odd = (c_len & 1) == 1;
            let p_len = pairs + usize::from(has_odd);
            let mut parents = vec![[0u8; 32]; p_len];

            if pairs >= 2048 {
                let chunk_sz = (pairs + n_threads - 1) / n_threads;
                let p_slice = &mut parents[..pairs];
                thread::scope(|s| {
                    for (t_idx, p_chunk) in p_slice.chunks_mut(chunk_sz).enumerate() {
                        let start = t_idx * chunk_sz;
                        s.spawn(move || {
                            for (off, dst) in p_chunk.iter_mut().enumerate() {
                                let i = start + off;
                                *dst = hash_node_hw(&child[2 * i], &child[2 * i + 1], digest_bytes);
                            }
                        });
                    }
                });
            } else {
                for i in 0..pairs {
                    parents[i] = hash_node_hw(&child[2 * i], &child[2 * i + 1], digest_bytes);
                }
            }
            if has_odd {
                parents[pairs] = child[c_len - 1];
            }
            layers.push(parents);
        }

        let height = (layers.len() - 1) as u32;
        OctopusMerkleTree {
            height,
            num_leaves: n,
            digest_bytes,
            layers,
        }
    }

    /// Backwards-compatible power-of-2 builder taking a `2 * N` buffer with leaves at `nodes[N..2N]`.
    #[allow(dead_code)]
    pub fn from_nodes_in_place(mut nodes: Vec<[u8; 32]>, digest_bytes: usize) -> Self {
        assert!(nodes.len() >= 2 && (nodes.len() % 2 == 0));
        let n = nodes.len() / 2;
        let leaves = nodes.split_off(n);
        Self::from_leaf_hashes(leaves, digest_bytes)
    }

    pub fn root(&self) -> [u8; 32] {
        self.layers.last().unwrap()[0]
    }

    /// Generate the exact minimal **Octopus Merged Merkle** authentication proof for `indices`.
    /// Works seamlessly for BOTH power-of-2 and non-power-of-2 multi-coset trees (`C * 2^hc`)!
    /// Returns `(sorted_unique_indices, flat_sibling_bytes, num_siblings)`.
    pub fn open_octopus(&self, indices: &[usize]) -> (Vec<usize>, Vec<u8>, usize) {
        let mut cur: Vec<usize> = indices.to_vec();
        cur.sort_unstable();
        cur.dedup();
        let sorted_unique = cur.clone();

        let mut siblings_bytes = Vec::new();
        let mut num_siblings = 0usize;

        for layer in &self.layers[..self.layers.len() - 1] {
            let layer_len = layer.len();
            let mut next = Vec::with_capacity(cur.len());
            let mut i = 0;
            while i < cur.len() {
                let idx = cur[i];
                let sib = idx ^ 1;
                if sib >= layer_len {
                    // Odd last node in this layer -> promoted directly without a sibling!
                    next.push(idx >> 1);
                    i += 1;
                } else if i + 1 < cur.len() && cur[i + 1] == sib {
                    // Both children are already computed from below -> ZERO sibling needed!
                    next.push(idx >> 1);
                    i += 2;
                } else {
                    // Emit ONLY this missing sibling!
                    siblings_bytes.extend_from_slice(&layer[sib][0..self.digest_bytes]);
                    num_siblings += 1;
                    next.push(idx >> 1);
                    i += 1;
                }
            }
            cur = next;
        }

        (sorted_unique, siblings_bytes, num_siblings)
    }
}

/// Strict independent verifier for an **Octopus Merged Merkle** proof over ANY `num_leaves >= 1`
/// (including non-power-of-2 multi-coset domains `C * 2^hc` with deterministic odd-node promotion!).
/// Returns `Ok(verifier_hash_count)` iff the reconstructed root matches `expected_root`
/// AND every single byte of `siblings_bytes` is consumed cleanly.
pub fn verify_octopus_general(
    expected_root: &[u8; 32],
    num_leaves: usize,
    digest_bytes: usize,
    sorted_unique_indices: &[usize],
    leaf_hashes: &[[u8; 32]],
    siblings_bytes: &[u8],
) -> Result<usize, &'static str> {
    if digest_bytes == 0 || digest_bytes > 32 {
        return Err("octopus: digest_bytes must be in 1..=32");
    }
    if num_leaves == 0 {
        return Err("octopus: num_leaves must be >= 1");
    }
    if sorted_unique_indices.is_empty() || sorted_unique_indices.len() != leaf_hashes.len() {
        return Err("octopus: invalid leaf count");
    }
    for w in sorted_unique_indices.windows(2) {
        if w[0] >= w[1] {
            return Err("octopus: indices not strictly sorted");
        }
    }
    if *sorted_unique_indices.last().unwrap() >= num_leaves {
        return Err("octopus: index out of range");
    }
    if siblings_bytes.len() % digest_bytes != 0 {
        return Err("octopus: unaligned siblings");
    }

    let mut cur: Vec<(usize, [u8; 32])> = sorted_unique_indices
        .iter()
        .copied()
        .zip(leaf_hashes.iter().copied())
        .map(|(idx, mut h)| {
            for b in &mut h[digest_bytes..32] {
                *b = 0;
            }
            (idx, h)
        })
        .collect();

    let mut sib_pos = 0usize;
    let mut hash_count = 0usize;
    let mut cur_len = num_leaves;

    while cur_len > 1 {
        let mut next = Vec::with_capacity(cur.len());
        let mut i = 0;
        while i < cur.len() {
            let (idx, h) = cur[i];
            let sib_idx = idx ^ 1;
            if sib_idx >= cur_len {
                // Deterministic promotion of odd tail node (zero hashes, zero sibling bytes!)
                next.push((idx >> 1, h));
                i += 1;
                continue;
            }
            let (left, right) = if i + 1 < cur.len() && cur[i + 1].0 == sib_idx {
                let h_sib = cur[i + 1].1;
                i += 2;
                if (idx & 1) == 0 { (h, h_sib) } else { (h_sib, h) }
            } else {
                let sib_end = sib_pos
                    .checked_add(digest_bytes)
                    .ok_or("octopus: sibling offset overflow")?;
                if sib_end > siblings_bytes.len() {
                    return Err("octopus: truncated siblings");
                }
                let mut h_sib = [0u8; 32];
                h_sib[0..digest_bytes].copy_from_slice(&siblings_bytes[sib_pos..sib_end]);
                sib_pos = sib_end;
                i += 1;
                if (idx & 1) == 0 { (h, h_sib) } else { (h_sib, h) }
            };
            let parent = hash_node_hw(&left, &right, digest_bytes);
            hash_count += 1;
            next.push((idx >> 1, parent));
        }
        cur = next;
        cur_len = (cur_len + 1) / 2;
    }

    if sib_pos != siblings_bytes.len() {
        return Err("octopus: trailing unused sibling bytes");
    }
    if cur.len() != 1 || cur[0].0 != 0 {
        return Err("octopus: did not converge to root");
    }
    if cur[0].1[0..digest_bytes] != expected_root[0..digest_bytes] {
        return Err("octopus: root mismatch");
    }
    Ok(hash_count)
}

/// Power-of-2 convenience wrapper around `verify_octopus_general`.
pub fn verify_octopus(
    expected_root: &[u8; 32],
    height: u32,
    digest_bytes: usize,
    sorted_unique_indices: &[usize],
    leaf_hashes: &[[u8; 32]],
    siblings_bytes: &[u8],
) -> Result<usize, &'static str> {
    if height >= usize::BITS {
        return Err("octopus: height exceeds usize bit width");
    }
    verify_octopus_general(
        expected_root,
        1usize << height,
        digest_bytes,
        sorted_unique_indices,
        leaf_hashes,
        siblings_bytes,
    )
}
