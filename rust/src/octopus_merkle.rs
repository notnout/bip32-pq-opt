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
/// `MERKLE_NODE_IV = SHA256("bip32-pq-opt:merkle-node:v1")` — strictly distinct from `SHA256_IV`
/// (machine-checked in `Bip32PqLean.WhirSoundness.merkle_node_iv_distinct_from_sha256_iv`) so
/// internal 64-byte compressions can NEVER domain-collide with padded leaf hashes or raw SHA-256!
pub const MERKLE_NODE_IV: [u32; 8] = [
    0xb309d15b, 0xabd0860c, 0x1a8ddf9b, 0x9229ba55,
    0xc5e0776b, 0xf7ba4501, 0x442f9175, 0x3e72bc13,
];

/// Runtime self-check confirming `MERKLE_NODE_IV == SHA256("bip32-pq-opt:merkle-node:v1")`.
pub fn verify_merkle_node_iv() {
    let digest = sha256(b"bip32-pq-opt:merkle-node:v1");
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

/// Complete binary Merkle tree stored heap-style (`nodes[1]` = root, `nodes[N..2N]` = leaves).
pub struct OctopusMerkleTree {
    pub height: u32,
    pub num_leaves: usize,
    pub digest_bytes: usize,
    pub nodes: Vec<[u8; 32]>,
}

impl OctopusMerkleTree {
    /// Build tree in parallel across 18 Apple M5 Pro cores from pre-hashed leaf digests.
    #[allow(dead_code)]
    pub fn from_leaf_hashes(leaf_hashes: Vec<[u8; 32]>, digest_bytes: usize) -> Self {
        let n = leaf_hashes.len();
        assert!(n.is_power_of_two() && n >= 1);
        let mut nodes = vec![[0u8; 32]; 2 * n];
        for (dst, mut src) in nodes[n..2 * n].iter_mut().zip(leaf_hashes.into_iter()) {
            for b in &mut src[digest_bytes..32] {
                *b = 0;
            }
            *dst = src;
        }
        Self::from_nodes_in_place(nodes, digest_bytes)
    }

    /// Build tree in-place from a pre-allocated `2 * N` buffer whose leaves occupy `nodes[N..2N]`,
    /// saving a full `N * 32 B` peak RAM allocation and memcpy during streaming commitment!
    pub fn from_nodes_in_place(mut nodes: Vec<[u8; 32]>, digest_bytes: usize) -> Self {
        assert!(nodes.len() >= 2 && (nodes.len() % 2 == 0));
        let n = nodes.len() / 2;
        assert!(n.is_power_of_two() && n >= 1);
        let height = n.trailing_zeros();
        if digest_bytes < 32 {
            for leaf in &mut nodes[n..2 * n] {
                for b in &mut leaf[digest_bytes..32] {
                    *b = 0;
                }
            }
        }

        let n_threads = thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
        let mut layer_size = n >> 1;
        while layer_size >= 1 {
            // Compute nodes[layer_size .. 2*layer_size] from nodes[2*layer_size .. 4*layer_size]
            let (parents_all, children) = nodes.split_at_mut(2 * layer_size);
            let parents = &mut parents_all[layer_size..2 * layer_size];
            let child_slice = &children[0..2 * layer_size];

            if layer_size >= 2048 {
                let chunk_sz = (layer_size + n_threads - 1) / n_threads;
                thread::scope(|s| {
                    for (t_idx, p_chunk) in parents.chunks_mut(chunk_sz).enumerate() {
                        let start = t_idx * chunk_sz;
                        s.spawn(move || {
                            for (off, dst) in p_chunk.iter_mut().enumerate() {
                                let i = start + off;
                                *dst = hash_node_hw(&child_slice[2 * i], &child_slice[2 * i + 1], digest_bytes);
                            }
                        });
                    }
                });
            } else {
                for i in 0..layer_size {
                    parents[i] = hash_node_hw(&child_slice[2 * i], &child_slice[2 * i + 1], digest_bytes);
                }
            }
            layer_size >>= 1;
        }

        OctopusMerkleTree {
            height,
            num_leaves: n,
            digest_bytes,
            nodes,
        }
    }

    pub fn root(&self) -> [u8; 32] {
        self.nodes[1]
    }

    /// Generate the exact minimal **Octopus Merged Merkle** authentication proof for `indices`.
    /// Returns `(sorted_unique_indices, flat_sibling_bytes, num_siblings)`.
    pub fn open_octopus(&self, indices: &[usize]) -> (Vec<usize>, Vec<u8>, usize) {
        let mut cur: Vec<usize> = indices.to_vec();
        cur.sort_unstable();
        cur.dedup();
        let sorted_unique = cur.clone();

        let mut siblings_bytes = Vec::new();
        let mut num_siblings = 0usize;

        // Walk bottom-up from leaf layer (offset = num_leaves) up to root (offset = 1)
        let mut offset = self.num_leaves;
        while offset > 1 {
            let mut next = Vec::with_capacity(cur.len());
            let mut i = 0;
            while i < cur.len() {
                let idx = cur[i];
                let sib = idx ^ 1;
                if i + 1 < cur.len() && cur[i + 1] == sib {
                    // Both children are already computed from below -> ZERO sibling needed!
                    next.push(idx >> 1);
                    i += 2;
                } else {
                    // Emit ONLY this missing sibling!
                    siblings_bytes.extend_from_slice(&self.nodes[offset + sib][0..self.digest_bytes]);
                    num_siblings += 1;
                    next.push(idx >> 1);
                    i += 1;
                }
            }
            cur = next;
            offset >>= 1;
        }

        (sorted_unique, siblings_bytes, num_siblings)
    }
}

/// Strict independent verifier for an **Octopus Merged Merkle** proof!
/// Returns `Ok(verifier_hash_count)` iff the reconstructed root matches `expected_root`
/// AND every single byte of `siblings_bytes` is consumed cleanly.
pub fn verify_octopus(
    expected_root: &[u8; 32],
    height: u32,
    digest_bytes: usize,
    sorted_unique_indices: &[usize],
    leaf_hashes: &[[u8; 32]],
    siblings_bytes: &[u8],
) -> Result<usize, &'static str> {
    if sorted_unique_indices.is_empty() || sorted_unique_indices.len() != leaf_hashes.len() {
        return Err("octopus: invalid leaf count");
    }
    let num_leaves = 1usize << height;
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

    for _lvl in 0..height {
        let mut next = Vec::with_capacity(cur.len());
        let mut i = 0;
        while i < cur.len() {
            let (idx, h) = cur[i];
            let sib_idx = idx ^ 1;
            let (left, right) = if i + 1 < cur.len() && cur[i + 1].0 == sib_idx {
                let h_sib = cur[i + 1].1;
                i += 2;
                if (idx & 1) == 0 { (h, h_sib) } else { (h_sib, h) }
            } else {
                if sib_pos + digest_bytes > siblings_bytes.len() {
                    return Err("octopus: truncated siblings");
                }
                let mut h_sib = [0u8; 32];
                h_sib[0..digest_bytes].copy_from_slice(&siblings_bytes[sib_pos..sib_pos + digest_bytes]);
                sib_pos += digest_bytes;
                i += 1;
                if (idx & 1) == 0 { (h, h_sib) } else { (h_sib, h) }
            };
            let parent = hash_node_hw(&left, &right, digest_bytes);
            hash_count += 1;
            next.push((idx >> 1, parent));
        }
        cur = next;
    }

    if sib_pos != siblings_bytes.len() {
        return Err("octopus: trailing unused sibling bytes");
    }
    if cur.len() != 1 || cur[0].0 != 0 {
        return Err("octopus: did not converge to root");
    }
    if &cur[0].1[0..digest_bytes] != &expected_root[0..digest_bytes] {
        return Err("octopus: root mismatch");
    }
    Ok(hash_count)
}
