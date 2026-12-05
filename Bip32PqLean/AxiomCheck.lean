import Bip32PqLean.FieldSecp256k1
import Bip32PqLean.KoalaBear
import Bip32PqLean.SparseBase4
import Bip32PqLean.LogUpGkr
import Bip32PqLean.Bip86Spec
import Bip32PqLean.WhirSoundness
import Bip32PqLean.GeneratedCert

/-!
# Automated Axiom Audit Gate

Printed during `./scripts/loop.sh` to guarantee zero `sorryAx` and zero `Lean.ofReduceBool`
(`native_decide`) across every exported theorem.
-/

#print axioms Bip32PqLean.Secp256k1.secp_p_eq_formula
#print axioms Bip32PqLean.Secp256k1.generator_on_curve
#print axioms Bip32PqLean.Secp256k1.evalLimbs16_lt_256
#print axioms Bip32PqLean.Secp256k1.mod_mul_witness_sound
#print axioms Bip32PqLean.Secp256k1.chord_slope_unique
#print axioms Bip32PqLean.Secp256k1.secp_n_lt_256
#print axioms Bip32PqLean.Secp256k1.enforce_lt_secp_n_sound
#print axioms Bip32PqLean.Secp256k1.bip32_scalar_mod_n_add_sound
#print axioms Bip32PqLean.Secp256k1.u256_nonzero_witness_sound
#print axioms Bip32PqLean.KoalaBear.koala_p_formula
#print axioms Bip32PqLean.KoalaBear.koala_p_two_adicity
#print axioms Bip32PqLean.KoalaBear.koala_w24_half_order
#print axioms Bip32PqLean.KoalaBear.koala_w24_full_order
#print axioms Bip32PqLean.KoalaBear.koala_w3_is_qnr
#print axioms Bip32PqLean.KoalaBear.koala_inv_two_exact
#print axioms Bip32PqLean.KoalaBear.koala_coset_gen_non_trivial
#print axioms Bip32PqLean.KoalaBear.koala_coset_gen_order_127
#print axioms Bip32PqLean.KoalaBear.koala_multicoset_squaring_injective
#print axioms Bip32PqLean.KoalaBear.koala_barrett_mu_spec
#print axioms Bip32PqLean.KoalaBear.koala_barrett_mul_exact
#print axioms Bip32PqLean.KoalaBear.koala_mont_constants_spec
#print axioms Bip32PqLean.KoalaBear.koala_mont_mul_exact
#print axioms Bip32PqLean.LogUpGkr.logup_gkr_4ary_gate_exact
#print axioms Bip32PqLean.LogUpGkr.logup_gkr_5ary_gate_exact
#print axioms Bip32PqLean.LogUpGkr.logup_gkr_nonzero_denom_4
#print axioms Bip32PqLean.LogUpGkr.logup_gkr_nonzero_denom_5
#print axioms Bip32PqLean.LogUpGkr.logup_blind_pair_cancels
#print axioms Bip32PqLean.LogUpGkr.logup_blind_preserves_sum
#print axioms Bip32PqLean.SparseBase4.sparse4_xor_maj_exact
#print axioms Bip32PqLean.SparseBase4.sparse4_ch_exact
#print axioms Bip32PqLean.SparseBase4.mod_koala_lifts_to_eq
#print axioms Bip32PqLean.SparseBase4.secp_8bit_limb_no_overflow
#print axioms Bip32PqLean.SparseBase4.secp_11bit_fused_chord_no_overflow
#print axioms Bip32PqLean.SparseBase4.secp_p_11bit_decomposition
#print axioms Bip32PqLean.SparseBase4.fast_lt_secp_p_11_sound
#print axioms Bip32PqLean.SparseBase4.sha512_24bit_add_no_overflow
#print axioms Bip32PqLean.SparseBase4.sparse8_lo_elimination_exact
#print axioms Bip32PqLean.SparseBase4.sha_and8_sparse_exact
#print axioms Bip32PqLean.SparseBase4.sha512_fused_h27_exact
#print axioms Bip32PqLean.SparseBase4.sha512_fused_h17_exact
#print axioms Bip32PqLean.SparseBase4.sha256_add_mod32_no_overflow
#print axioms Bip32PqLean.Bip86Spec.evalLimbs_extractWindows_8x32
#print axioms Bip32PqLean.Bip86Spec.offset_cancels_exact
#print axioms Bip32PqLean.Bip86Spec.offset_window_no_self_or_neg
#print axioms Bip32PqLean.Bip86Spec.offset_cancels_32_windows
#print axioms Bip32PqLean.Bip86Spec.normalizeEvenY_even
#print axioms Bip32PqLean.Bip86Spec.normalizeEvenY_sq_mod
#print axioms Bip32PqLean.WhirSoundness.johnson_implies_capacity
#print axioms Bip32PqLean.WhirSoundness.qrom_implies_classical
#print axioms Bip32PqLean.WhirSoundness.octopus_beats_naive
#print axioms Bip32PqLean.WhirSoundness.samplePqJohnson100_sound_qrom
#print axioms Bip32PqLean.WhirSoundness.samplePqJohnson100_sound_classical
#print axioms Bip32PqLean.WhirSoundness.sampleClassicalJohnson128_sound
#print axioms Bip32PqLean.WhirSoundness.sampleCapacity128_sound
#print axioms Bip32PqLean.WhirSoundness.optFrontierPq100Johnson_sound_qrom
#print axioms Bip32PqLean.WhirSoundness.optFrontierCl128Johnson_sound
#print axioms Bip32PqLean.WhirSoundness.optFrontierCl128Capacity_sound
#print axioms Bip32PqLean.WhirSoundness.union_bound_sum_le
#print axioms Bip32PqLean.WhirSoundness.roundSoundnessMargin_sound_union
#print axioms Bip32PqLean.WhirSoundness.zk_slot_to_poly_idx_in_bounds
#print axioms Bip32PqLean.WhirSoundness.zk_slot_to_poly_idx_injective
#print axioms Bip32PqLean.WhirSoundness.zk_slot_disjoint_from_blind_half
#print axioms Bip32PqLean.WhirSoundness.zk_blinding_capacity_margin
#print axioms Bip32PqLean.WhirSoundness.zk_joint_rank_blinding_margin
#print axioms Bip32PqLean.WhirSoundness.zk_joint_rank_margin_general
#print axioms Bip32PqLean.WhirSoundness.cfs17_hypercube_sum_exact
#print axioms Bip32PqLean.WhirSoundness.cfs17_round_sum_exact
#print axioms Bip32PqLean.WhirSoundness.cfs17_round_folding_exact
#print axioms Bip32PqLean.WhirSoundness.merkle_node_iv_distinct_from_sha256_iv
#print axioms Bip32PqLean.GeneratedCert.frontierPq100Johnson_sound
#print axioms Bip32PqLean.GeneratedCert.frontierCl128Johnson_sound
#print axioms Bip32PqLean.GeneratedCert.frontierCl128Capacity_sound
#print axioms Bip32PqLean.GeneratedCert.e2eBip86Pq100Johnson_sound
#print axioms Bip32PqLean.GeneratedCert.e2eBip86Cl128Johnson_sound
#print axioms Bip32PqLean.GeneratedCert.e2eBip86Cl128Capacity_sound
