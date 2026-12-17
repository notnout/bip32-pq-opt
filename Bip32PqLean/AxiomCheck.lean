import Lean
import Bip32PqLean.FieldSecp256k1
import Bip32PqLean.KoalaBear
import Bip32PqLean.Primality
import Bip32PqLean.SparseBase4
import Bip32PqLean.ShaBitGkr
import Bip32PqLean.LogUpGkr
import Bip32PqLean.Bip86Spec
import Bip32PqLean.TranscriptFraming
import Bip32PqLean.HvzkMask
import Bip32PqLean.WhirSoundness
import Bip32PqLean.ZeroGapQrom
import Bip32PqLean.GeneratedCert

/-!
# Compile-Time + `#print axioms` Automated Axiom Audit Gate

Combines BOTH:
1. Compile-time `run_cmd` `collectAxioms` gate (`assertAxiomsIn` — fails `lake build` immediately
   on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom!).
2. `#print axioms` output for external inspection by `./toolkit/scripts/check_lean.sh` and CI.
-/

open Lean Elab Command in
private def assertAxiomsIn (allowed : List Name) (names : List Name) : CommandElabM Unit := do
  if names.isEmpty then
    throwError "AxiomCheck: empty declaration list"
  for name in names do
    let env ← getEnv
    unless env.contains name do
      throwError "AxiomCheck: unknown declaration `{name}`"
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "AxiomCheck: `{name}` depends on forbidden axioms: {extra.toList}"

open Lean Elab Command in
run_cmd assertAxiomsIn [``propext, ``Quot.sound] [
  ``Bip32PqLean.Primality.koala_p_prime,
  ``Bip32PqLean.Primality.secp_n_prime,
  ``Bip32PqLean.Primality.secp_p_prime,
  ``Bip32PqLean.KoalaBear.koala_fp5_frob1_exact,
  ``Bip32PqLean.KoalaBear.koala_fp5_frob2_exact,
  ``Bip32PqLean.KoalaBear.koala_fp5_rabin_irreducible,
  ``Bip32PqLean.SparseBase4.sha512_rot_pair_fusion_exact,
  ``Bip32PqLean.SparseBase4.sha512_sigma0_h27_fusion_exact,
  ``Bip32PqLean.SparseBase4.sha512_lower_sigma0_h17_fusion_exact,
  ``Bip32PqLean.WhirSoundness.koala_fp5_classical128_clears_logup,
  ``Bip32PqLean.WhirSoundness.koala_fp5_qrom_grover_ceiling,
  ``Bip32PqLean.HvzkMask.logup_cyclic_blind_cancels,
  ``Bip32PqLean.ZeroGapQrom.koala_f6_xp_eq_x2,
  ``Bip32PqLean.ZeroGapQrom.koala_f6_rabin_irreducible,
  ``Bip32PqLean.ZeroGapQrom.koala_f7_xp_eq_const,
  ``Bip32PqLean.ZeroGapQrom.koala_f7_rabin_irreducible,
  ``Bip32PqLean.ZeroGapQrom.koala_f8_rabin_irreducible,
  ``Bip32PqLean.ZeroGapQrom.state_salted_sks_single_block,
  ``Bip32PqLean.ZeroGapQrom.qrom_merkle_collision_regimes,
  ``Bip32PqLean.ShaBitGkr.b1_poly_exact,
  ``Bip32PqLean.ShaBitGkr.b2_poly_exact,
  ``Bip32PqLean.ShaBitGkr.b0_linear_exact,
  ``Bip32PqLean.ShaBitGkr.range8_zero_iff,
  ``Bip32PqLean.ShaBitGkr.top_limb_truncation_sound,
  ``Bip32PqLean.ShaBitGkr.bitgkr_gates_exact,
  ``Bip32PqLean.ShaBitGkr.sha_3bit_carry_no_overflow,
  ``Bip32PqLean.ShaBitGkr.sc3_fusion_one_step_fold,
  ``Bip32PqLean.ShaBitGkr.mux_sel_exact,
  ``Bip32PqLean.ShaBitGkr.subcube_perm10_bijective,
  ``Bip32PqLean.ShaBitGkr.claim_v3_reduced_disjoint_from_full_zk
]

open Lean Elab Command in
run_cmd assertAxiomsIn [``propext, ``Classical.choice, ``Quot.sound] [
  ``Bip32PqLean.Secp256k1.secp_p_eq_formula,
  ``Bip32PqLean.Secp256k1.generator_on_curve,
  ``Bip32PqLean.Secp256k1.evalLimbs16_lt_256,
  ``Bip32PqLean.Secp256k1.mod_mul_witness_sound,
  ``Bip32PqLean.Secp256k1.chord_slope_unique,
  ``Bip32PqLean.KoalaBear.koala_p_formula,
  ``Bip32PqLean.KoalaBear.koala_p_two_adicity,
  ``Bip32PqLean.KoalaBear.koala_w24_half_order,
  ``Bip32PqLean.KoalaBear.koala_w24_full_order,
  ``Bip32PqLean.KoalaBear.koala_w3_is_qnr,
  ``Bip32PqLean.KoalaBear.koala_inv_two_exact,
  ``Bip32PqLean.KoalaBear.koala_coset_gen_non_trivial,
  ``Bip32PqLean.KoalaBear.koala_coset_gen_order_127,
  ``Bip32PqLean.KoalaBear.koala_multicoset_squaring_injective,
  ``Bip32PqLean.KoalaBear.koala_barrett_mu_spec,
  ``Bip32PqLean.KoalaBear.koala_barrett_mul_exact,
  ``Bip32PqLean.KoalaBear.koala_fp5_frob1_exact,
  ``Bip32PqLean.KoalaBear.koala_fp5_frob2_exact,
  ``Bip32PqLean.KoalaBear.koala_fp5_rabin_irreducible,
  ``Bip32PqLean.Primality.koala_p_prime,
  ``Bip32PqLean.Primality.secp_n_prime,
  ``Bip32PqLean.Primality.secp_p_prime,
  ``Bip32PqLean.LogUpGkr.logup_gkr_4ary_gate_exact,
  ``Bip32PqLean.LogUpGkr.logup_gkr_5ary_gate_exact,
  ``Bip32PqLean.LogUpGkr.logup_gkr_nonzero_denom_4,
  ``Bip32PqLean.LogUpGkr.logup_gkr_nonzero_denom_5,
  ``Bip32PqLean.SparseBase4.sparse4_xor_maj_exact,
  ``Bip32PqLean.SparseBase4.sparse4_ch_exact,
  ``Bip32PqLean.SparseBase4.mod_koala_lifts_to_eq,
  ``Bip32PqLean.SparseBase4.secp_8bit_limb_no_overflow,
  ``Bip32PqLean.SparseBase4.secp_11bit_fused_chord_no_overflow,
  ``Bip32PqLean.SparseBase4.secp_p_11bit_decomposition,
  ``Bip32PqLean.SparseBase4.fast_lt_secp_p_11_sound,
  ``Bip32PqLean.SparseBase4.sha512_24bit_add_no_overflow,
  ``Bip32PqLean.SparseBase4.sparse8_lo_elimination_exact,
  ``Bip32PqLean.SparseBase4.sha_and8_sparse_exact,
  ``Bip32PqLean.SparseBase4.sha512_rot_pair_fusion_exact,
  ``Bip32PqLean.SparseBase4.sha512_sigma0_h27_fusion_exact,
  ``Bip32PqLean.SparseBase4.sha512_lower_sigma0_h17_fusion_exact,
  ``Bip32PqLean.Bip86Spec.evalLimbs_extractWindows_8x32,
  ``Bip32PqLean.Bip86Spec.offset_cancels_exact,
  ``Bip32PqLean.Bip86Spec.offset_window_no_self_or_neg,
  ``Bip32PqLean.Bip86Spec.offset_cancels_32_windows,
  ``Bip32PqLean.Bip86Spec.normalizeEvenY_even,
  ``Bip32PqLean.Bip86Spec.normalizeEvenY_sq_mod,
  ``Bip32PqLean.TranscriptFraming.absorbFrame_inj,
  ``Bip32PqLean.TranscriptFraming.squeeze_pow_disjoint,
  ``Bip32PqLean.TranscriptFraming.squeezePreimage_inj,
  ``Bip32PqLean.TranscriptFraming.powPreimage_inj,
  ``Bip32PqLean.TranscriptFraming.absorb_disjoint_from_squeeze_and_pow,
  ``Bip32PqLean.TranscriptFraming.sksStep_fits_single_sha256_block,
  ``Bip32PqLean.TranscriptFraming.sksInitPreimage_inj,
  ``Bip32PqLean.TranscriptFraming.sksStepPreimage_inj,
  ``Bip32PqLean.TranscriptFraming.sks_disjoint_from_squeeze_and_pow,
  ``Bip32PqLean.HvzkMask.whir_koala_hvzk_mask_perfect_hiding,
  ``Bip32PqLean.HvzkMask.whir_koala_fp5_hvzk_mask_perfect_hiding,
  ``Bip32PqLean.HvzkMask.whir_full_rank_mask_perfect_hiding,
  ``Bip32PqLean.HvzkMask.logup_cyclic_blind_cancels,
  ``Bip32PqLean.WhirSoundness.johnson_implies_capacity,
  ``Bip32PqLean.WhirSoundness.qrom_implies_classical,
  ``Bip32PqLean.WhirSoundness.roundQuerySound_qrom_joint_grover_johnson,
  ``Bip32PqLean.WhirSoundness.koala_fp5_classical128_clears_logup,
  ``Bip32PqLean.WhirSoundness.koala_fp5_qrom_grover_ceiling,
  ``Bip32PqLean.WhirSoundness.octopus_beats_naive,
  ``Bip32PqLean.WhirSoundness.samplePqJohnson100_sound_qrom,
  ``Bip32PqLean.WhirSoundness.samplePqJohnson100_sound_classical,
  ``Bip32PqLean.WhirSoundness.sampleClassicalJohnson128_sound,
  ``Bip32PqLean.WhirSoundness.sampleCapacity128_sound,
  ``Bip32PqLean.GeneratedCert.frontierPq100Johnson_sound,
  ``Bip32PqLean.GeneratedCert.frontierCl128Johnson_sound,
  ``Bip32PqLean.GeneratedCert.frontierCl128Capacity_sound,
  ``Bip32PqLean.GeneratedCert.e2eBip86Pq100Johnson_sound,
  ``Bip32PqLean.GeneratedCert.e2eBip86Cl128Johnson_sound,
  ``Bip32PqLean.GeneratedCert.e2eBip86Cl128Capacity_sound,
  ``Bip32PqLean.ZeroGapQrom.koala_subcoset_squaring_disjoint,
  ``Bip32PqLean.ZeroGapQrom.koala_reachable_201_exact_interactive_bounds,
  ``Bip32PqLean.ZeroGapQrom.koala_f6_xp_eq_x2,
  ``Bip32PqLean.ZeroGapQrom.koala_f6_rabin_irreducible,
  ``Bip32PqLean.ZeroGapQrom.koala_f7_xp_eq_const,
  ``Bip32PqLean.ZeroGapQrom.koala_f7_rabin_irreducible,
  ``Bip32PqLean.ZeroGapQrom.koala_f8_rabin_irreducible,
  ``Bip32PqLean.ZeroGapQrom.cfhl_work_depth_identity,
  ``Bip32PqLean.ZeroGapQrom.parallel_grover_serial_minimizes_work,
  ``Bip32PqLean.ZeroGapQrom.k_branch_sks_total_work_equiv,
  ``Bip32PqLean.ZeroGapQrom.k_branch_depth_capped_exact,
  ``Bip32PqLean.ZeroGapQrom.pipelined_chain_strictly_worse_than_grover_for_T_ge_2,
  ``Bip32PqLean.ZeroGapQrom.protocol_2a_vtaa_strictly_dominated,
  ``Bip32PqLean.ZeroGapQrom.mixed_field_base_decomposition_saves_bytes,
  ``Bip32PqLean.ZeroGapQrom.state_salted_sks_single_block,
  ``Bip32PqLean.ZeroGapQrom.qrom_merkle_collision_regimes,
  ``Bip32PqLean.ZeroGapQrom.bchks25LineNum48_mono_n,
  ``Bip32PqLean.ZeroGapQrom.unified_cfhl_bchks_of_reduced,
  ``Bip32PqLean.ZeroGapQrom.zeroGapProtocolSound_of_check,
  ``Bip32PqLean.GeneratedCert.e2eBip86StrictMixedMc_zerogap_sound,
  ``Bip32PqLean.GeneratedCert.e2eBip86Nist64Q88_zerogap_sound,
  ``Bip32PqLean.GeneratedCert.e2eBip86Nist64Sha224_zerogap_sound,
  ``Bip32PqLean.GeneratedCert.reducedLog17Nist64_zerogap_sound,
  ``Bip32PqLean.GeneratedCert.reducedLog17Strict_zerogap_sound,
  ``Bip32PqLean.GeneratedCert.batch64Log22Nist64_zerogap_sound,
  ``Bip32PqLean.GeneratedCert.batch64Log22Strict_zerogap_sound,
  ``Bip32PqLean.ShaBitGkr.b1_poly_exact,
  ``Bip32PqLean.ShaBitGkr.b2_poly_exact,
  ``Bip32PqLean.ShaBitGkr.b0_linear_exact,
  ``Bip32PqLean.ShaBitGkr.range8_zero_iff,
  ``Bip32PqLean.ShaBitGkr.top_limb_truncation_sound,
  ``Bip32PqLean.ShaBitGkr.bitgkr_gates_exact,
  ``Bip32PqLean.ShaBitGkr.sha_3bit_carry_no_overflow,
  ``Bip32PqLean.ShaBitGkr.sc3_fusion_one_step_fold,
  ``Bip32PqLean.ShaBitGkr.mux_sel_exact,
  ``Bip32PqLean.ShaBitGkr.subcube_perm10_bijective,
  ``Bip32PqLean.ShaBitGkr.claim_v3_reduced_disjoint_from_full_zk
]

#print axioms Bip32PqLean.Secp256k1.secp_p_eq_formula
#print axioms Bip32PqLean.Secp256k1.generator_on_curve
#print axioms Bip32PqLean.Secp256k1.evalLimbs16_lt_256
#print axioms Bip32PqLean.Secp256k1.mod_mul_witness_sound
#print axioms Bip32PqLean.Secp256k1.chord_slope_unique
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
#print axioms Bip32PqLean.KoalaBear.koala_fp5_frob1_exact
#print axioms Bip32PqLean.KoalaBear.koala_fp5_frob2_exact
#print axioms Bip32PqLean.KoalaBear.koala_fp5_rabin_irreducible
#print axioms Bip32PqLean.Primality.koala_p_prime
#print axioms Bip32PqLean.Primality.secp_n_prime
#print axioms Bip32PqLean.Primality.secp_p_prime
#print axioms Bip32PqLean.LogUpGkr.logup_gkr_4ary_gate_exact
#print axioms Bip32PqLean.LogUpGkr.logup_gkr_5ary_gate_exact
#print axioms Bip32PqLean.LogUpGkr.logup_gkr_nonzero_denom_4
#print axioms Bip32PqLean.LogUpGkr.logup_gkr_nonzero_denom_5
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
#print axioms Bip32PqLean.SparseBase4.sha512_rot_pair_fusion_exact
#print axioms Bip32PqLean.SparseBase4.sha512_sigma0_h27_fusion_exact
#print axioms Bip32PqLean.SparseBase4.sha512_lower_sigma0_h17_fusion_exact
#print axioms Bip32PqLean.Bip86Spec.evalLimbs_extractWindows_8x32
#print axioms Bip32PqLean.Bip86Spec.offset_cancels_exact
#print axioms Bip32PqLean.Bip86Spec.offset_window_no_self_or_neg
#print axioms Bip32PqLean.Bip86Spec.offset_cancels_32_windows
#print axioms Bip32PqLean.Bip86Spec.normalizeEvenY_even
#print axioms Bip32PqLean.Bip86Spec.normalizeEvenY_sq_mod
#print axioms Bip32PqLean.TranscriptFraming.absorbFrame_inj
#print axioms Bip32PqLean.TranscriptFraming.squeeze_pow_disjoint
#print axioms Bip32PqLean.TranscriptFraming.squeezePreimage_inj
#print axioms Bip32PqLean.TranscriptFraming.powPreimage_inj
#print axioms Bip32PqLean.TranscriptFraming.absorb_disjoint_from_squeeze_and_pow
#print axioms Bip32PqLean.TranscriptFraming.sksStep_fits_single_sha256_block
#print axioms Bip32PqLean.TranscriptFraming.sksInitPreimage_inj
#print axioms Bip32PqLean.TranscriptFraming.sksStepPreimage_inj
#print axioms Bip32PqLean.TranscriptFraming.sks_disjoint_from_squeeze_and_pow
#print axioms Bip32PqLean.HvzkMask.whir_koala_hvzk_mask_perfect_hiding
#print axioms Bip32PqLean.HvzkMask.whir_koala_fp5_hvzk_mask_perfect_hiding
#print axioms Bip32PqLean.HvzkMask.whir_full_rank_mask_perfect_hiding
#print axioms Bip32PqLean.HvzkMask.logup_cyclic_blind_cancels
#print axioms Bip32PqLean.WhirSoundness.johnson_implies_capacity
#print axioms Bip32PqLean.WhirSoundness.qrom_implies_classical
#print axioms Bip32PqLean.WhirSoundness.roundQuerySound_qrom_joint_grover_johnson
#print axioms Bip32PqLean.WhirSoundness.koala_fp5_classical128_clears_logup
#print axioms Bip32PqLean.WhirSoundness.koala_fp5_qrom_grover_ceiling
#print axioms Bip32PqLean.WhirSoundness.octopus_beats_naive
#print axioms Bip32PqLean.WhirSoundness.samplePqJohnson100_sound_qrom
#print axioms Bip32PqLean.WhirSoundness.samplePqJohnson100_sound_classical
#print axioms Bip32PqLean.WhirSoundness.sampleClassicalJohnson128_sound
#print axioms Bip32PqLean.WhirSoundness.sampleCapacity128_sound
#print axioms Bip32PqLean.GeneratedCert.frontierPq100Johnson_sound
#print axioms Bip32PqLean.GeneratedCert.frontierCl128Johnson_sound
#print axioms Bip32PqLean.GeneratedCert.frontierCl128Capacity_sound
#print axioms Bip32PqLean.GeneratedCert.e2eBip86Pq100Johnson_sound
#print axioms Bip32PqLean.GeneratedCert.e2eBip86Cl128Johnson_sound
#print axioms Bip32PqLean.GeneratedCert.e2eBip86Cl128Capacity_sound
#print axioms Bip32PqLean.ZeroGapQrom.koala_subcoset_squaring_disjoint
#print axioms Bip32PqLean.ZeroGapQrom.koala_reachable_201_exact_interactive_bounds
#print axioms Bip32PqLean.ZeroGapQrom.koala_f6_xp_eq_x2
#print axioms Bip32PqLean.ZeroGapQrom.koala_f6_rabin_irreducible
#print axioms Bip32PqLean.ZeroGapQrom.koala_f7_xp_eq_const
#print axioms Bip32PqLean.ZeroGapQrom.koala_f7_rabin_irreducible
#print axioms Bip32PqLean.ZeroGapQrom.koala_f8_rabin_irreducible
#print axioms Bip32PqLean.ZeroGapQrom.cfhl_work_depth_identity
#print axioms Bip32PqLean.ZeroGapQrom.parallel_grover_serial_minimizes_work
#print axioms Bip32PqLean.ZeroGapQrom.k_branch_sks_total_work_equiv
#print axioms Bip32PqLean.ZeroGapQrom.k_branch_depth_capped_exact
#print axioms Bip32PqLean.ZeroGapQrom.pipelined_chain_strictly_worse_than_grover_for_T_ge_2
#print axioms Bip32PqLean.ZeroGapQrom.protocol_2a_vtaa_strictly_dominated
#print axioms Bip32PqLean.ZeroGapQrom.mixed_field_base_decomposition_saves_bytes
#print axioms Bip32PqLean.ZeroGapQrom.state_salted_sks_single_block
#print axioms Bip32PqLean.ZeroGapQrom.qrom_merkle_collision_regimes
#print axioms Bip32PqLean.ZeroGapQrom.bchks25LineNum48_mono_n
#print axioms Bip32PqLean.ZeroGapQrom.unified_cfhl_bchks_of_reduced
#print axioms Bip32PqLean.ZeroGapQrom.zeroGapProtocolSound_of_check
#print axioms Bip32PqLean.GeneratedCert.e2eBip86StrictMixedMc_zerogap_sound
#print axioms Bip32PqLean.GeneratedCert.e2eBip86Nist64Q88_zerogap_sound
#print axioms Bip32PqLean.GeneratedCert.e2eBip86Nist64Sha224_zerogap_sound
#print axioms Bip32PqLean.GeneratedCert.reducedLog17Nist64_zerogap_sound
#print axioms Bip32PqLean.GeneratedCert.reducedLog17Strict_zerogap_sound
#print axioms Bip32PqLean.GeneratedCert.batch64Log22Nist64_zerogap_sound
#print axioms Bip32PqLean.GeneratedCert.batch64Log22Strict_zerogap_sound
#print axioms Bip32PqLean.ShaBitGkr.b1_poly_exact
#print axioms Bip32PqLean.ShaBitGkr.b2_poly_exact
#print axioms Bip32PqLean.ShaBitGkr.b0_linear_exact
#print axioms Bip32PqLean.ShaBitGkr.range8_zero_iff
#print axioms Bip32PqLean.ShaBitGkr.top_limb_truncation_sound
#print axioms Bip32PqLean.ShaBitGkr.bitgkr_gates_exact
#print axioms Bip32PqLean.ShaBitGkr.sha_3bit_carry_no_overflow
#print axioms Bip32PqLean.ShaBitGkr.sc3_fusion_one_step_fold
#print axioms Bip32PqLean.ShaBitGkr.mux_sel_exact
#print axioms Bip32PqLean.ShaBitGkr.subcube_perm10_bijective
#print axioms Bip32PqLean.ShaBitGkr.claim_v3_reduced_disjoint_from_full_zk
