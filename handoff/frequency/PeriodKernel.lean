import PeriodPoint
import CommonCore
import Lean
/-! Offline replay of the compiled OpenAI proof. Each new theorem receives the real finite moment estimate and is checked again by the Lean kernel. Port and extraction by Thomas Fredrickson with Codex. -/
open Lean Meta Elab Command

private def specializePeriodProofs (pairs : List (Name × Name)) : MetaM Unit := do
  let mut seen : NameMap Name := {}
  seen := seen.insert `OAI.Erdos3.CyclicCrootSisask.exists_local_boosted_triple_almostPeriods `Erdos142Period.supplied
  for (oldName, newName) in pairs do
    let env ← getEnv
    let some (.thmInfo old) := env.checked.get.find? oldName | throwError "missing theorem {oldName}"
    withLocalDeclD `sample (mkConst `Erdos142Period.Input) fun h => do
      let value := old.value.replace fun e => match e with
        | .const c us => (seen.find? c).map fun r => mkApp (mkConst r us) h
        | _ => none
      let newTy ← mkForallFVars #[h] old.type
      let newVal ← mkLambdaFVars #[h] value
      addDecl (.thmDecl { name := newName, levelParams := old.levelParams, type := newTy, value := newVal })
    seen := seen.insert oldName newName

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  specializePeriodProofs [
    (`OAI.Erdos3.CyclicCrootSisask.exists_local_bohr_triple_almostPeriods_relative, `Erdos142PeriodDerived.OAI.Erdos3.CyclicCrootSisask.exists_local_bohr_triple_almostPeriods_relative),
    (`OAI.Erdos3.CyclicCrootSisask.exists_quartic_local_almostPeriods, `Erdos142PeriodDerived.OAI.Erdos3.CyclicCrootSisask.exists_quartic_local_almostPeriods),
    (`OAI.Erdos3.CyclicCrootSisask.exists_quartic_bogolyubov, `Erdos142PeriodDerived.OAI.Erdos3.CyclicCrootSisask.exists_quartic_bogolyubov),
    (`OAI.Erdos3.CyclicCrootSisask.exists_quartic_bogolyubov_progression, `Erdos142PeriodDerived.OAI.Erdos3.CyclicCrootSisask.exists_quartic_bogolyubov_progression),
    (`OAI.Erdos3.FreimanModel.exists_bounded_affine_box_of_cyclic_model, `Erdos142PeriodDerived.OAI.Erdos3.FreimanModel.exists_bounded_affine_box_of_cyclic_model),
    (`OAI.Erdos3.NativeRankRelation.CommonData.integer_graph_affine_model, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.integer_graph_affine_model),
    (`OAI.Erdos3.NativeRankRelation.CommonData.proper_integer_graph_affine_model, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.proper_integer_graph_affine_model),
    (`OAI.Erdos3.NativeRankRelation.CommonData.proper_affine_graph_recovery, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.proper_affine_graph_recovery),
    (`OAI.Erdos3.NativeRankRelation.CommonData.degreewise_proper_affine_recovery, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.degreewise_proper_affine_recovery),
    (`OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_recovery, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_recovery),
    (`OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_petal, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_petal),
    (`OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_orbit_family, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_orbit_family),
    (`OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_full_orbit_factorization, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_full_orbit_factorization),
    (`OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.exists_shared_free_lower_factorization, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.exists_shared_free_lower_factorization),
    (`OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.exists_correlated_lower_factorization, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.exists_correlated_lower_factorization),
    (`OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.has_correlated_affine_comparison, `Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.has_correlated_affine_comparison),
    (`OAI.Erdos3.exists_native_correlated_affine_comparison, `Erdos142PeriodDerived.OAI.Erdos3.exists_native_correlated_affine_comparison),
    (`OAI.Erdos3.exists_native_local_marked_family, `Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_marked_family),
    (`OAI.Erdos3.exists_native_local_induced_family, `Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_induced_family),
    (`OAI.Erdos3.exists_native_product_correlation, `Erdos142PeriodDerived.OAI.Erdos3.exists_native_product_correlation),
    (`OAI.Erdos3.exists_native_rank_descent, `Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_descent),
    (`OAI.Erdos3.exists_native_rank_zero_reduction, `Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_zero_reduction),
    (`OAI.Erdos3.exists_retained_inverse_intervals, `Erdos142PeriodDerived.OAI.Erdos3.exists_retained_inverse_intervals),
    (`OAI.Erdos3.exists_retained_target_cube_intervals, `Erdos142PeriodDerived.OAI.Erdos3.exists_retained_target_cube_intervals),
    (`OAI.Erdos3.exists_retained_sum_target_intervals, `Erdos142PeriodDerived.OAI.Erdos3.exists_retained_sum_target_intervals),
    (`OAI.Erdos3.exists_retained_cyclic_sum, `Erdos142PeriodDerived.OAI.Erdos3.exists_retained_cyclic_sum),
    (`OAI.Erdos3.exists_retained_mixed_pair_factors, `Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_pair_factors),
    (`OAI.Erdos3.exists_retained_mixed_sampled_exchange, `Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_sampled_exchange),
    (`OAI.Erdos3.exists_retained_mixed_cyclic_comparison, `Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_cyclic_comparison),
    (`OAI.Erdos3.exists_retained_mixed_original_integration, `Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_original_integration),
    (`OAI.Erdos3.exists_mixed_primitive_rows, `Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_rows),
    (`OAI.Erdos3.exists_mixed_residual_cross_rows, `Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_residual_cross_rows),
    (`OAI.Erdos3.exists_mixed_primitive_gowers, `Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_gowers),
    (`OAI.Erdos3.exists_mixed_primitive_correlation_large_modulus, `Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_correlation_large_modulus),
    (`OAI.Erdos3.exists_cyclicNativeInverse_step, `Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_step),
    (`OAI.Erdos3.exists_small_difference_graph_coordinates, `Erdos142PeriodDerived.OAI.Erdos3.exists_small_difference_graph_coordinates),
    (`OAI.Erdos3.exists_small_difference_graph_proper_coordinates, `Erdos142PeriodDerived.OAI.Erdos3.exists_small_difference_graph_proper_coordinates),
    (`OAI.Erdos3.exists_small_difference_graph_affine_coordinates, `Erdos142PeriodDerived.OAI.Erdos3.exists_small_difference_graph_affine_coordinates),
    (`OAI.Erdos3.exists_quadratic_affine_frequency_coordinates, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates),
    (`OAI.Erdos3.exists_quadratic_affine_frequency_coordinates_budget, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates_budget),
    (`OAI.Erdos3.exists_quadratic_local_frequency, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_local_frequency),
    (`OAI.Erdos3.exists_quadratic_bounded_mixed_correlation, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_bounded_mixed_correlation),
    (`OAI.Erdos3.exists_quadratic_native_mixed_correlation, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_native_mixed_correlation),
    (`OAI.Erdos3.exists_quadratic_fixed_mixed_correlation, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_fixed_mixed_correlation),
    (`OAI.Erdos3.exists_quadratic_corner_model, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_corner_model),
    (`OAI.Erdos3.exists_quadratic_reflected_model, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_reflected_model),
    (`OAI.Erdos3.exists_quadratic_cyclic_antisymmetric, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_cyclic_antisymmetric),
    (`OAI.Erdos3.exists_quadratic_antisymmetric_box, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_antisymmetric_box),
    (`OAI.Erdos3.exists_quadratic_pair_correlator, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_correlator),
    (`OAI.Erdos3.exists_quadratic_pair_step_drop, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_step_drop),
    (`OAI.Erdos3.exists_quadratic_pair_orbit_factors, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_orbit_factors),
    (`OAI.Erdos3.exists_quadratic_global_exchange, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_global_exchange),
    (`OAI.Erdos3.exists_quadratic_original_integration, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_original_integration),
    (`OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus, `Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus),
    (`OAI.Erdos3.exists_cyclicNativeInverse_two, `Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_two),
    (`OAI.Erdos3.exists_cyclicNativeInverse_add_two, `Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_add_two),
    (`OAI.Erdos3.exists_cyclicNativeInverse_positive, `Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_positive),
    (`OAI.Erdos3.exists_native_detector_of_gowers, `Erdos142PeriodDerived.OAI.Erdos3.exists_native_detector_of_gowers),
    (`OAI.Erdos3.PositiveShiftBasis.exists_testingFamily_native_detectors, `Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_testingFamily_native_detectors),
    (`OAI.Erdos3.PositiveShiftBasis.exists_bounded_testingFamily_native_detectors, `Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_testingFamily_native_detectors),
    (`OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction, `Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction),
    (`OAI.Erdos3.exists_cyclicShiftComparison_step, `Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_step),
    (`OAI.Erdos3.CyclicCrootSisask.exists_difference_event_almostPeriods_with_width, `Erdos142PeriodDerived.OAI.Erdos3.CyclicCrootSisask.exists_difference_event_almostPeriods_with_width),
    (`OAI.Erdos3.LocalConvolution.exists_sifted_almostPeriods, `Erdos142PeriodDerived.OAI.Erdos3.LocalConvolution.exists_sifted_almostPeriods),
    (`OAI.Erdos3.LocalConvolution.exists_smoothing_of_large_correlation_at_scale, `Erdos142PeriodDerived.OAI.Erdos3.LocalConvolution.exists_smoothing_of_large_correlation_at_scale),
    (`OAI.Erdos3.LocalConvolution.exists_unbalanced_bohr_second_moment_at_scale, `Erdos142PeriodDerived.OAI.Erdos3.LocalConvolution.exists_unbalanced_bohr_second_moment_at_scale),
    (`OAI.Erdos3.LocalConvolution.exists_small_scale_unbalanced_shape, `Erdos142PeriodDerived.OAI.Erdos3.LocalConvolution.exists_small_scale_unbalanced_shape),
    (`OAI.Erdos3.LocalConvolution.exists_small_scale_unbalanced_contraction, `Erdos142PeriodDerived.OAI.Erdos3.LocalConvolution.exists_small_scale_unbalanced_contraction),
    (`OAI.Erdos3.LocalConvolution.exists_unbalanced_independent_refinement, `Erdos142PeriodDerived.OAI.Erdos3.LocalConvolution.exists_unbalanced_independent_refinement),
    (`OAI.Erdos3.LocalConvolution.exists_parent_unbalanced_independent_refinement, `Erdos142PeriodDerived.OAI.Erdos3.LocalConvolution.exists_parent_unbalanced_independent_refinement),
    (`OAI.Erdos3.CellRefinement.capped_center_alternatives, `Erdos142PeriodDerived.OAI.Erdos3.CellRefinement.capped_center_alternatives),
    (`OAI.Erdos3.CellRefinement.exists_capped_parent_refinement, `Erdos142PeriodDerived.OAI.Erdos3.CellRefinement.exists_capped_parent_refinement),
    (`OAI.Erdos3.CellRefinement.capped_parent_bound_of_children, `Erdos142PeriodDerived.OAI.Erdos3.CellRefinement.capped_parent_bound_of_children),
    (`OAI.Erdos3.CellRefinement.bilinear_refinement_step, `Erdos142PeriodDerived.OAI.Erdos3.CellRefinement.bilinear_refinement_step),
    (`OAI.Erdos3.CellRefinement.normalized_bilinear_refinement_step, `Erdos142PeriodDerived.OAI.Erdos3.CellRefinement.normalized_bilinear_refinement_step),
    (`OAI.Erdos3.CellRefinement.fixed_bilinear_refinement_step, `Erdos142PeriodDerived.OAI.Erdos3.CellRefinement.fixed_bilinear_refinement_step),
    (`OAI.Erdos3.CellRefinement.bohr_refinement_iteration, `Erdos142PeriodDerived.OAI.Erdos3.CellRefinement.bohr_refinement_iteration),
    (`OAI.Erdos3.CellRefinement.exists_quantitative_bohr_bound, `Erdos142PeriodDerived.OAI.Erdos3.CellRefinement.exists_quantitative_bohr_bound),
    (`OAI.Erdos3.CellRefinement.exists_degree_one_bilinear_bound, `Erdos142PeriodDerived.OAI.Erdos3.CellRefinement.exists_degree_one_bilinear_bound),
    (`OAI.Erdos3.exists_degree_one_shift_comparison, `Erdos142PeriodDerived.OAI.Erdos3.exists_degree_one_shift_comparison),
    (`OAI.Erdos3.exists_degree_one_cyclicShiftComparison, `Erdos142PeriodDerived.OAI.Erdos3.exists_degree_one_cyclicShiftComparison),
    (`OAI.Erdos3.exists_cyclicShiftComparison_succ, `Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_succ),
    (`OAI.Erdos3.exists_cyclicShiftComparison_positive, `Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_positive),
    (`OAI.Erdos3.exists_cyclicShiftComparison_translated, `Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated)]
#print axioms Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated
