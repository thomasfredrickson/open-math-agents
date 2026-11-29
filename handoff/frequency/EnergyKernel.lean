import EnergyPoint
import IntegralShift
import Lean
/-! Offline replay of the compiled OpenAI proof. Each new theorem receives the real finite moment estimate and is checked again by the Lean kernel. Port and extraction by Thomas Fredrickson with Codex. -/
open Lean Meta Elab Command

private def specializeEnergy (pairs : List (Name × Name)) : MetaM Unit := do
  let mut seen : NameMap Name := {}
  seen := seen.insert `OAI.Erdos3.BSG.exists_large_subset_small_difference `Erdos142Energy.point
  for (oldName, newName) in pairs do
    let env ← getEnv
    let some (.thmInfo old) := env.checked.get.find? oldName | throwError "missing theorem {oldName}"
    withLocalDeclD `sample (mkConst `Erdos142Energy.Input) fun h => do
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
  specializeEnergy [
    (`OAI.Erdos3.exists_large_graph_subset_small_difference, `Erdos142EnergyDerived.OAI.Erdos3.exists_large_graph_subset_small_difference),
    (`OAI.Erdos3.NativeRankRelation.CommonData.variable_graph_small_difference, `Erdos142EnergyDerived.OAI.Erdos3.NativeRankRelation.CommonData.variable_graph_small_difference),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.integer_graph_affine_model, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.integer_graph_affine_model),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.proper_integer_graph_affine_model, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.proper_integer_graph_affine_model),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.proper_affine_graph_recovery, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.proper_affine_graph_recovery),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.degreewise_proper_affine_recovery, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.degreewise_proper_affine_recovery),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_recovery, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_recovery),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_petal, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_petal),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_orbit_family, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_affine_orbit_family),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_full_orbit_factorization, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_shared_free_full_orbit_factorization),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.exists_shared_free_lower_factorization, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.exists_shared_free_lower_factorization),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.exists_correlated_lower_factorization, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.exists_correlated_lower_factorization),
    (`Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.has_correlated_affine_comparison, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.NativeRankRelation.CommonData.CoefficientBases.has_correlated_affine_comparison),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_native_correlated_affine_comparison, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_correlated_affine_comparison),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_marked_family, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_marked_family),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_induced_family, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_induced_family),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_product_correlation, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_product_correlation),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_descent, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_descent),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_zero_reduction, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_zero_reduction),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_inverse_intervals, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_inverse_intervals),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_target_cube_intervals, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_target_cube_intervals),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_sum_target_intervals, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_sum_target_intervals),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_cyclic_sum, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_cyclic_sum),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_pair_factors, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_pair_factors),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_sampled_exchange, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_sampled_exchange),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_cyclic_comparison, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_cyclic_comparison),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_original_integration, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_original_integration),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_rows, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_rows),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_residual_cross_rows, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_residual_cross_rows),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_gowers, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_gowers),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_correlation_large_modulus, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_correlation_large_modulus),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_step, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_step),
    (`OAI.Erdos3.exists_quadratic_frequency_small_difference, `Erdos142EnergyDerived.OAI.Erdos3.exists_quadratic_frequency_small_difference),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates_budget, `Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates_budget),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_local_frequency, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_local_frequency),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_bounded_mixed_correlation, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_bounded_mixed_correlation),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_native_mixed_correlation, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_native_mixed_correlation),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_fixed_mixed_correlation, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_fixed_mixed_correlation),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_corner_model, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_corner_model),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_reflected_model, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_reflected_model),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_cyclic_antisymmetric, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_cyclic_antisymmetric),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_antisymmetric_box, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_antisymmetric_box),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_correlator, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_correlator),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_step_drop, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_step_drop),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_orbit_factors, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_orbit_factors),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_global_exchange, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_global_exchange),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_original_integration, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_original_integration),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_two, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_two),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_add_two, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_add_two),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_positive, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_positive),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_detector_of_gowers, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_detector_of_gowers),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_testingFamily_native_detectors, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_testingFamily_native_detectors),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_testingFamily_native_detectors, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_testingFamily_native_detectors),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_step, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_step),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_succ, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_succ),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_positive, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_positive),
    (`Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated, `Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated)]
#print axioms Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated
