import FreimanPoint
import QuadraticLarge
import Lean
/-! Offline replay of the compiled OpenAI proof. Each new theorem receives the real finite moment estimate and is checked again by the Lean kernel. Port and extraction by Thomas Fredrickson with Codex. -/
open Lean Meta Elab Command

private def specializeInverse (pairs : List (Name × Name)) : MetaM Unit := do
  let mut seen : NameMap Name := {}
  seen := seen.insert `OAI.Erdos3.FreimanModel.exists_dense_cyclic_model_of_integer_vectors `Erdos142Freiman.point
  for (oldName, newName) in pairs do
    let env ← getEnv
    let some (.thmInfo old) := env.checked.get.find? oldName | throwError "missing theorem {oldName}"
    withLocalDeclD `sample (mkConst `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1) fun h => do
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
  specializeInverse [
    (`OAI.Erdos3.FreimanModel.exists_dense_cyclicProduct_integer_model, `Erdos142FreimanDerived.OAI.Erdos3.FreimanModel.exists_dense_cyclicProduct_integer_model),
    (`OAI.Erdos3.FreimanModel.exists_variableIntegerGraph_cyclic_model, `Erdos142FreimanDerived.OAI.Erdos3.FreimanModel.exists_variableIntegerGraph_cyclic_model),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_small_difference_graph_coordinates, `Erdos142FreimanDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_small_difference_graph_coordinates),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_small_difference_graph_proper_coordinates, `Erdos142FreimanDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_small_difference_graph_proper_coordinates),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_small_difference_graph_affine_coordinates, `Erdos142FreimanDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_small_difference_graph_affine_coordinates),
    (`Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates),
    (`Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates_budget, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates_budget),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_local_frequency, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_local_frequency),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_bounded_mixed_correlation, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_bounded_mixed_correlation),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_native_mixed_correlation, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_native_mixed_correlation),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_fixed_mixed_correlation, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_fixed_mixed_correlation),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_corner_model, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_corner_model),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_reflected_model, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_reflected_model),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_cyclic_antisymmetric, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_cyclic_antisymmetric),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_antisymmetric_box, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_antisymmetric_box),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_correlator, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_correlator),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_step_drop, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_step_drop),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_orbit_factors, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_orbit_factors),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_global_exchange, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_global_exchange),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_original_integration, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_original_integration),
    (`Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus, `Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus),
    (`Erdos142Quadratic.large, `Erdos142FreimanDerived.Erdos142Quadratic.large)]
#print axioms Erdos142FreimanDerived.Erdos142Quadratic.large
