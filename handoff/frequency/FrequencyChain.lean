import FrequencyPoint
import Lean
/-! Offline replay of the compiled OpenAI proof. Each new theorem receives the real finite moment estimate and is checked again by the Lean kernel. Port and extraction by Thomas Fredrickson with Codex. -/
open Lean Meta Elab Command

private def specializeInverse (pairs : List (Name × Name)) : MetaM Unit := do
  let mut seen : NameMap Name := {}
  seen := seen.insert `OAI.Erdos3.exists_quadratic_local_frequency `Erdos142Frequency.point
  for (oldName, newName) in pairs do
    let env ← getEnv
    let some (.thmInfo old) := env.checked.get.find? oldName | throwError "missing theorem {oldName}"
    withLocalDeclD `sample (mkConst `Erdos142Frequency.Input) fun h => do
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
    (`OAI.Erdos3.exists_quadratic_bounded_mixed_correlation, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_bounded_mixed_correlation),
    (`OAI.Erdos3.exists_quadratic_native_mixed_correlation, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_native_mixed_correlation),
    (`OAI.Erdos3.exists_quadratic_fixed_mixed_correlation, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_fixed_mixed_correlation),
    (`OAI.Erdos3.exists_quadratic_corner_model, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_corner_model),
    (`OAI.Erdos3.exists_quadratic_reflected_model, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_reflected_model),
    (`OAI.Erdos3.exists_quadratic_cyclic_antisymmetric, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_cyclic_antisymmetric),
    (`OAI.Erdos3.exists_quadratic_antisymmetric_box, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_antisymmetric_box),
    (`OAI.Erdos3.exists_quadratic_pair_correlator, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_pair_correlator),
    (`OAI.Erdos3.exists_quadratic_pair_step_drop, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_pair_step_drop),
    (`OAI.Erdos3.exists_quadratic_pair_orbit_factors, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_pair_orbit_factors),
    (`OAI.Erdos3.exists_quadratic_global_exchange, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_global_exchange),
    (`OAI.Erdos3.exists_quadratic_original_integration, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_original_integration),
    (`OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus, `Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus)]
#print axioms Erdos142FrequencyDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus
