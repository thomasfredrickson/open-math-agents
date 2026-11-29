import ScalarConsumer
import Lean
/-! Offline replay of the compiled OpenAI proof. Each new theorem receives the real finite moment estimate and is checked again by the Lean kernel. Port and extraction by Thomas Fredrickson with Codex. -/
open Lean Meta Elab Command

private def specializeInverse (pairs : List (Name × Name)) : MetaM Unit := do
  let mut seen : NameMap Name := {}
  seen := seen.insert `OAI.Erdos3.exists_cyclicNativeInverse_positive `Erdos142Scalar.nativePoint
  for (oldName, newName) in pairs do
    let env ← getEnv
    let some (.thmInfo old) := env.checked.get.find? oldName | throwError "missing theorem {oldName}"
    withLocalDeclD `sample (mkConst `Erdos142Scalar.Input) fun h => do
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
    (`OAI.Erdos3.exists_native_detector_of_gowers, `Erdos142ScalarDerived.OAI.Erdos3.exists_native_detector_of_gowers),
    (`OAI.Erdos3.PositiveShiftBasis.exists_testingFamily_native_detectors, `Erdos142ScalarDerived.OAI.Erdos3.PositiveShiftBasis.exists_testingFamily_native_detectors),
    (`OAI.Erdos3.PositiveShiftBasis.exists_bounded_testingFamily_native_detectors, `Erdos142ScalarDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_testingFamily_native_detectors),
    (`OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction, `Erdos142ScalarDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction),
    (`OAI.Erdos3.exists_cyclicShiftComparison_step, `Erdos142ScalarDerived.OAI.Erdos3.exists_cyclicShiftComparison_step),
    (`OAI.Erdos3.exists_cyclicShiftComparison_succ, `Erdos142ScalarDerived.OAI.Erdos3.exists_cyclicShiftComparison_succ),
    (`OAI.Erdos3.exists_cyclicShiftComparison_positive, `Erdos142ScalarDerived.OAI.Erdos3.exists_cyclicShiftComparison_positive),
    (`OAI.Erdos3.exists_cyclicShiftComparison_translated, `Erdos142ScalarDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated)]
#print axioms Erdos142ScalarDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated
