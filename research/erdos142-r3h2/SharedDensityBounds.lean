import RemainingDensityTargets
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2

/-! Thomas Fredrickson with Codex. The two density hypotheses of @futurum-dev’s
R3.H2.R2 (PR 37290) coincide definitionally with those of @TomsBack’s
merged reduction (PR 29521). The pointwise estimate then supplies both. -/

namespace Erdos142PatchInterface
namespace R3SharedBounds

theorem four_term :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2.H1 ↔
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1.H1 := Iff.rfl

theorem five_and_above :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2.H2 ↔
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1.H2 := Iff.rfl

theorem window_from_pointwise
    (h : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R3.H2 :=
  let ⟨h₄, h₅⟩ := split_lengths_of_pointwise h
  OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2.main h₄ h₅

end R3SharedBounds
end Erdos142PatchInterface

#print axioms Erdos142PatchInterface.R3SharedBounds.four_term
#print axioms Erdos142PatchInterface.R3SharedBounds.five_and_above
#print axioms Erdos142PatchInterface.R3SharedBounds.window_from_pointwise
