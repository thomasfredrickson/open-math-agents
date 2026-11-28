import GeometricScaleReuse
import CheckedThreeTerm
import CheckedPacking

/-! The exact three-term series proof from the registry supplies its
settled base case. It is imported with only its exported theorem renamed. -/

namespace Erdos142PatchInterface
open OAI.Erdos3

theorem reciprocal_set_of_two_remaining_inputs
    (inputs : ∀ s : ℕ, 2 ≤ s →
      PrimeBoxPatch (Fin 1) (s+2) ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
        ∃ E : ℕ, 2 ≤ E ∧ Erdos142Lifting.OneCoordinatePositiveLifting s τ E) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2.H1 :=
  reciprocal_set_of_two_inputs_and_three_term inputs Erdos142CheckedThreeTerm.solution

/-- This is the precise little-o lower variant of Erdős 142. The two
remaining patch hypotheses are delivered by the caller. -/
theorem lower_variant_of_two_remaining_inputs
    (inputs : ∀ s : ℕ, 2 ≤ s →
      PrimeBoxPatch (Fin 1) (s+2) ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
        ∃ E : ℕ, 2 ≤ E ∧ Erdos142Lifting.OneCoordinatePositiveLifting s τ E) :
    type_of% @Erdos142.erdos_142.variants.lower :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2.main
    (reciprocal_set_of_two_remaining_inputs inputs) Erdos142CheckedPacking.solution

end Erdos142PatchInterface
