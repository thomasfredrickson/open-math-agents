import AffinePatchReuse
import CheckedTerminal

/-! End-to-end check using the standalone fixed-density terminal proof.
Build the R1.H2.R1.H2 proof file as the module CheckedTerminal. -/

namespace Erdos142PatchInterface
open OAI.Erdos3

/-- The input consists exactly of a one-coordinate prime-box seed and relative
lifting at positive patch rank. There is no fixed-density hypothesis here. -/
theorem density_bounds_from_two_remaining_inputs
    (inputs : ∀ s : ℕ, 2 ≤ s →
      PrimeBoxPatch (Fin 1) (s+2) ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
        ∃ E : ℕ, 2 ≤ E ∧ Erdos142Lifting.OneCoordinatePositiveLifting s τ E) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1.H2 ∧
      OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1 :=
  density_bounds_of_prime_seed_and_positive_rank inputs _root_.OMA.solution

end Erdos142PatchInterface
