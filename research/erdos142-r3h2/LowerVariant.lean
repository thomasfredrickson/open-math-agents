import FullReciprocalBranch
import RationalLifting

/-! Thomas Fredrickson with Codex. Compose the one-coordinate lifting split
with the checked branch reductions and their proved three-term cases. -/

namespace Erdos142PatchInterface
open OAI.Erdos3 Erdos142Lifting

/-- It suffices to produce the prime-box seed and to lift patches whose values
and first nonempty weight layer satisfy the exclusions in UncontrolledLayerLifting. -/
theorem lower_variant_of_prime_seed_and_uncontrolled_lifting
    (inputs : ∀ s : ℕ, 2 ≤ s →
      PrimeBoxPatch (Fin 1) (s+2) ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
        ∃ E : ℕ, 2 ≤ E ∧ UncontrolledLayerLifting s τ E) :
    type_of% @Erdos142.erdos_142.variants.lower := by
  apply lower_variant_of_two_remaining_inputs
  intro s hs
  obtain ⟨seed,lift⟩ := inputs s hs
  exact ⟨seed,fun τ hτ hhalf =>
    (exists_positive_lifting_iff_uncontrolled hτ.le hhalf).mpr (lift τ hτ hhalf)⟩

end Erdos142PatchInterface
