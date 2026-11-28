import BeyondCutoffLifting
import LowerVariant

/-! Thomas Fredrickson (@thomasfredrickson) with Codex. The positive-rank
cutoff-window and mean-surplus cases narrow the lifting input to the checked
lower-variant bridge. The prime seed remains a separate input. -/

namespace Erdos142PatchInterface
open OAI.Erdos3 Erdos142Lifting

/-- The cutoff constants are chosen independently of the discount, the patch
rank, the density parameter and the length. -/
theorem lower_variant_of_prime_seed_and_beyond_cutoff :
    ∃ P K : ℕ → ℕ, (∀ s, 0 < P s ∧ 2 ≤ K s) ∧
      ((∀ s : ℕ, 2 ≤ s → PrimeBoxPatch (Fin 1) (s+2)) →
       (∀ s : ℕ, 2 ≤ s → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
         ∃ E : ℕ, K s ≤ E ∧ BeyondCutoffLifting s τ E (P s)) →
       type_of% @Erdos142.erdos_142.variants.lower) := by
  choose P K hP hK H using exists_positive_lifting_iff_beyond_cutoff
  refine ⟨P,K,fun s => ⟨hP s,hK s⟩,?_⟩
  intro seed lift
  apply lower_variant_of_prime_seed_and_uncontrolled_lifting
  intro s hs
  refine ⟨seed s hs,?_⟩
  intro τ hτ hhalf
  exact (exists_positive_lifting_iff_uncontrolled hτ.le hhalf).mp
    ((H s hτ.le hhalf).mpr (lift s hs τ hτ hhalf))

end Erdos142PatchInterface
