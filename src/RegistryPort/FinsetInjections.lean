import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/- Backport of Mathlib at d13f23b723b8, Algebra/Order/BigOperators/Group/Finset.lean
and GroupWithZero/Finset.lean. Released under the Apache License 2.0.
The registry uses the earlier prime-suffixed names for the ordered-monoid lemmas. -/
namespace Finset

variable {ι α N : Type*}

@[to_additive]
theorem prod_le_prod_of_injOn [CommMonoid N] [Preorder N] [DecidableEq α] [MulLeftMono N]
    {f : ι → N} {g : α → N} {s : Finset ι} {t : Finset α} (e : ι → α)
    (he : Set.InjOn e s) (ht : image e s ⊆ t) (h : ∀ i ∈ s, f i ≤ g (e i))
    (hg : ∀ a ∈ t, a ∉ image e s → 1 ≤ g a) :
    ∏ i ∈ s, f i ≤ ∏ a ∈ t, g a := by
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le' ht hg)
  rw [prod_image he]
  exact prod_le_prod' h

theorem prod_le_prod_of_injOn₀ [CommMonoidWithZero N] [Preorder N] [ZeroLEOneClass N]
    [PosMulMono N] [DecidableEq α] {f : ι → N} {g : α → N} {s : Finset ι} {t : Finset α}
    (e : ι → α) (he : Set.InjOn e s) (ht : image e s ⊆ t) (h : ∀ i ∈ s, f i ≤ g (e i))
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ a ∈ t, a ∉ image e s → 1 ≤ g a) :
    ∏ i ∈ s, f i ≤ ∏ a ∈ t, g a := by
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le ht ?_ hg)
  · rw [prod_image he]
    exact prod_le_prod hf0 h
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact (hf0 a ha).trans (h a ha)

end Finset
