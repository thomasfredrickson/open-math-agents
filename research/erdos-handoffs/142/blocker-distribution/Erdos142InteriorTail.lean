import Erdos142NoCarryPacking

/-! Quantitative lower bounds for the optimally assigned heavy tail. -/
open Finset Erdos142 ShortTriples SharedBlocker BlockerChoices Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace BlockerDistribution

abbrev Index := ℕ × (ℕ × ℕ)

/-- Replicate one two-hole pattern at each member of an arbitrary coarse k-free set. -/
theorem replicated_tail {a n N L B w t M : ℕ} {C A : Finset ℕ}
    (hA : A⊆range n) (hAf : ThreeAPFree (A:Set ℕ))
    (hC : C⊆Icc 1 M) (hCf : (C:Set ℕ).IsAPOfLengthFree (a+4))
    (hw : ∀ g∈sites a n A, g≤w) (hB : 2*w<B)
    (hleft : (a+4)*L+1≤t) (hright : t+B*M+w≤N-(a+4)*L)
    (hL : (radix a n)^2+radix a n*n≤L) :
    ∃ (S : Finset ℕ) (s d : Index → ℕ),
      Pack (a+4) N L (C ×ˢ (A ×ˢ A)) S s d ∧ S.card ≤ 2*(a+4)*(C ×ˢ (A ×ˢ A)).card ∧
      (∀ i ∈ C ×ˢ (A ×ˢ A), d i ≤ (radix a n)^2+radix a n*n) ∧
      ∀ (f : Index → ℕ), Legal (a+4) N (C ×ˢ (A ×ˢ A)) S s d f →
        ∀ T : ℕ, C.card*(A.card*A.card) ≤
          (heavy (C ×ˢ (A ×ˢ A)) f T).card + C.card*(2*A.card)*T := by
  classical
  let G := sites a n A
  let shift (b : ℕ) := t+B*b
  let S := C.biUnion (fun b => G.image (fun g => shift b+g))
  let start (p : ℕ×ℕ) := site a n (a+1) p
  let s (i : Index) := shift i.1+start i.2
  let d (i : Index) := step a n i.2
  have copy {b g} (hb : b∈C) (hg : g∈G) : shift b+g∈S :=
    mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨g,hg,rfl⟩⟩
  have decode {x b : ℕ} {p : ℕ×ℕ}
      (hx : x∈triple (shift b+start p) (step a n p)) :
      ∃ g∈triple (start p) (step a n p), x=shift b+g := by
    simp only [triple,mem_insert,mem_singleton] at hx ⊢
    rcases hx with h|h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr (Or.inl rfl),by omega⟩
    · exact ⟨_,Or.inr (Or.inr rfl),by omega⟩
  have steps (i : Index) (hi : i∈C ×ˢ (A ×ˢ A)) :
      0<d i ∧ d i ≤ (radix a n)^2+radix a n*n := by
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_product.mp hi).2
    exact step_bounds (a:=a) (p:=i.2) ⟨(mem_range.mp (hA hu)).le,(mem_range.mp (hA hv)).le⟩
  have sizeG : G.card ≤ (labels a).card*(A ×ˢ A).card := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun h (_ : h∈labels a) => card_image_le (s:=A ×ˢ A) (f:=site a n h))).trans (by simp)
  have lab : (labels a).card≤2*(a+4) := by
    have h := card_le_card (filter_subset _ (range (lengthIndex a+1)) : labels a ⊆ _)
    exact h.trans (by rw [card_range]; unfold lengthIndex; omega)
  have sizeS : S.card ≤ 2*(a+4)*(C ×ˢ (A ×ˢ A)).card := by
    have cap : S.card ≤ C.card*G.card := card_biUnion_le.trans
      ((sum_le_sum (fun b (_ : b∈C) => card_image_le (s:=G) (f:=fun g => shift b+g))).trans (by simp))
    have h := Nat.mul_le_mul_left C.card (sizeG.trans (Nat.mul_le_mul_right _ lab))
    rw [card_product C]; exact cap.trans (h.trans_eq (by ac_rfl))
  refine ⟨S,s,d,⟨?_,?_,?_,?_,?_⟩,sizeS,fun i hi => (steps i hi).2,?_⟩
  · intro x hx
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    have hh := Nat.mul_le_mul_left B (mem_Icc.mp (hC hb)).2
    have hg' := hw g hg
    exact mem_Icc.mpr (by dsimp [shift]; omega)
  · exact replicate_free (by omega) hB hw hCf (BlockerChoices.free hA hAf)
  · intro i hi
    exact ⟨(steps i hi).1,(steps i hi).2.trans hL⟩
  · intro i hi x hx
    obtain ⟨g,hg,rfl⟩ := decode hx
    exact copy (mem_product.mp hi).1 (occupied_tiles hA (mem_product.mp hi).2 hg)
  · intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨g,hg,eg⟩ := decode hxi
    obtain ⟨h,hh,eh⟩ := decode hxj
    have gi := hw _ (occupied_tiles hA (mem_product.mp hi).2 hg)
    have hj' := hw _ (occupied_tiles hA (mem_product.mp hj).2 hh)
    have eqb := split_digits (V:=B) (show g<B by omega) (show h<B by omega)
      (show g+B*i.1=h+B*j.1 by dsimp [shift] at eg eh; omega)
    have ne : i.2≠j.2 := fun he => hn (Prod.ext eqb.2 he)
    exact disjoint_left.mp (disjoint_tiles hA (mem_product.mp hi).2 (mem_product.mp hj).2 ne) hg (eqb.1 ▸ hh)
  · intro f legal T
    let H := A.image (leftHole a n) ∪ A.image (rightHole a n)
    let allH := (C ×ˢ H).image (fun p : ℕ×ℕ => shift p.1+p.2)
    have hc : H.card ≤ 2*A.card := (card_union_le ..).trans (by
      have h1 := card_image_le (s:=A) (f:=leftHole a n)
      have h2 := card_image_le (s:=A) (f:=rightHole a n)
      omega)
    have into (i : Index) (hi : i∈C ×ˢ (A ×ˢ A)) : f i∈allH := by
      obtain ⟨hb,hp⟩ := mem_product.mp hi
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      have hx := legal i hi
      have he := translated_choices hA (fun g hg => copy hb hg) hp hx.2.1 hx.2.2
      rcases he with he|he
      · exact mem_image.mpr ⟨(i.1,leftHole a n i.2.1),mem_product.mpr ⟨hb,mem_union_left _
          (mem_image.mpr ⟨_,hu,rfl⟩)⟩,he.symm⟩
      · exact mem_image.mpr ⟨(i.1,rightHole a n i.2.2),mem_product.mpr ⟨hb,mem_union_right _
          (mem_image.mpr ⟨_,hv,rfl⟩)⟩,he.symm⟩
    have ha := light_capacity _ f allH T into
    have hh : allH.card ≤ C.card*(2*A.card) :=
      card_image_le.trans ((card_product ..).le.trans (Nat.mul_le_mul_left _ hc))
    simp only [card_product] at ha
    exact ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_right T hh) _)

end BlockerDistribution
