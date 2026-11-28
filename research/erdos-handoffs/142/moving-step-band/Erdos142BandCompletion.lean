import Erdos142StepDigits

/-! Complete the packing with steps in the same moving additive band.
    Adapted from the verified Erdos142CoveredPacking construction. -/
open Finset Erdos142 ShortTriples SharedBlocker BlockerDistribution
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace StepBands

private theorem horizontal {t s d x : ℕ} :
    x∈triple (t+5*s) (5*d) ↔ ∃ y∈triple s d, x=t+5*y := by
  simp only [triple,mem_insert,mem_singleton]
  constructor
  · rintro (h|h|h)
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr (Or.inl rfl),by omega⟩
    · exact ⟨_,Or.inr (Or.inr rfl),by omega⟩
  · rintro ⟨y,h,hx⟩; rcases h with h|h|h <;> omega

/-- The new occupied set is exactly the union of its displayed triples. Horizontal
    triples reproduce the input. Each remaining occupied point starts a triple of step 5X+1. -/
theorem complete_band {k N L N' L' t X W : ℕ} {P : Finset Index} {S : Finset ℕ}
    {s d : Index → ℕ} (hk : 4≤k) (pack : Pack k N L P S s d)
    (band : ∀ p∈P, X≤d p ∧ d p≤X+W) (hstep : 5*(X+W)+1≤L')
    (hleft : k*L'+1≤t) (hright : t+5*N+2*(5*X+1)≤N'-k*L') :
    ∃ (Q : Finset FullIndex) (s' d' : FullIndex → ℕ),
      let U := Q.biUnion (fun i => triple (s' i) (d' i))
      Pack k N' L' Q U s' d' ∧ (∀ i∈Q, 5*X ≤ d' i ∧ d' i ≤ 5*X+5*W+1) ∧ Q.card≤P.card+S.card ∧
      ∀ F, Legal k N' Q U s' d' F → ∃ f, Legal k N P S s d f ∧
        ∀ T, (heavy P f T).card ≤ (heavy Q F T).card := by
  classical
  let core := P.biUnion (fun i => triple (s i) (d i))
  let V := S \ core
  let Q := P.disjSum V
  let s' : FullIndex → ℕ := Sum.elim (fun i => t+5*s i) (fun v => t+5*v)
  let d' : FullIndex → ℕ := Sum.elim (fun i => 5*d i) (fun _ => 5*X+1)
  let tile (i : FullIndex) := triple (s' i) (d' i)
  let U := Q.biUnion tile
  let parent : FullIndex → Finset ℕ := Sum.elim (fun i => triple (s i) (d i)) (fun v => {v})
  have inS (i) (hi : i∈Q) : parent i ⊆ S := by
    cases i with
    | inl i => exact pack.occupied i (inl_mem_disjSum.mp hi)
    | inr v =>
      exact singleton_subset_iff.mpr (mem_sdiff.mp (inr_mem_disjSum.mp hi)).1
  have parent_disjoint : (Q:Set FullIndex).PairwiseDisjoint parent := by
    intro i hi j hj hn
    cases i with
    | inl i =>
      have hi' := inl_mem_disjSum.mp hi
      cases j with
      | inl j => exact pack.disjoint hi' (inl_mem_disjSum.mp hj) (fun he => hn (congrArg Sum.inl he))
      | inr v =>
        exact disjoint_left.mpr fun x hx hv => (mem_sdiff.mp (inr_mem_disjSum.mp hj)).2
          ((mem_singleton.mp hv : x=v) ▸ mem_biUnion.mpr ⟨i,hi',hx⟩)
    | inr v =>
      have hv := mem_sdiff.mp (inr_mem_disjSum.mp hi)
      cases j with
      | inl i =>
        exact disjoint_left.mpr fun x hx h => hv.2
          ((mem_singleton.mp hx : x=v) ▸ mem_biUnion.mpr ⟨i,inl_mem_disjSum.mp hj,h⟩)
      | inr w =>
        exact disjoint_left.mpr fun x hx hx' => hn (congrArg Sum.inr
          ((mem_singleton.mp hx).symm.trans (mem_singleton.mp hx')))
  have digit (i : FullIndex) (x : ℕ) (hx : x∈tile i) :
      ∃ y∈parent i, ∃ l≤2, x=t+5*y+l*(5*X+1) := by
    cases i with
    | inl i =>
      obtain ⟨y,hy,he⟩ := horizontal.mp hx
      exact ⟨y,hy,0,by decide,by omega⟩
    | inr v =>
      change x∈triple (t+5*v) (5*X+1) at hx
      simp only [triple,mem_insert,mem_singleton] at hx
      refine ⟨v,mem_singleton_self _,?_⟩
      rcases hx with h|h|h
      · exact ⟨0,by decide,by omega⟩
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨2,by decide,by omega⟩
  have base (y) (hy : y∈S) : t+5*y∈U := by
    by_cases h : y∈core
    · obtain ⟨i,hi,hy'⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨Sum.inl i,inl_mem_disjSum.mpr hi,horizontal.mpr ⟨_,hy',rfl⟩⟩
    · exact mem_biUnion.mpr ⟨Sum.inr y,inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨hy,h⟩),
        (by change t+5*y∈triple (t+5*y) (5*X+1); simp [triple])⟩
  have rangeFree : ((range 3 : Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨z,e,he,all⟩
    have := mem_range.mp (all 3 (by omega))
    omega
  refine ⟨Q,s',d',⟨?_,?_,?_,?_,?_⟩,?_,by
    change (P.disjSum V).card ≤ P.card+S.card
    rw [card_disjSum]; exact Nat.add_le_add_left (card_le_card sdiff_subset) _,?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,l,hl,rfl⟩ := digit i x hx
    have hb := mem_Icc.mp (pack.interior (inS i hi hy))
    have bound := Nat.mul_le_mul_right (5*X+1) hl
    apply mem_Icc.mpr; omega
  · apply (apFree_iff (by omega)).mpr
    rintro ⟨z,e,he,hAP⟩
    have reps (v : Fin k) : ∃ y∈S, ∃ l∈range 3, z+v.val*e=t+5*y+l*(5*X+1) := by
      obtain ⟨i,hi,hm⟩ := mem_biUnion.mp (hAP v.val v.isLt)
      obtain ⟨y,hy,l,hl,eq⟩ := digit i _ hm
      exact ⟨y,inS i hi hy,l,mem_range.mpr (by omega),eq⟩
    choose y hy l hl eq using reps
    have mid (i : ℕ) (hi : i+2<k) :
        l ⟨i,by omega⟩+l ⟨i+2,hi⟩=l ⟨i+1,by omega⟩+l ⟨i+1,by omega⟩ ∧
        y ⟨i,by omega⟩+y ⟨i+2,hi⟩=y ⟨i+1,by omega⟩+y ⟨i+1,by omega⟩ := by
      let a : Fin k := ⟨i,by omega⟩
      let b : Fin k := ⟨i+1,by omega⟩
      let c : Fin k := ⟨i+2,hi⟩
      have ea := eq a; have eb := eq b; have ec := eq c
      change z+i*e=_ at ea
      change z+(i+1)*e=_ at eb
      change z+(i+2)*e=_ at ec
      have la := mem_range.mp (hl a); have lb := mem_range.mp (hl b); have lc := mem_range.mp (hl c)
      have split := BlockerChoices.split_digits (V:=5) (show l a+l c<5 by omega)
        (show l b+l b<5 by omega)
        (show l a+l c+5*(y a+y c+X*(l a+l c))=l b+l b+5*(y b+y b+X*(l b+l b))
          by nlinarith only [ea,eb,ec])
      have sy : y a+y c=y b+y b := by have h := split.2; rw [split.1] at h; omega
      exact And.intro split.1 sy
    have ey := rigid (by omega) pack.free y hy fun i hi => (mid i hi).2
    have el := rigid (by omega) rangeFree l hl fun i hi => (mid i hi).1
    let a : Fin k := ⟨0,by omega⟩
    let b : Fin k := ⟨1,by omega⟩
    have eu := eq a; have ev := eq b
    rw [show y b=y a from ey b,show l b=l a from el b] at ev
    change z+0*e=_ at eu
    change z+1*e=_ at ev
    omega
  · intro i hi
    cases i with
    | inl i =>
      have h := inl_mem_disjSum.mp hi
      have b := band i h
      exact ⟨Nat.mul_pos (by decide) (pack.steps i h).1,by change 5*d i≤L'; omega⟩
    | inr _ => exact ⟨by change 0<5*X+1; omega,by change 5*X+1≤L'; omega⟩
  · intro i hi x hx
    exact mem_biUnion.mpr ⟨i,hi,hx⟩
  · intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,l,hl,he⟩ := digit i x hx
    obtain ⟨z,hz,v,hv,he'⟩ := digit j x hx'
    have split := BlockerChoices.split_digits (V:=5) (show l<5 by omega) (show v<5 by omega)
      (show l+5*(y+X*l)=v+5*(z+X*v) by nlinarith only [he,he'])
    have eq : y=z := by have e := split.2; rw [split.1] at e; omega
    exact disjoint_left.mp (parent_disjoint hi hj hn) hy (eq ▸ hz)
  · intro i hi
    cases i with
    | inl i =>
      have b := band i (inl_mem_disjSum.mp hi)
      change 5*X≤5*d i ∧ 5*d i≤5*X+5*W+1
      omega
    | inr _ => change 5*X≤5*X+1 ∧ 5*X+1≤5*X+5*W+1; omega
  · intro F hF
    let f (p : Index) := (F (.inl p)-t)/5
    have old (p) (hp : p∈P) : f p ∈ Icc 1 N ∧ f p∉S ∧ CanBlock k (f p) (s p,d p) ∧
        F (.inl p)=t+5*f p := by
      obtain ⟨_,missing,b,u,i,hu,hi,hs,hx⟩ := hF (.inl p) (inl_mem_disjSum.mpr hp)
      change t+5*s p=b+u*(5*d p) at hs
      change F (.inl p)=b+i*(5*d p) at hx
      have hS := mem_Icc.mp (pack.interior (pack.occupied p hp
        (show s p∈triple (s p) (d p) by simp [triple])))
      have bu := Nat.mul_le_mul (show u≤k by omega) (pack.steps p hp).2
      have bi := Nat.mul_le_mul hi.le (pack.steps p hp).2
      let b0 := s p-u*d p
      let x0 := b0+i*d p
      have bs : s p=b0+u*d p := by dsimp [b0]; omega
      have form : F (.inl p)=t+5*x0 := by dsimp [x0]; nlinarith only [hs,hx,bs]
      have eq : f p=x0 := by dsimp [f]; rw [form]; omega
      rw [eq]
      exact ⟨mem_Icc.mpr (by dsimp [x0,b0]; omega),fun hm => missing (form ▸ base _ hm),
        ⟨b0,u,i,hu,hi,bs,rfl⟩,form⟩
    refine ⟨f,fun p hp => ⟨(old p hp).1,(old p hp).2.1,(old p hp).2.2.1⟩,?_⟩
    exact heavy_embed ⟨Sum.inl,Sum.inl_injective⟩ f F (fun x => t+5*x)
      (fun _ hp => inl_mem_disjSum.mpr hp) (fun p hp => (old p hp).2.2.2)

end StepBands
