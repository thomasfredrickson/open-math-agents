import Erdos142HeavyH2

/-! Complete every occupied point to a disjoint triple while retaining a lower
    bound for every assignment on the original distinguished triples. -/
open Finset Filter Erdos142 ShortTriples SharedBlocker
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace BlockerDistribution

abbrev FullIndex := Index ⊕ ℕ

theorem heavy_embed {α β : Type} [DecidableEq α] [DecidableEq β] {P : Finset α} {Q : Finset β}
    (e : α ↪ β) (f : α → ℕ) (F : β → ℕ) (g : ℕ → ℕ)
    (he : ∀ p∈P, e p∈Q) (hf : ∀ p∈P, F (e p)=g (f p)) (T : ℕ) :
    (heavy P f T).card ≤ (heavy Q F T).card := by
  have fiber (p) (hp : p∈P) : load P f (f p) ≤ load Q F (F (e p)) := by
    apply card_le_card_of_injOn e
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨he x hx,by rw [hf x hx,hf p hp,hx']⟩
    · exact e.injective.injOn
  apply card_le_card_of_injOn e
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨he p hp,hp'.trans_le (fiber _ hp)⟩
  · exact e.injective.injOn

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
    triples reproduce the input. Each remaining occupied point starts a unit triple. -/
theorem complete_packing {k N L N' L' t : ℕ} {P : Finset Index} {S : Finset ℕ}
    {s d : Index → ℕ} (hk : 4≤k) (pack : Pack k N L P S s d)
    (hstep : ∀ p∈P, 5*d p≤L') (hpos : 1≤L')
    (hleft : k*L'+1≤t) (hright : t+5*N+2≤N'-k*L') :
    ∃ (Q : Finset FullIndex) (s' d' : FullIndex → ℕ),
      let U := Q.biUnion (fun i => triple (s' i) (d' i))
      Pack k N' L' Q U s' d' ∧ Q.card≤P.card+S.card ∧
      ∀ F, Legal k N' Q U s' d' F → ∃ f, Legal k N P S s d f ∧
        ∀ T, (heavy P f T).card ≤ (heavy Q F T).card := by
  classical
  let core := P.biUnion (fun i => triple (s i) (d i))
  let V := S \ core
  let Q := P.disjSum V
  let s' : FullIndex → ℕ := Sum.elim (fun i => t+5*s i) (fun v => t+5*v)
  let d' : FullIndex → ℕ := Sum.elim (fun i => 5*d i) (fun _ => 1)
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
      ∃ y∈parent i, ∃ l≤2, x=t+5*y+l := by
    cases i with
    | inl i =>
      obtain ⟨y,hy,he⟩ := horizontal.mp hx
      exact ⟨y,hy,0,by decide,by omega⟩
    | inr v =>
      change x∈triple (t+5*v) 1 at hx
      simp only [triple,mem_insert,mem_singleton] at hx
      refine ⟨v,mem_singleton_self _,?_⟩
      rcases hx with h|h|h
      · exact ⟨0,by decide,by omega⟩
      · exact ⟨1,by decide,h⟩
      · exact ⟨2,by decide,by omega⟩
  have base (y) (hy : y∈S) : t+5*y∈U := by
    by_cases h : y∈core
    · obtain ⟨i,hi,hy'⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨Sum.inl i,inl_mem_disjSum.mpr hi,horizontal.mpr ⟨_,hy',rfl⟩⟩
    · exact mem_biUnion.mpr ⟨Sum.inr y,inr_mem_disjSum.mpr (mem_sdiff.mpr ⟨hy,h⟩),
        (by change t+5*y∈triple (t+5*y) 1; simp [triple])⟩
  have rangeFree : ((range 3 : Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨z,e,he,all⟩
    have := mem_range.mp (all 3 (by omega))
    omega
  refine ⟨Q,s',d',⟨?_,?_,?_,?_,?_⟩,by
    change (P.disjSum V).card ≤ P.card+S.card
    rw [card_disjSum]; exact Nat.add_le_add_left (card_le_card sdiff_subset) _,?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,l,hl,rfl⟩ := digit i x hx
    have hb := mem_Icc.mp (pack.interior (inS i hi hy))
    apply mem_Icc.mpr; omega
  · have outer := replicate_free (t:=t) (B:=5) (w:=2) (by omega : 1<k) (by decide)
        (G:=range 3) (fun g hg => by have := mem_range.mp hg; omega) pack.free rangeFree
    intro A hsub hAP
    apply outer A _ hAP
    intro x hx
    obtain ⟨i,hi,htile⟩ := mem_biUnion.mp (hsub hx)
    obtain ⟨y,hy,l,hl,rfl⟩ := digit i x htile
    exact mem_biUnion.mpr ⟨y,inS i hi hy,mem_image.mpr ⟨l,mem_range.mpr (by omega),rfl⟩⟩
  · intro i hi
    cases i with
    | inl i =>
      have h := inl_mem_disjSum.mp hi
      exact ⟨Nat.mul_pos (by decide) (pack.steps i h).1,hstep i h⟩
    | inr _ => exact ⟨Nat.zero_lt_one,hpos⟩
  · intro i hi x hx
    exact mem_biUnion.mpr ⟨i,hi,hx⟩
  · intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,l,hl,he⟩ := digit i x hx
    obtain ⟨z,hz,v,hv,he'⟩ := digit j x hx'
    have eq : y=z := by omega
    exact disjoint_left.mp (parent_disjoint hi hj hn) hy (eq ▸ hz)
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

end BlockerDistribution
