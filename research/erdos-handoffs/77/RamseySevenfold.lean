import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# A seven-column construction for diagonal Ramsey numbers

For q ≥ 3, this file proves 7 (R(q+1,q+1) − 1) ≤ R(2q+1,2q+1) − 1
with the pinned Formal Conjectures definition of diagonalRamsey.
The construction works over any finite graph. Column pairs at cyclic distance
1 are red on unequal labels, pairs at distance 2 are all blue, and pairs at
distance 3 are red on equal labels or edges of the inner graph.
-/

namespace RamseyProducts
open SimpleGraph Finset
variable {V W : Type*}

/-- Vertices retained in a product after restricting each column separately. -/
noncomputable def columns (s : Finset V) (f : V → Finset W) : Finset (V × W) := by
  classical
  exact s.biUnion (fun a ↦ {a} ×ˢ f a)

@[simp] theorem mem_columns {s : Finset V} {f : V → Finset W} {x : V × W} :
    x ∈ columns s f ↔ x.1 ∈ s ∧ x.2 ∈ f x.1 := by
  classical
  rcases x with ⟨a, b⟩
  simp [columns]

theorem card_columns (s : Finset V) (f : V → Finset W) :
    (columns s f).card = ∑ a ∈ s, (f a).card := by
  classical
  unfold columns
  rw [card_biUnion]
  · simp
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact hab ((mem_singleton.mp (mem_product.mp ha).1).symm.trans
      (mem_singleton.mp (mem_product.mp hb).1))


end RamseyProducts

/-! The finite support lemmas in the universal seven-column doubling proof.
They depend only on the cycle of seven columns, not on the inner graph or cap. -/
namespace SevenSupports
open Finset
abbrev I := Fin 7
def d (i j : I) : ℕ := min (i-j).val (j-i).val
def redOK (s : Finset I) : Prop := ∀ i ∈ s, ∀ j ∈ s, d i j ≠ 2
def blueOK (s : Finset I) : Prop :=
  ∀ i : I, ¬ (i ∈ s ∧ i + 1 ∈ s ∧ i + 2 ∈ s ∧ i + 3 ∈ s)

def oneBucket (s a : Finset I) : Prop :=
  a.card ≤ 1 ∨ (∃ i j : I, a = {i,j} ∧ d i j = 3) ∨
    (a.card ≤ 3 ∧ ∀ i ∈ a, i + 1 ∈ s ∨ i-1 ∈ s)

instance (s : Finset I) : Decidable (redOK s) := by unfold redOK; infer_instance
instance (s : Finset I) : Decidable (blueOK s) := by unfold blueOK; infer_instance
instance (s a : Finset I) : Decidable (oneBucket s a) := by unfold oneBucket; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem red_support : ∀ s : Finset I, redOK s → s.card ≤ 2 ∨
    ∃ i j k : I, s = {i,j,k} ∧ d i j = 1 ∧ d i k = 3 ∧ d j k = 3 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem blue_partition : ∀ s : Finset I, blueOK s →
    ∃ a ∈ s.powerset, oneBucket s a ∧ oneBucket s (s \ a) := by
  decide +kernel

end SevenSupports

/-! Size bounds for arbitrary collections of labels in seven columns.
The hypotheses are the local consequences of the seven-column edge rule.
The proof is uniform in the homogeneous-set cap and the type of labels. -/
namespace SevenBounds
open Finset SevenSupports

private def active (w : I → ℕ) : Finset I := univ.filter (fun i => 0 < w i)

private theorem sum_active (w : I → ℕ) : ∑ i ∈ active w, w i = ∑ i, w i := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  simpa [active] using hi

private theorem weight_budget (q : ℕ) (w : I → ℕ) (a : Finset I) (hq : 3 ≤ q)
    (bucket : oneBucket (active w) a)
    (single : ∀ i, w i ≤ q)
    (pair : ∀ i j, d i j = 3 → w i + w j ≤ q)
    (neighbor : ∀ i, 0 < w (i + 1) ∨ 0 < w (i-1) → w i ≤ 1) :
    ∑ i ∈ a, w i ≤ q := by
  rcases bucket with ha | ⟨i,j,rfl,hij⟩ | ⟨ha,hs⟩
  · calc
      _ ≤ ∑ _i ∈ a, q := sum_le_sum (fun i _ => single i)
      _ ≤ q := by simpa using Nat.mul_le_mul_right q ha
  · have hne : i ≠ j := by rintro rfl; simp [d] at hij
    simpa [hne] using pair i j hij
  · calc
      _ ≤ ∑ _i ∈ a, 1 := sum_le_sum (fun i hi => neighbor i (by simpa [active] using hs i hi))
      _ ≤ q := by simpa using ha.trans hq

theorem blue_bound (q : ℕ) (w : I → ℕ) (hq : 3 ≤ q)
    (single : ∀ i, w i ≤ q)
    (pair : ∀ i j, d i j = 3 → w i + w j ≤ q)
    (neighbor : ∀ i, 0 < w (i + 1) ∨ 0 < w (i-1) → w i ≤ 1)
    (run : ∀ i, ¬ (0 < w i ∧ 0 < w (i + 1) ∧ 0 < w (i + 2) ∧ 0 < w (i + 3))) :
    ∑ i, w i ≤ 2 * q := by
  obtain ⟨a, ha, ba, bb⟩ := blue_partition (active w) (by simpa [blueOK, active] using run)
  have h₁ := weight_budget q w _ hq ba single pair neighbor
  have h₂ := weight_budget q w _ hq bb single pair neighbor
  have he := sum_sdiff (f := w) (mem_powerset.mp ha)
  rw [sum_active] at he
  omega

theorem red_bound {V : Type*} [DecidableEq V] (q : ℕ) (f : I → Finset V)
    (single : ∀ i, (f i).card ≤ q)
    (apart : ∀ i j, d i j = 1 → Disjoint (f i) (f j))
    (avoid : ∀ i j, d i j = 2 → f i = ∅ ∨ f j = ∅)
    (join : ∀ i j, d i j = 3 → (f i ∪ f j).card ≤ q) :
    ∑ i, (f i).card ≤ 2 * q := by
  let w (i : I) := (f i).card
  have ok : redOK (active w) := by
    intro i hi j hj hd
    rcases avoid i j hd with h | h
    · simp [active, w, h] at hi
    · simp [active, w, h] at hj
  change (∑ i, w i) ≤ _
  rw [← sum_active w]
  rcases red_support (active w) ok with few | ⟨i,j,k,hT,hij,hik,hjk⟩
  · calc
      _ ≤ ∑ _i ∈ active w, q := sum_le_sum (fun i _ => single i)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right q few
  · have ne₁ : i ≠ j := by rintro rfl; simp [d] at hij
    have ne₂ : i ≠ k := by rintro rfl; simp [d] at hik
    have ne₃ : j ≠ k := by rintro rfl; simp [d] at hjk
    have h₁ := join i k hik
    have h₂ := join j k hjk
    have h₃ := card_union_add_card_inter (f i ∪ f k) (f j ∪ f k)
    have h₄ := card_le_card (show f i ∪ f j ⊆ (f i ∪ f k) ∪ (f j ∪ f k) by
      intro x hx; simp only [mem_union] at *; tauto)
    have h₅ := card_le_card (show f k ⊆ (f i ∪ f k) ∩ (f j ∪ f k) by
      intro x hx; simp [hx])
    rw [card_union_of_disjoint (apart i j hij)] at h₄
    rw [hT]
    simp [w, ne₁, ne₂, ne₃]
    omega

end SevenBounds

/-! A sevenfold expansion doubles both prescribed homogeneous-set caps,
provided the independence cap is at least three. -/
namespace SevenGraph
open Finset SimpleGraph SevenSupports
variable {V : Type*}

private theorem symd : ∀ i j : I, d i j = d j i := by decide
private theorem near : ∀ i : I, d i (i + 1) = 1 ∧ d i (i-1) = 1 ∧
    d i (i + 3) = 3 ∧ d (i + 1) (i + 2) = 1 ∧ d (i + 2) (i + 3) = 1 := by decide

def rule (H : SimpleGraph V) (k : ℕ) (x y : V) : Prop :=
  match k with
  | 0 => H.Adj x y
  | 1 => x ≠ y
  | 2 => False
  | _ + 3 => x = y ∨ H.Adj x y

def seven (H : SimpleGraph V) : SimpleGraph (I × V) where
  Adj x y := rule H (d x.1 y.1) x.2 y.2
  symm := ⟨fun x y h => by
    rw [symd] at h
    match k : d y.1 x.1 with
    | 0 => exact (show H.Adj x.2 y.2 by simpa [k, rule] using h).symm
    | 1 => exact (show x.2 ≠ y.2 by simpa [k, rule] using h).symm
    | 2 => simp [k, rule] at h
    | z + 3 => simpa [rule, k, eq_comm, H.adj_comm] using h⟩
  loopless := ⟨fun x => by simp [d, rule]⟩

private theorem diffcol {i j : I} {r : ℕ} (hd : d i j = r) (hr : 0 < r) : i ≠ j := by
  rintro rfl; simp [d] at hd; omega

private theorem unionClique {K : SimpleGraph V} {a b : Finset V} [DecidableEq V]
    (ha : K.IsClique a) (hb : K.IsClique b)
    (cross : ∀ x ∈ a, ∀ y ∈ b, x ≠ y → K.Adj x y) : K.IsClique (a ∪ b : Finset V) := by
  intro x hx y hy hn
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact ha hx hy hn
  · exact cross _ hx _ hy hn
  · exact (cross _ hy _ hx hn.symm).symm
  · exact hb hx hy hn

private theorem red_rows [Fintype V] [DecidableEq V] (H : SimpleGraph V) (f : I → Finset V)
    (red : ∀ i x, x ∈ f i → ∀ j y, y ∈ f j → (i,x) ≠ (j,y) → rule H (d i j) x y) :
    ∑ i, (f i).card ≤ 2 * H.cliqueNum := by
  have inside (i : I) : H.IsClique (f i) := by
    intro x hx y hy hn
    simpa [rule, d] using red i x hx i y hy (fun e => hn (congrArg Prod.snd e))
  apply SevenBounds.red_bound
  · exact fun i => (inside i).card_le_cliqueNum
  · intro i j hd
    apply Finset.disjoint_left.mpr
    intro x hi hj
    have h := red i x hi j x hj (fun e => diffcol hd (by decide) (congrArg Prod.fst e))
    simp [hd, rule] at h
  · intro i j hd
    by_contra! hn
    obtain ⟨x,hx⟩ := hn.1
    obtain ⟨y,hy⟩ := hn.2
    have h := red i x hx j y hy (fun e => diffcol hd (by decide) (congrArg Prod.fst e))
    simp [hd, rule] at h
  · intro i j hd
    apply IsClique.card_le_cliqueNum
    apply unionClique (inside i) (inside j)
    intro x hx y hy hn
    have h := red i x hx j y hy (fun e => hn (congrArg Prod.snd e))
    simpa [hd, rule, hn] using h

private theorem blue_rows [Fintype V] [DecidableEq V] (H : SimpleGraph V) (f : I → Finset V)
    (q : ℕ) (hq : 3 ≤ q) (cap : H.indepNum ≤ q)
    (blue : ∀ i x, x ∈ f i → ∀ j y, y ∈ f j → (i,x) ≠ (j,y) → ¬ rule H (d i j) x y) :
    ∑ i, (f i).card ≤ 2 * q := by
  have inside (i : I) : Hᶜ.IsClique (f i) := by
    intro x hx y hy hn
    refine ⟨hn, ?_⟩
    simpa [rule, d] using blue i x hx i y hy (fun e => hn (congrArg Prod.snd e))
  have common {i j : I} (hd : d i j = 1) {x y} (hx : x ∈ f i) (hy : y ∈ f j) : x = y := by
    have h := blue i x hx j y hy (fun e => diffcol hd (by decide) (congrArg Prod.fst e))
    simpa [hd, rule] using h
  have separated {i j : I} (hd : d i j = 3) {x y} (hx : x ∈ f i) (hy : y ∈ f j) :
      Hᶜ.Adj x y := by
    have h := blue i x hx j y hy (fun e => diffcol hd (by decide) (congrArg Prod.fst e))
    simpa [compl_adj, hd, rule, not_or] using h
  have cap' : Hᶜ.cliqueNum ≤ q := by simpa using cap
  apply SevenBounds.blue_bound q _ hq
  · exact fun i => (inside i).card_le_cliqueNum.trans cap'
  · intro i j hd
    have hc := unionClique (inside i) (inside j) (fun _ hx _ hy _ => separated hd hx hy)
    have hsub : Disjoint (f i) (f j) :=
      Finset.disjoint_left.mpr (fun x hx hy => (separated hd hx hy).ne rfl)
    simpa [card_union_of_disjoint hsub] using hc.card_le_cliqueNum.trans cap'
  · intro i h
    obtain ⟨j, hd, y, hy⟩ : ∃ j, d i j = 1 ∧ ∃ y, y ∈ f j := by
      rcases h with h | h
      · exact ⟨_,(near i).1,card_pos.mp h⟩
      · exact ⟨_,(near i).2.1,card_pos.mp h⟩
    apply card_le_one.mpr
    intro x hx z hz
    exact (common hd hx hy).trans (common hd hz hy).symm
  · intro i ⟨h₀,h₁,h₂,h₃⟩
    obtain ⟨x,hx⟩ := card_pos.mp h₀
    obtain ⟨y,hy⟩ := card_pos.mp h₁
    obtain ⟨z,hz⟩ := card_pos.mp h₂
    obtain ⟨t,ht⟩ := card_pos.mp h₃
    exact (separated (near i).2.2.1 hx ht).ne (((common (near i).1 hx hy).trans
      (common (near i).2.2.2.1 hy hz)).trans (common (near i).2.2.2.2 hz ht))

private theorem fibers [Fintype V] (s : Finset (I × V)) :
    ∃ f : I → Finset V, s.card = ∑ i, (f i).card ∧ ∀ i x, x ∈ f i ↔ (i,x) ∈ s := by
  classical
  let f (i : I) := univ.filter (fun x : V => (i,x) ∈ s)
  have h : RamseyProducts.columns univ f = s := by ext ⟨i,x⟩; simp [f]
  exact ⟨f, by rw [← h, RamseyProducts.card_columns], by simp [f]⟩

theorem homogeneous_caps [Fintype V] (H : SimpleGraph V) (q : ℕ)
    (hq : 3 ≤ q) (hR : H.cliqueNum ≤ q) (hB : H.indepNum ≤ q) :
    (seven H).cliqueNum ≤ 2 * q ∧ (seven H).indepNum ≤ 2 * q := by
  classical
  constructor
  · obtain ⟨s,hs⟩ := (seven H).exists_isNClique_cliqueNum
    obtain ⟨f,hsize,hf⟩ := fibers s
    rw [← hs.card_eq, hsize]
    exact (red_rows H f (fun _ _ hx _ _ hy hn => hs.isClique ((hf _ _).mp hx) ((hf _ _).mp hy) hn)).trans
      (Nat.mul_le_mul_left 2 hR)
  · rw [← cliqueNum_compl]
    obtain ⟨s,hs⟩ := (seven H)ᶜ.exists_isNClique_cliqueNum
    obtain ⟨f,hsize,hf⟩ := fibers s
    rw [← hs.card_eq, hsize]
    exact blue_rows H f q hq hB (fun _ _ hx _ _ hy hn =>
      (hs.isClique ((hf _ _).mp hx) ((hf _ _).mp hy) hn).2)

end SevenGraph

/-! The forcing formulation and its finiteness argument are taken from the
earlier RamseyGrowth formalization. The final theorem applies the seven-column
construction to the pinned Formal Conjectures diagonalRamsey definition. -/

namespace RamseyNumerical

open SimpleGraph Finset

private def HasClique {V : Type} (G : SimpleGraph V) (k : ℕ) (s : Finset V) : Prop :=
  ∃ t ⊆ s, G.IsNClique k t

private def Forces (k l n : ℕ) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (s : Finset V), n ≤ s.card →
    HasClique G k s ∨ HasClique Gᶜ l s

private theorem liftClique {V : Type} {G : SimpleGraph V} {s u : Finset V}
    {v : V} {n : ℕ} (hv : v ∈ s) (hu : u ⊆ s) (hadj : ∀ w ∈ u, G.Adj v w)
    (h : HasClique G n u) : HasClique G (n + 1) s := by
  classical
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨insert v t, insert_subset hv (ht.trans hu), hc.insert (fun w hw ↦ hadj w (ht hw))⟩

/-- Split a set at a vertex into its red and blue neighbors. -/
private theorem splitAt {V : Type} (G : SimpleGraph V) (s : Finset V) {v : V} (hv : v ∈ s) :
    ∃ a b : Finset V, a ⊆ s ∧ b ⊆ s ∧ (∀ w ∈ a, G.Adj v w) ∧
      (∀ w ∈ b, Gᶜ.Adj v w) ∧ a.card + b.card + 1 = s.card := by
  classical
  let u := s.erase v
  refine ⟨u.filter (G.Adj v), u.filter (fun w ↦ ¬ G.Adj v w),
    (filter_subset _ _).trans (erase_subset _ _), (filter_subset _ _).trans (erase_subset _ _),
    fun w hw ↦ (mem_filter.mp hw).2, ?_, ?_⟩
  · intro w hw
    exact ⟨(mem_erase.mp (mem_filter.mp hw).1).1.symm, (mem_filter.mp hw).2⟩
  · rw [card_filter_add_card_filter_not, card_erase_add_one hv]

/-- A large red neighborhood preserves the original forcing bound. Otherwise
the blue neighborhood retains enough vertices to continue the induction. -/
private theorem oneSide {k l n : ℕ} (h : Forces k l n) (j : ℕ) {V : Type}
    (G : SimpleGraph V) (s : Finset V) (hs : j * n < s.card) :
    HasClique G (k + 1) s ∨ HasClique Gᶜ l s ∨ HasClique Gᶜ (j + 1) s := by
  classical
  induction j generalizing s with
  | zero =>
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < s.card by omega)
    exact Or.inr (Or.inr ⟨{v}, singleton_subset_iff.mpr hv, by simp⟩)
  | succ j ih =>
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨a, b, ha, hb, hadj, hblue, hsize⟩ := splitAt G s hv
    by_cases hlarge : n ≤ a.card
    · rcases h G a hlarge with hred | ⟨t, ht, hc⟩
      · exact Or.inl (liftClique hv ha hadj hred)
      · exact Or.inr (Or.inl ⟨t, ht.trans ha, hc⟩)
    · rw [Nat.succ_mul] at hs
      have hbs : j * n < b.card := by omega
      rcases ih b hbs with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩ | hsmall
      · exact Or.inl ⟨t, ht.trans hb, hc⟩
      · exact Or.inr (Or.inl ⟨t, ht.trans hb, hc⟩)
      · exact Or.inr (Or.inr (liftClique hv hb hblue hsmall))

private theorem nextDiagonal {k n : ℕ} (h : Forces (k + 1) (k + 1) n) :
    Forces (k + 2) (k + 2) (2 * (k * n + 1)) := by
  classical
  have off : Forces (k + 2) (k + 1) (k * n + 1) := by
    intro V G s hs
    rcases oneSide h k G s (by omega) with hr | hb | hb
    · exact Or.inl hr
    · exact Or.inr hb
    · exact Or.inr hb
  intro V G s hs
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨a, b, ha, hb, hadj, hblue, hsize⟩ := splitAt G s hv
  by_cases hlarge : k * n + 1 ≤ b.card
  · rcases off G b hlarge with ⟨t, ht, hc⟩ | hbc
    · exact Or.inl ⟨t, ht.trans hb, hc⟩
    · exact Or.inr (liftClique hv hb hblue hbc)
  · rcases off Gᶜ a (by omega) with ⟨t, ht, hc⟩ | hrc
    · exact Or.inr ⟨t, ht.trans ha, hc⟩
    · rw [compl_compl] at hrc
      exact Or.inl (liftClique hv ha hadj hrc)

private def ForcesFin (k n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    (completeGraph (Fin k)).IsContained G ∨ (completeGraph (Fin k)).IsContained Gᶜ

private theorem contains_iff {V : Type} (G : SimpleGraph V) (k : ℕ) :
    (completeGraph (Fin k)).IsContained G ↔ ∃ t, G.IsNClique k t := by
  classical
  rw [← G.not_cliqueFree_iff_top_isContained, CliqueFree]
  simp

private theorem forcesFin_iff (k n : ℕ) : ForcesFin k n ↔ Forces k k n := by
  classical
  constructor
  · intro h V G s hs
    let f : Fin n ↪ s := (Fin.castLEEmb hs).trans s.equivFin.symm.toEmbedding
    let e : Fin n ↪ V := f.trans (.subtype _)
    have lift (H : SimpleGraph V) (hc : (completeGraph (Fin k)).IsContained (H.comap e)) :
        HasClique H k s := by
      obtain ⟨t, ht⟩ := (contains_iff _ _).mp hc
      refine ⟨t.map e, ?_, ht.map.mono (map_comap_le e H)⟩
      intro w hw
      obtain ⟨x, _, rfl⟩ := mem_map.mp hw
      exact (f x).property
    have hcompl : (G.comap e)ᶜ = Gᶜ.comap e := by
      ext a b
      simp [compl_adj, comap_adj, e.injective.ne_iff]
    rcases h (G.comap e) with hr | hb
    · exact Or.inl (lift G hr)
    · exact Or.inr (lift Gᶜ (hcompl ▸ hb))
  · intro h G
    rcases h G univ (by simp) with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
    · exact Or.inl ((contains_iff _ _).mpr ⟨t, ht⟩)
    · exact Or.inr ((contains_iff _ _).mpr ⟨t, ht⟩)

private theorem forcingExists (k : ℕ) : ∃ n, Forces (k + 1) (k + 1) n := by
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    intro V G s hs
    obtain ⟨v, hv⟩ := card_pos.mp hs
    exact Or.inl ⟨{v}, singleton_subset_iff.mpr hv, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, nextDiagonal hn⟩

private theorem forcesMin (k : ℕ) : ForcesFin (k + 1) (diagonalRamsey (k + 1)) := by
  obtain ⟨n, hn⟩ := forcingExists k
  exact Nat.sInf_mem (s := {m | ForcesFin (k + 1) m}) ⟨n, (forcesFin_iff _ _).mpr hn⟩

private theorem diagonal_pos {n : ℕ} (hn : 0 < n) : 0 < diagonalRamsey n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let G : SimpleGraph (Fin (diagonalRamsey (k + 1))) := ⊥
  have size (H : SimpleGraph (Fin (diagonalRamsey (k + 1))))
      (hc : (completeGraph (Fin (k + 1))).IsContained H) : 0 < diagonalRamsey (k + 1) := by
    obtain ⟨t, ht⟩ := (contains_iff _ _).mp hc
    have hcard := t.card_le_univ
    rw [ht.card_eq, Fintype.card_fin] at hcard
    omega
  exact (forcesMin k G).elim (size G) (size Gᶜ)


private theorem capped_of_smaller (q n : ℕ) (hn : n < diagonalRamsey (q + 1)) :
    ∃ G : SimpleGraph (Fin n), G.cliqueNum ≤ q ∧ G.indepNum ≤ q := by
  classical
  have h : ¬ ForcesFin (q + 1) n := by
    intro h
    exact hn.not_ge (Nat.sInf_le (s := {m | ForcesFin (q + 1) m}) h)
  unfold ForcesFin at h
  simp only [not_forall, not_or] at h
  obtain ⟨G,hR,hB⟩ := h
  have small (K : SimpleGraph (Fin n)) (hnK : ¬ (completeGraph (Fin (q + 1))).IsContained K) :
      K.cliqueNum ≤ q := by
    by_contra! hlarge
    obtain ⟨t,ht⟩ := K.exists_isNClique_cliqueNum
    have hf : K.CliqueFree (q + 1) := by
      by_contra nh
      exact hnK ((K.not_cliqueFree_iff_top_isContained _).mp nh)
    exact ht.not_cliqueFree (hf.mono hlarge)
  exact ⟨G,small G hR,by simpa using small Gᶜ hB⟩

private theorem order_lt_ramsey {V : Type} [Fintype V] (H : SimpleGraph V) (q : ℕ)
    (r : H.cliqueNum ≤ q) (b : H.indepNum ≤ q) : Fintype.card V < diagonalRamsey (q + 1) := by
  classical
  by_contra! h
  have hf : Forces (q + 1) (q + 1) (diagonalRamsey (q + 1)) := (forcesFin_iff _ _).mp (forcesMin q)
  rcases hf H univ (by simpa using h) with ⟨t,_,ht⟩ | ⟨t,_,ht⟩
  · have hc := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq] at hc
    omega
  · have hc := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq, cliqueNum_compl] at hc
    omega

/-- The numerical lower bound for actual diagonal Ramsey capacities. -/
theorem sevenfold_doubling (q : ℕ) (hq : 3 ≤ q) :
    7 * (diagonalRamsey (q + 1) - 1) ≤ diagonalRamsey (2 * q + 1) - 1 := by
  have hp := diagonal_pos (n := q + 1) (by omega)
  obtain ⟨G,hR,hB⟩ := capped_of_smaller q (diagonalRamsey (q + 1)-1) (by omega)
  obtain ⟨r,b⟩ := SevenGraph.homogeneous_caps G q hq hR hB
  have hs := order_lt_ramsey (SevenGraph.seven G) (2 * q) r b
  simp only [Fintype.card_prod, Fintype.card_fin, SevenSupports.I] at hs
  omega

#print axioms sevenfold_doubling
end RamseyNumerical
