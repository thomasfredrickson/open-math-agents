import OMAStatements.S_oeis_a094863
import Mathlib

/-!
# A five-symbol counterexample at length 38

The certificate evaluates distinct longest words by suffix dynamic programming.
The correctness proof uses finite sets of subsequences. At unequal heads the
two branches overlap in the words common to both tails. At equal heads every
longest word begins with that head.
-/

namespace A094863Proof
open OMA.S_oeis_a094863

private abbrev Words := Finset (List ℕ)
private abbrev Score := ℕ × ℕ
private def level (s : Words) (k : ℕ) := s.filter (fun w => w.length = k)
private def height (s : Words) := s.sup List.length
private def stats (s : Words) : Score := (height s, (level s (height s)).card)
private def actual (x y : List ℕ) : Score := stats (common x y)

private theorem mem_common {w x y : List ℕ} :
    w ∈ common x y ↔ w.Sublist x ∧ w.Sublist y := by
  simp [common, List.mem_sublists]

private theorem unequal_union (a b : ℕ) (x y : List ℕ) (ne : a ≠ b) :
    common (a::x) (b::y) = common x (b::y) ∪ common (a::x) y := by
  ext w
  simp only [Finset.mem_union, mem_common]
  constructor
  · rintro ⟨hx, hy⟩
    cases w with
    | nil => simp
    | cons c w =>
      by_cases hc : c = a
      · exact Or.inr ⟨hx, hy.of_cons_of_ne (hc ▸ ne)⟩
      · exact Or.inl ⟨hx.of_cons_of_ne hc, hy⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨hx.cons a, hy⟩
    · exact ⟨hx, hy.cons b⟩

private theorem tail_inter (a b : ℕ) (x y : List ℕ) :
    common x (b::y) ∩ common (a::x) y = common x y := by
  ext w
  simp only [Finset.mem_inter, mem_common]
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun ⟨hx,hy⟩ => ⟨⟨hx, hy.cons b⟩, hx.cons a, hy⟩⟩

private theorem equal_union (a : ℕ) (x y : List ℕ) :
    common (a::x) (a::y) = common x y ∪ (common x y).image (List.cons a) := by
  ext w
  simp only [Finset.mem_union, Finset.mem_image, mem_common]
  constructor
  · rintro ⟨hx,hy⟩
    cases w with
    | nil => simp
    | cons c w =>
      by_cases hc : c = a
      · subst c
        exact Or.inr ⟨w, ⟨List.cons_sublist_cons.mp hx, List.cons_sublist_cons.mp hy⟩, rfl⟩
      · exact Or.inl ⟨hx.of_cons_of_ne hc, hy.of_cons_of_ne hc⟩
  · rintro (⟨hx,hy⟩ | ⟨t, ⟨hx,hy⟩, rfl⟩)
    · exact ⟨hx.cons a, hy.cons a⟩
    · exact ⟨hx.cons_cons a, hy.cons_cons a⟩

private def atLength (v : Score) (k : ℕ) := if v.1 = k then v.2 else 0

private theorem atLength_stats (s : Words) {k : ℕ} (h : height s ≤ k) :
    atLength (stats s) k = (level s k).card := by
  by_cases eq : height s = k
  · simp [atLength, stats, eq]
  · have empty : level s k = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hw
      have le : w.length ≤ height s := Finset.le_sup hm
      omega
    simp [atLength, stats, eq, empty]

private def cell (a b : ℕ) (up right diag : Score) : Score :=
  if a = b then (diag.1 + 1, diag.2)
  else
    let k := max up.1 right.1
    (k, atLength up k + atLength right k - atLength diag k)

private theorem stats_union (s t : Words) :
    stats (s ∪ t) =
      (max (height s) (height t),
       atLength (stats s) (max (height s) (height t)) +
       atLength (stats t) (max (height s) (height t)) -
       atLength (stats (s ∩ t)) (max (height s) (height t))) := by
  let k := max (height s) (height t)
  have hu : height (s ∪ t) = k := Finset.sup_union
  have hi : height (s ∩ t) ≤ k :=
    (Finset.sup_mono Finset.inter_subset_left).trans (le_max_left ..)
  rw [atLength_stats s (le_max_left ..), atLength_stats t (le_max_right ..),
    atLength_stats (s ∩ t) hi]
  unfold stats
  rw [hu]
  congr 1
  have whole : level (s ∪ t) k = level s k ∪ level t k := by
    ext w
    simp [level]
    tauto
  have overlap : level s k ∩ level t k = level (s ∩ t) k := by
    ext w
    simp [level]
    tauto
  rw [whole, Finset.card_union, overlap]

private theorem stats_cons (s : Words) (hs : s.Nonempty) (a : ℕ) :
    stats (s ∪ s.image (List.cons a)) = (height s + 1, (stats s).2) := by
  obtain ⟨v, hv, hev⟩ := Finset.exists_mem_eq_sup s hs List.length
  have hmax : height (s ∪ s.image (List.cons a)) = height s + 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · exact (Finset.le_sup h : w.length ≤ height s).trans (Nat.le_succ _)
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
        exact Nat.succ_le_succ (Finset.le_sup ht)
    · have hv' : a::v ∈ s ∪ s.image (List.cons a) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
      have eqv : height s = v.length := hev
      rw [eqv]
      exact (Finset.le_sup hv' : (a::v).length ≤ height (s ∪ s.image (List.cons a)))
  have htop : level (s ∪ s.image (List.cons a)) (height s + 1) =
      (level s (height s)).image (List.cons a) := by
    ext w
    simp only [level, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hm, hl⟩
      rcases hm with h | ⟨t, ht, rfl⟩
      · have hh : w.length ≤ height s := Finset.le_sup h
        omega
      · exact ⟨t, ⟨ht, Nat.succ.inj hl⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hl⟩, rfl⟩
      exact ⟨Or.inr ⟨t, ht, rfl⟩, congrArg Nat.succ hl⟩
  simp [stats, hmax, htop, Finset.card_image_of_injective _ (@List.cons_injective ℕ a)]

private theorem cell_correct (a b : ℕ) (x y : List ℕ) :
    actual (a::x) (b::y) =
      cell a b (actual x (b::y)) (actual (a::x) y) (actual x y) := by
  by_cases h : a = b
  · subst b
    have hn : (common x y).Nonempty := ⟨[], mem_common.mpr ⟨List.nil_sublist _, List.nil_sublist _⟩⟩
    simp only [actual, cell, equal_union, stats_cons _ hn]
    rfl
  · simp only [actual, cell, if_neg h, unequal_union _ _ _ _ h, stats_union, tail_inter]
    rfl

private theorem actual_nil_left (y : List ℕ) : actual [] y = (0, 1) := by
  have eqs : common [] y = {[]} := by ext w; cases w <;> simp [mem_common]
  rw [actual, eqs]
  decide

private theorem actual_nil_right (x : List ℕ) : actual x [] = (0, 1) := by
  have eqs : common x [] = {[]} := by ext w; cases w <;> simp [mem_common]
  rw [actual, eqs]
  decide

/-- Scores for one suffix of the first word and every suffix of the second. -/
private def actualRow (x : List ℕ) : List ℕ → List Score
  | [] => [actual x []]
  | b::y => actual x (b::y) :: actualRow x y

private theorem row_head (x y : List ℕ) :
    (actualRow x y).headD (0,1) = actual x y := by
  cases y <;> rfl

private def nextRow (a : ℕ) : List ℕ → List Score → List Score
  | [], _ => [(0,1)]
  | _::_, [] => []
  | b::y, up::tail =>
    let right := nextRow a y tail
    cell a b up (right.headD (0,1)) (tail.headD (0,1)) :: right

private theorem nextRow_correct (a : ℕ) (x y : List ℕ) :
    nextRow a y (actualRow x y) = actualRow (a::x) y := by
  induction y with
  | nil => simp [nextRow, actualRow, actual_nil_right]
  | cons b y ih => simp only [actualRow, nextRow, ih, row_head, cell_correct]

private def table : List ℕ → List ℕ → List Score
  | [], y => List.replicate (y.length+1) (0,1)
  | a::x, y => nextRow a y (table x y)

private theorem table_correct (x y : List ℕ) : table x y = actualRow x y := by
  induction x with
  | nil =>
    induction y with
    | nil => simp [table, actualRow, actual_nil_left]
    | cons b y ih =>
      change List.replicate (y.length+1+1) (0,1) = _
      rw [List.replicate_succ]
      change (0,1) :: table [] y = actual [] (b::y) :: actualRow [] y
      rw [ih, actual_nil_left]
  | cons a x ih => rw [table, ih, nextRow_correct]

private def evaluate (x y : List ℕ) := (table x y).headD (0,1)

private theorem count_eq (x y : List ℕ) : lcsCount x y = (evaluate x y).2 := by
  rw [evaluate, table_correct, row_head]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem witness_score :
    evaluate (ascending 5 38) (descending 5 2 38) = (15, 219651640) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem four_scores :
    (∀ p : Fin 4, (evaluate (ascending 4 38) (descending 4 p.val 38)).2 ≤ 219364638) ∧
    evaluate (ascending 4 38) (descending 4 3 38) = (18, 219364638) := by decide

end A094863Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a094863.main) := by
  intro h
  obtain ⟨p, hp⟩ := h 19 (by decide)
  have bound := hp (OMA.S_oeis_a094863.ascending 5 38) (OMA.S_oeis_a094863.descending 5 2 38)
    (by decide) (by decide)
  change OMA.S_oeis_a094863.lcsCount _ _ ≤ OMA.S_oeis_a094863.lcsCount
    (OMA.S_oeis_a094863.ascending 4 38) (OMA.S_oeis_a094863.descending 4 p.val 38) at bound
  rw [A094863Proof.count_eq, A094863Proof.count_eq, A094863Proof.witness_score] at bound
  have upper := A094863Proof.four_scores.1 p
  omega
