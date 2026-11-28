import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Finite packing steps for Ramsey compositions with edge-specific rules.
Colors are Booleans. The forcing assumptions below are the two usual finite
Ramsey selections, stated on the actual colorings to keep this file standalone. -/
namespace RamseyEdgeRules
open Finset
variable {I V : Type*}

/-- All vertices in a rectangle form a clique if the chosen color holds within
a column, between copies of one label, and between different labels in different columns. -/
theorem rectangle (F : I × V → I × V → Bool) (c : Bool)
    (cols : Finset I) (labels : Finset V)
    (inside : ∀ i ∈ cols, ∀ x ∈ labels, ∀ y ∈ labels, x ≠ y → F (i,x) (i,y) = c)
    (diagonal : ∀ i ∈ cols, ∀ j ∈ cols, i ≠ j → ∀ x ∈ labels, F (i,x) (j,x) = c)
    (cross : ∀ i ∈ cols, ∀ j ∈ cols, i ≠ j →
      ∀ x ∈ labels, ∀ y ∈ labels, x ≠ y → F (i,x) (j,y) = c) :
    ∃ u : Finset (I × V), u.card = cols.card * labels.card ∧
      ∀ a ∈ u, ∀ b ∈ u, a ≠ b → F a b = c := by
  classical
  refine ⟨cols ×ˢ labels, card_product _ _, ?_⟩
  intro ⟨i,x⟩ ha ⟨j,y⟩ hb hne
  obtain ⟨hi,hx⟩ := mem_product.mp ha
  obtain ⟨hj,hy⟩ := mem_product.mp hb
  by_cases h : i = j
  · subst j
    exact inside _ hi _ hx _ hy (by rintro rfl; exact hne rfl)
  by_cases hxy : x = y
  · subst y
    exact diagonal _ hi _ hj h _ hx
  exact cross _ hi _ hj h _ hx _ hy hxy

/-- An ordered template is read with the label in the earlier group first.
A label may use its own clique of L positions within its chosen group. -/
theorem ordered_pack {t L g n : ℕ} [LinearOrder V]
    (F : ((Fin g × Fin n) × V) → ((Fin g × Fin n) × V) → Bool)
    (symm : ∀ u v, F u v = F v u)
    (B : V → V → Bool) (c : Bool)
    (groups : Fin t ↪o Fin g) (labels : Fin t ↪o V) (rows : Fin t → Fin L ↪ Fin n)
    (diag : ∀ a (i j : Fin L), i ≠ j →
      F ((groups a,rows a i),labels a) ((groups a,rows a j),labels a) = c)
    (shadow : ∀ a b : Fin t, a < b → B (labels a) (labels b) = c)
    (cross : ∀ i j : Fin g, i < j → ∀ x y : V, x ≠ y → ∀ k l : Fin n,
      F ((i,k),x) ((j,l),y) = B x y) :
    ∃ e : Fin t × Fin L ↪ ((Fin g × Fin n) × V),
      ∀ u v, u ≠ v → F (e u) (e v) = c := by
  let e : Fin t × Fin L ↪ ((Fin g × Fin n) × V) :=
    ⟨fun z => ((groups z.1,rows z.1 z.2),labels z.1), by
      rintro ⟨a,k⟩ ⟨b,l⟩ h
      have hab : labels a = labels b := congrArg Prod.snd h
      obtain rfl := labels.injective hab
      have hkl : rows a k = rows a l := congrArg (fun z => z.1.2) h
      exact congrArg (Prod.mk a) ((rows a).injective hkl)⟩
  refine ⟨e, ?_⟩
  have forward (a b : Fin t) (h : a < b) (k l : Fin L) :
      F (e (a,k)) (e (b,l)) = c := by
    exact (cross _ _ (groups.strictMono h) _ _ (labels.strictMono h).ne _ _).trans (shadow _ _ h)
  rintro ⟨a,k⟩ ⟨b,l⟩ h
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact forward a b hab k l
  · exact diag a k l (by rintro rfl; exact h rfl)
  · exact (symm _ _).trans (forward b a hba l k)

/-- In 2t groups, label profiles consist of one guaranteed diagonal-clique
color for each group. A sufficiently large label set contains a large fiber.
The two monochromatic selections on that fiber then force a tL-clique. -/
theorem shared_table {t L n b : ℕ} [LinearOrder V] [Fintype V]
    (F : ((Fin (2*t) × Fin n) × V) → ((Fin (2*t) × Fin n) × V) → Bool)
    (symm : ∀ u v, F u v = F v u) (B : V → V → Bool)
    (cross : ∀ i j : Fin (2*t), i < j → ∀ x y : V, x ≠ y → ∀ k l : Fin n,
      F ((i,k),x) ((j,l),y) = B x y)
    (per_group : ∀ x : V, ∀ i : Fin (2*t), ∃ c : Bool, ∃ r : Fin L ↪ Fin n,
      ∀ a b, a ≠ b → F ((i,r a),x) ((i,r b),x) = c)
    (force_labels : ∀ c : Bool, ∀ u : Finset V, b < u.card →
      ∃ z : Fin t ↪o V, (∀ a, z a ∈ u) ∧ ∀ a d, a < d → B (z a) (z d) = c)
    (enough : 2^(2*t)*b < Fintype.card V) :
    ∃ c : Bool, ∃ e : Fin t × Fin L ↪ ((Fin (2*t) × Fin n) × V),
      ∀ u v, u ≠ v → F (e u) (e v) = c := by
  classical
  choose col rows hrows using per_group
  have hcap : Fintype.card (Fin (2*t) → Bool) * b < Fintype.card V := by simpa using enough
  obtain ⟨pattern, hp⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card col hcap
  let u := univ.filter (fun x => col x = pattern)
  have hu : b < u.card := hp
  have many : ∃ c : Bool, t ≤ (univ.filter (fun j => pattern j = c)).card := by
    have hh := Fintype.exists_le_card_fiber_of_mul_le_card (f := pattern) (n := t)
      (by simp : Fintype.card Bool * t ≤ Fintype.card (Fin (2*t)))
    exact hh
  obtain ⟨c,hc⟩ := many
  let good := univ.filter (fun j => pattern j = c)
  let g : Fin t ↪o Fin (2*t) := good.orderEmbOfCardLe hc
  obtain ⟨z,hz,hzcol⟩ := force_labels c u hu
  refine ⟨c, ?_⟩
  apply ordered_pack F symm B c g z (fun a => rows (z a) (g a)) _ hzcol cross
  intro a i j hij
  have eq1 : col (z a) = pattern := (mem_filter.mp (hz a)).2
  have hg : g a ∈ good := by
    exact good.orderEmbOfCardLe_mem hc a
  have eq2 : pattern (g a) = c := (mem_filter.mp hg).2
  exact (hrows (z a) (g a) i j hij).trans ((congrFun eq1 (g a)).trans eq2)

/-- Code a label by an ordered choice of columns and by its tag on every
unordered pair of their positions. The forcing assumptions supply the blue
columns on a diagonal and a blue label clique inside a sufficiently large fiber. -/
theorem conflict_bound {P L t b T : ℕ} [Fintype V]
    (F : Fin P × V → Fin P × V → Bool) (symm : ∀ u v, F u v = F v u)
    (H : V → V → Bool) (tag : Fin P → Fin P → V → Fin T)
    (inside : ∀ i x y, x ≠ y → F (i,x) (i,y) = H x y)
    (safe : ∀ i j : Fin P, i < j → ∀ x y, x ≠ y → H x y = false →
      F (i,x) (j,x) = false → F (i,y) (j,y) = false →
      tag i j x = tag i j y → F (i,x) (j,y) = false)
    (diags : ∀ x : V, ∃ r : Fin L ↪o Fin P,
      ∀ a d, a ≠ d → F (r a,x) (r d,x) = false)
    (force_labels : ∀ u : Finset V, b < u.card →
      ∃ z : Fin t ↪ V, (∀ a, z a ∈ u) ∧ ∀ a d, a ≠ d → H (z a) (z d) = false)
    (size : P^L * T^(Fintype.card {a : Fin L × Fin L // a.1 < a.2}) * b < Fintype.card V) :
    ∃ e : Fin L × Fin t ↪ (Fin P × V), ∀ u v, u ≠ v → F (e u) (e v) = false := by
  classical
  choose rows hrows using diags
  let Pair := {a : Fin L × Fin L // a.1 < a.2}
  let Code := (Fin L → Fin P) × (Pair → Fin T)
  let sig (x : V) : Code := (rows x, fun a => tag (rows x a.val.1) (rows x a.val.2) x)
  have hsize : Fintype.card Code * b < Fintype.card V := by simpa [Code,Pair] using size
  obtain ⟨key, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card sig hsize
  obtain ⟨z,hz,blue⟩ := force_labels _ hk
  have code (a : Fin t) : sig (z a) = key := (mem_filter.mp (hz a)).2
  have coord (a : Fin t) (k : Fin L) : rows (z a) k = key.1 k :=
    congrFun (congrArg Prod.fst (code a)) k
  let e (v : Fin L × Fin t) := (key.1 v.1, z v.2)
  have einj : Function.Injective e := by
    rintro ⟨i,a⟩ ⟨j,d⟩ eq
    obtain rfl : a = d := z.injective (congrArg Prod.snd eq)
    have hij : key.1 i = key.1 j := congrArg Prod.fst eq
    rw [← coord a i, ← coord a j] at hij
    exact congrArg (fun k => (k,a)) ((rows (z a)).injective hij)
  refine ⟨⟨e,einj⟩, ?_⟩
  have diag (a : Fin t) (i j : Fin L) (hne : i ≠ j) :
      F (key.1 i,z a) (key.1 j,z a) = false := by
    simpa only [coord] using hrows (z a) i j hne
  have forward (i j : Fin L) (hij : i < j) (a d : Fin t) (had : a ≠ d) :
      F (e (i,a)) (e (j,d)) = false := by
    have lt : key.1 i < key.1 j := by
      rw [← coord a i, ← coord a j]
      exact (rows (z a)).strictMono hij
    apply safe _ _ lt _ _ (z.injective.ne had) (blue _ _ had) (diag _ _ _ hij.ne) (diag _ _ _ hij.ne)
    let edge : Pair := ⟨(i,j),hij⟩
    have h (v : Fin t) : tag (key.1 i) (key.1 j) (z v) = key.2 edge := by
      have hh := congrFun (congrArg Prod.snd (code v)) edge
      change tag (rows (z v) i) (rows (z v) j) (z v) = _ at hh
      simpa only [coord] using hh
    exact (h a).trans (h d).symm
  rintro ⟨i,a⟩ ⟨j,d⟩ ne
  change F (e (i,a)) (e (j,d)) = false
  by_cases hi : i = j
  · subst j
    have had : a ≠ d := fun hh => ne (hh ▸ rfl)
    exact (inside _ _ _ (z.injective.ne had)).trans (blue _ _ had)
  by_cases ha : a = d
  · subst d
    exact diag _ _ _ hi
  rcases lt_or_gt_of_ne hi with lt | gt
  · exact forward i j lt a d ha
  · exact (symm _ _).trans (forward j i gt d a (Ne.symm ha))

#print axioms conflict_bound
#print axioms rectangle
#print axioms shared_table
end RamseyEdgeRules
