import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! Two prescribed extremal C₅ colorings in a tournament comparison grid.
The bit order is (0,1),(0,2),...,(3,4), from low to high. -/
namespace RamseyPrescribed
open Finset SimpleGraph

/-- Search for a clique by intersecting the current list with a vertex neighborhood. -/
def search {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → List V → Bool
  | 0, _ => true
  | k + 1, u => u.any (fun x => search G k (u.filter (fun y => decide (x < y ∧ G.Adj x y))))

private theorem search_complete {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (u : List V) {s : Finset V}
    (hs : G.IsNClique k s) (sub : ∀ x ∈ s, x ∈ u) : search G k u = true := by
  induction k generalizing s u with
  | zero => rfl
  | succ k ih =>
    have hpos : 0 < s.card := by rw [hs.card_eq]; omega
    let x := s.min' (card_pos.mp hpos)
    have hx : x ∈ s := min'_mem _ _
    apply List.any_eq_true.mpr
    refine ⟨x, sub x hx, ?_⟩
    apply ih _ (s := s.erase x) (by simpa using hs.erase_of_mem hx)
    intro y hy
    obtain ⟨hne, hys⟩ := mem_erase.mp hy
    exact List.mem_filter.mpr ⟨sub y hys, decide_eq_true
      ⟨lt_of_le_of_ne (min'_le _ _ hys) hne.symm, hs.isClique hx hys hne.symm⟩⟩



def pairs : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def arrow (mask a b : ℕ) : Bool :=
  xor (mask.testBit (pairs.idxOf (min a b, max a b))) (decide (b < a))

def cycleEdge (a b : ℕ) : Bool := decide ((a+5-b)%5 ∈ [1,4])

def red (u v : Fin 25) : Bool :=
  let i := u.val / 5
  let j := v.val / 5
  let x := u.val % 5
  let y := v.val % 5
  if i = j then cycleEdge x y
  else if x = y then cycleEdge i j
  else decide (arrow 6 i j = arrow 298 x y)

def graph : SimpleGraph (Fin 25) where
  Adj a b := red a b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

def cell (i x : Fin 5) : Fin 25 := ⟨5*i.val+x.val, by omega⟩

theorem prescribed_axes : (∀ i x y, graph.Adj (cell i x) (cell i y) ↔ cycleEdge x.val y.val = true) ∧
    (∀ x i j, graph.Adj (cell i x) (cell j x) ↔ cycleEdge i.val j.val = true) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem checks : search graph 5 (List.finRange 25) = false ∧
    search graphᶜ 5 (List.finRange 25) = false := by decide +kernel

theorem no_monochromatic_five : graph.CliqueFree 5 ∧ graphᶜ.CliqueFree 5 := by
  constructor
  · intro s hs
    have h := search_complete graph (List.finRange 25) hs (fun _ _ => List.mem_finRange _)
    simp [checks.1] at h
  · intro s hs
    have h := search_complete graphᶜ (List.finRange 25) hs (fun _ _ => List.mem_finRange _)
    simp [checks.2] at h

theorem sharp : graph.IsNClique 4 {0,6,12,17} ∧ graphᶜ.IsNClique 4 {0,2,9,13} := by
  decide +kernel

/-- Row and label coordinates of the six red cells on a transitive red triple. -/
def stairs : List (ℕ × ℕ) := [(1,2),(2,1),(2,2),(3,0),(3,1),(4,0)]

def onTriple (a b : ℕ × ℕ) : Bool :=
  if a.1 = b.1 then true
  else if a.2 = b.2 then cycleEdge a.1 b.1
  else decide (arrow 6 a.1 b.1 = decide (a.2 < b.2))

theorem red_staircase : stairs.Nodup ∧ stairs.length = 6 ∧
    stairs.Pairwise (fun a b => onTriple a b = true) := by decide +kernel

def rim : List ℕ := [1,2,4,8,9]
def residueEdge (x y : ℕ) : Bool := decide ((y+17-x)%17 ∈ [1,2,4,8,9,13,15,16])

theorem paley_wheel : (rim.all (residueEdge 0)) = true ∧
    ((rim.zip (rim.rotateLeft 1)).all (fun p => residueEdge p.1 p.2)) = true := by
  decide +kernel

theorem odd_rim : ∀ a b c d e : Bool,
    a = b ∨ b = c ∨ c = d ∨ d = e ∨ e = a := by decide +kernel

#print axioms red_staircase
#print axioms paley_wheel
#print axioms prescribed_axes
#print axioms no_monochromatic_five
#print axioms sharp
end RamseyPrescribed
