import Mathlib.Tactic

/-! Algebraic and cycle lemmas for the two-tournament Ramsey grid.
A single target color is normalized by reversing the column tournament if needed.
The probabilistic counting argument is in the accompanying note. -/
namespace RamseyTwoTables

/-- A path around a simple incidence cycle cannot close inside a monochromatic set.
The other rows of the path are j 0 through j n; each internal shared label is z t.
Taking n = 0 also covers the rectangle. -/
theorem cycle_obstruction {I X : Type*} (U : I → I → Bool) (V : X → X → Bool)
    (S : I → X → Prop) (i : I) (x y : X) (j : ℕ → I) (z : ℕ → X) (n : ℕ)
    (mono : ∀ a b u v, S a u → S b v → a ≠ b → u ≠ v → U a b = V u v)
    (opposite : V x y ≠ V y x) (xy : x ≠ y)
    (ix : S i x) (iy : S i y) (first : S (j 0) x) (last : S (j n) y)
    (other : ∀ t ≤ n, i ≠ j t)
    (shared : ∀ t < n, S (j t) (z t) ∧ S (j (t+1)) (z t) ∧ x ≠ z t) : False := by
  have path : ∀ t ≤ n, U i (j 0) = U i (j t) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      obtain ⟨left, right, distinct⟩ := shared t (by omega)
      calc
        U i (j 0) = U i (j t) := ih (by omega)
        _ = V x (z t) := mono _ _ _ _ ix left (other t (by omega)) distinct
        _ = U i (j (t+1)) := (mono _ _ _ _ ix right (other (t+1) ht) distinct).symm
  exact opposite <| calc
    V x y = U i (j n) := (mono _ _ _ _ ix last (other n (le_refl n)) xy).symm
    _ = U i (j 0) := (path n (le_refl n)).symm
    _ = V y x := mono _ _ _ _ iy first (other 0 (Nat.zero_le n)) xy.symm

/-- f,g are the forward entries of the two tables, and b,h the backward entries.
With no agreement in either direction, the tables are symmetric opposites or
opposite tournament directions. These cases are exhaustive on every label pair. -/
theorem pair_classification : ∀ f g b h : Bool, f = g ∨ b = h ∨
    (f = b ∧ g = h ∧ f ≠ g) ∨ (f ≠ b ∧ g ≠ h ∧ f ≠ g ∧ b ≠ h) := by
  decide +kernel

/-- Twice the number of constraints charged in the forest exposure. -/
def cost (r s d : ℤ) : ℤ := r * (r - 1) + s * (s - 1) - d * (d - 1)

theorem new_row (r s d : ℤ) : cost (r+1) s d - cost r s d = 2*r := by
  unfold cost; ring

theorem new_label (r s d : ℤ) : cost r (s+1) d - cost r s d = 2*s := by
  unfold cost; ring

theorem new_component (r s d : ℤ) :
    cost (r+1) (s+1) (d+1) - cost r s d = 2*(r+s-d) := by
  unfold cost; ring

theorem equal_scale_identity (q k r s d : ℤ) (size : k = 2*q+1)
    (forest : r+s = k+d) :
    2*(cost r s d - q*(r+s)) = (d-1)*(k-d)+(r-s)^2 := by
  have hd : d = r+s-k := by omega
  rw [hd, size]
  unfold cost; ring

theorem unequal_scale_identity (A B k r s d : ℝ) (forest : r+s = k+d) :
    2*(r*(r-1)+s*(s-1)-d*(d-1))-4*(A*r+B*s)
      = k^2+2*k*d-d^2-2*k-2*(A+B)*(k+d)+(r-s-(A-B))^2-(A-B)^2 := by
  have hd : d = r+s-k := by linarith
  rw [hd]; ring

#print axioms pair_classification
#print axioms cycle_obstruction
#print axioms equal_scale_identity
#print axioms unequal_scale_identity
end RamseyTwoTables
