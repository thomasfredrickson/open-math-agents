import Mathlib

/-! Scalar tests given by triangular weighted polynomials on integer coordinates.
The bounds match the R1 shift’s chart. OpenAI mathematics, Thomas Fredrickson with Codex integration. -/
namespace Erdos142Scalar
open Real Set MvPolynomial
open scoped NNReal BigOperators
def family (n : ℕ) [NeZero n] (s : ℕ) (p : ℝ) : Set (ZMod n → ℂ) :=
  {g | ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
      (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧
      LipschitzWith L b ∧ d + log (2+L) ≤ p ∧
      ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i : ℝ) -
        aeval (Sum.elim (fun _ => (u.val : ℝ)) (fun j => (z (j.castLE i.isLt.le) : ℝ))) (P i))) : ℝ)}
end Erdos142Scalar
