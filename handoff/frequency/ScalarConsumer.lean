import ScalarRealize
import CubeEquivalence

/-! A scalar cube inverse supplies the bounded native inverse with polynomial loss. OpenAI geometry, integrated by Thomas Fredrickson with Codex. -/
namespace Erdos142Scalar
open Real Set OAI.Erdos3
open scoped BigOperators
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff
abbrev Input : Prop := ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ Erdos142Cube.Inverse family s C

theorem native (supply : Input) : Erdos142Cube.Input := by
  intro s hs
  obtain ⟨D,hD,realize⟩ := realize s
  obtain ⟨B,hB,inv⟩ := supply s hs
  let Q := (Polynomial.X + Polynomial.C B)^B
  obtain ⟨C,hC,bd⟩ := exists_natPolynomial_eval_budget ((Q+2)^D+Q)
  refine ⟨C,hC,?_⟩
  intro n _ p hp f hf hcube
  let u := (p+B)^B
  have hu : 1 ≤ u := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) B]) 
  have bound : (u+2)^D+u ≤ (p+C)^C := by
    simpa [Q,u,Polynomial.eval₂_pow] using bd p (show 0 ≤ p by linarith)
  obtain ⟨g,hg,hcorr⟩ := inv hp f hf hcube
  obtain ⟨M⟩ := realize hu g hg
  refine ⟨g,⟨{M with complexity := M.complexity.mono (by linarith only [bound,hu])}⟩,?_⟩
  apply (exp_le_exp.mpr (neg_le_neg ?_)).trans hcorr
  change u ≤ _
  linarith only [bound,pow_nonneg (by linarith : 0 ≤ u+2) D]

theorem nativePoint (h : Input) (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicNativeInverse s C := by
  obtain ⟨C,hC,h⟩ := native h s hs
  exact ⟨C,hC,(Erdos142Cube.iff_native s C).1 h⟩
end Erdos142Scalar
#print axioms Erdos142Scalar.nativePoint
