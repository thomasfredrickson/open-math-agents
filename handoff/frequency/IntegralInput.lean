import Mathlib
/-! Proper cyclic integral kernels on the full integer box. OpenAI formal proof, integrated for Thomas Fredrickson’s rectangular route with Codex. -/
namespace Erdos142Integral
open Module
def Input : Prop :=
 ∀ (n : ℕ+) (r : ℕ) (f : (Fin r → ℤ) →+ ZMod n) (R : Fin r → ℕ),
 let w := fun i => (R i:ℤ)
 let D := Finset.Icc (-w) w
 Set.InjOn f D → ∃ b : Basis (Fin r) ℤ f.toIntLinearMap.ker, ∀ i j,
 |((b i).1 j:ℝ)| ≤ r*(2:ℝ)^(r*(r-1)/2+r)/(D.card/(n:ℝ))*(R j+1)
end Erdos142Integral
