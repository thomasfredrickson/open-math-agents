import Mathlib

/-! OpenAI’s cyclic inverse estimate, written using the Boolean cube and a specified class of bounded complex test functions. Thomas Fredrickson with Codex extracted this formulation for the rectangular R1 shift. -/
namespace Erdos142Cube
open Real
open scoped BigOperators
noncomputable def moment {n : ℕ} [NeZero n] (d : ℕ) (f : ZMod n → ℂ) : ℝ :=
  (𝔼 h : Fin d → ZMod n, 𝔼 x : ZMod n, ∏ v : Fin d → Bool,
    let z := f (x + ∑ i, if v i then h i else 0)
    if (∑ i, if v i then 1 else 0 : ℕ) % 2 = 0 then z else star z).re

abbrev Family := (n : ℕ) → [NeZero n] → ℕ → ℝ → Set (ZMod n → ℂ)
def Inverse (M : Family) (s C : ℕ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {p : ℝ}, 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    exp (-p) ^ (2^(s+1) : ℕ) ≤ moment (s+1) f →
    ∃ g ∈ M n s ((p+C)^C), exp (-((p+C)^C)) ≤ ‖𝔼 x, f x * star (g x)‖
end Erdos142Cube
