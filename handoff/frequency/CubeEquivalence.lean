import CubeLaw
import IntegralShift
import OAI.Combinatorics.Progressions.Geometry.BoxCornerMean

/-! The recovered inverse estimate and the bounded native class used by the actual R1 shift detector. -/
namespace Erdos142Cube
open Real OAI.Erdos3
open scoped BigOperators
def nativeFamily : Family := fun n [_] s p => nativeCyclicFunctions s n p

theorem norm_pow_eq {n : ℕ} [NeZero n] (s : ℕ) (f : ZMod n → ℂ) :
    gowersNorm (s+1) f ^ (2^(s+1) : ℕ) = moment (s+1) f := by
  rw [gowersNorm_pow, ← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
  simp only [moment,mixedCubeProduct,conjugationPower_eq_if_mod,booleanWeight,cubeShift]

theorem iff_native (s C : ℕ) : Inverse nativeFamily s C ↔ CyclicNativeInverse s C := by
  constructor
  · intro h n _ p hp f hf hv
    apply h hp f hf
    rw [← norm_pow_eq]
    exact pow_le_pow_left₀ (exp_nonneg _) hv _
  · intro h n _ p hp f hf hv
    apply h hp f hf
    rw [← norm_pow_eq] at hv
    by_contra! contra
    exact (not_lt_of_ge hv) (pow_lt_pow_left₀ contra (gowersNorm_nonneg s f) (by positivity))

def Input : Prop := ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ Inverse nativeFamily s C

theorem supplied (kernel : Erdos142Integral.Input) (almost : Erdos142Period.Input) : Input := by
  intro s hs
  obtain ⟨C,hC,h⟩ := Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_positive kernel almost s hs
  exact ⟨C,hC,(iff_native s C).2 h⟩

theorem point (input : Input) (_ : Erdos142Integral.Input) (_ : Erdos142Period.Input) (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicNativeInverse s C := by
  obtain ⟨C,hC,h⟩ := input s hs
  exact ⟨C,hC,(iff_native s C).1 h⟩
end Erdos142Cube
#print axioms Erdos142Cube.supplied
#print axioms Erdos142Cube.point
