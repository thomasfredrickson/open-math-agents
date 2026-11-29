import IntegralInput
import OAI.Combinatorics.Progressions.Linear.ProperCyclicKernelBasis
namespace Erdos142Integral
open OAI.Erdos3 Module
open scoped Pointwise
theorem mem_box {r : ℕ} (R : Fin r → ℕ) (x : Fin r → ℤ) :
    x ∈ Finset.Icc (-(fun i => (R i : ℤ))) (fun i => (R i : ℤ)) ↔ ∀ i, |x i| ≤ (R i : ℤ) := by
  rw [Finset.mem_Icc]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩,fun h =>
    ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩⟩

theorem rearrange (r : ℕ) (d : ℝ) :
    properCyclicKernelBasisBound r d = r*(2:ℝ)^(r*(r-1)/2+r)/d := by
  unfold properCyclicKernelBasisBound BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant
  rw [pow_add,mul_assoc]

end Erdos142Integral
