import ScalarFamily
import UniformAtlas
import OAI.Combinatorics.Progressions.Estimates.NativeCommonModelQuadruples
import OAI.Combinatorics.Progressions.Estimates.ComplexPositiveMasks

/-! OpenAI’s four positive masks and finite polynomial chart partition, applied to a complex inverse witness. Registry extraction by Thomas Fredrickson with Codex. -/
namespace Erdos142Scalar
open Real Set OAI.Erdos3
open scoped TensorProduct BigOperators NNReal
theorem mask {n s : ℕ} [NeZero n] {p : ℝ} (hp : 0 ≤ p) {g : ZMod n → ℂ}
    (M : NativeCyclicModel s n p g) (t : Bool × Bool) :
    PositiveCyclicNiltest.{0} s n (p+1) (fun x => complexPositiveMask t (g x)) := by
  rcases M with @⟨L,lie,alg,d,top,add,smul,t2,D,T,hn,hTc,he⟩
  have hb (z) := complexPositiveMask_bounds t ((T.norm_le z).trans (by exact_mod_cast hn))
  let S : D.Niltest (fun _ : Unit => 1) := {
    orbit := T.orbit
    observable := fun z => (complexPositiveMask t (T.observable z) : ℂ)
    normBound := 1
    lipBound := T.lipBound
    norm_le := fun z => by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb z).1, NNReal.coe_one] using (hb z).2
    lipschitz := by
      let := D.metricSpace
      simpa only [one_mul,Function.comp_def] using
        Complex.isometry_ofReal.lipschitz.comp ((complexPositiveMask_lipschitz t).comp T.lipschitz) }
  refine .of_test D le_rfl S (fun z => ⟨rfl,hb z⟩) ⟨hTc.1.mono _ (by linarith),?_⟩ ?_
  · change log (2+1+(T.lipBound:ℝ)) ≤ p+1
    apply (log_le_iff_le_exp (by positivity)).2
    have h := T.observable_budget hTc
    rw [exp_add]
    nlinarith [T.normBound.coe_nonneg, add_one_le_exp (1:ℝ), one_le_exp hp, 
      mul_nonneg (exp_nonneg p) (show 0 ≤ exp 1 - 2 by linarith [add_one_le_exp (1:ℝ)])]
  · intro x
    change complexPositiveMask t (g x) = complexPositiveMask t (T.evalCyclic n (fun _ => x))
    rw [he]

theorem max_norm {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℂ) :
    ∃ i, ‖∑ j, z j‖ ≤ Fintype.card ι * ‖z i‖ := by
  classical
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖) Finset.univ_nonempty
  refine ⟨i,(norm_sum_le _ _).trans ?_⟩
  simpa using Finset.sum_le_sum (fun j (hj : j ∈ Finset.univ) => h j hj)

theorem chooseMask {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) :
    ∃ t, ‖𝔼 x, f x * star (g x)‖ ≤ 4 * ‖𝔼 x, f x*(complexPositiveMask t (g x) : ℂ)‖ := by
  classical
  let z := fun t : Bool × Bool => star (complexMaskCoefficient t) * (𝔼 x, f x*(complexPositiveMask t (g x) : ℂ))
  have eq : (𝔼 x, f x * star (g x)) = ∑ t, z t := by
    simp only [z,Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x hx
    calc
      f x * star (g x) = f x * star (∑ t, complexMaskCoefficient t * (complexPositiveMask t (g x) : ℂ)) :=
        congrArg (fun w => f x * star w) (complexPositiveMask_expansion _)
      _ = _ := by
        rw [star_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
        ring
  obtain ⟨t,h⟩ := max_norm z
  refine ⟨t,?_⟩
  rw [eq]
  simpa [z,norm_mul,complexMaskCoefficient_norm] using h
end Erdos142Scalar
#print axioms Erdos142Scalar.mask
#print axioms Erdos142Scalar.chooseMask
