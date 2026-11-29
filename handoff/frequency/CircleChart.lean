import CircleKernel
import DegreeRoutes

/-! OpenAI's degree-one Fourier character represented by eight scalar torus cells and four positive masks. Registry integration by Thomas Fredrickson with Codex. -/
namespace Erdos142Circle
open Real Set OAI.Erdos3 MvPolynomial
open scoped BigOperators NNReal

theorem char_phase {n : ℕ} [NeZero n] (χ : AddChar (ZMod n) ℂ) :
    ∃ a : ℝ, ∀ x : ZMod n, CircleFourier.character (((x.val:ℝ)*a : ℝ) : CircleFourier.Circle) = χ x := by
  obtain ⟨r,hr⟩ := AddChar.zmodAddEquiv.surjective χ
  obtain ⟨a,ha⟩ := CyclicBohr.exists_real_frequency_phase r
  exact ⟨a,fun x => (ha x).trans (congrArg (fun ψ : AddChar (ZMod n) ℂ => ψ x) hr)⟩

noncomputable def chartFn {n : ℕ} [NeZero n] (θ : ℝ) (t : Bool × Bool) (a : Index) (x : ZMod n) : ℝ :=
  (localized t a).periodicValue ((fun _ => (x.val:ℝ)*θ) - center a)

theorem chart_member {n : ℕ} [NeZero n] (θ : ℝ) (t : Bool × Bool) (a : Index) {p : ℝ} (hp : 150 ≤ p) :
    (fun x : ZMod n => (chartFn θ t a x : ℂ)) ∈ Erdos142Scalar.family n 1 p := by
  let B := localized t a
  let P := fun i : Fin 1 => (θ • (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin i) ℝ)) - C (center a i)
  refine ⟨1,fun _ => 1,P,B.value,B.lip,monotone_const,fun _ => ⟨le_rfl,le_rfl⟩,?_,
    fun x => ⟨B.nonneg x,B.le_one x⟩,B.support,B.lipschitz,?_,?_⟩
  · intro i
    apply (weightedSupportLE _ _).sub_mem
    · exact (weightedSupportLE _ _).smul_mem θ (weightedSupportLE_X _ (Sum.inl ()))
    · exact weightedSupportLE_C _ _ _
  · have leLip : (B.lip:ℝ) ≤ 144 := by
      change ((torusGridKernel 1 8 (by decide) a).lip:ℝ) + 2*π ≤ 144
      rw [torusGridKernel_lip]
      norm_num
      linarith [pi_lt_four]
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < 2+(B.lip:ℝ))
    norm_num only [Nat.cast_one]
    linarith
  · intro x
    apply congrArg Complex.ofReal
    change (∑' z : Fin 1 → ℤ, B.value (fun i => (z i:ℝ)-((x.val:ℝ)*θ-center a i))) = _
    apply tsum_congr
    intro z
    apply congrArg B.value
    funext i
    simp [P,Algebra.smul_def,mul_comm]

theorem char_chart {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (χ : AddChar (ZMod n) ℂ) :
    ∃ (θ : ℝ) (t : Bool × Bool) (a : Index),
    ‖𝔼 x, f x * star (χ x)‖ ≤ 32*‖𝔼 x, f x*(chartFn θ t a x:ℂ)‖ := by
  obtain ⟨θ,phase⟩ := char_phase χ
  obtain ⟨t,ht⟩ := Erdos142Scalar.chooseMask f χ
  let z (a : Index) := 𝔼 x, f x*(chartFn θ t a x:ℂ)
  have eq : (𝔼 x, f x*(complexPositiveMask t (χ x):ℂ)) = ∑ a, z a := by
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x _
    rw [← Finset.mul_sum,← Complex.ofReal_sum,← phase]
    exact congrArg (fun v : ℝ => f x*(v:ℂ)) (partition t ((x.val:ℝ)*θ)).symm
  obtain ⟨a,ha⟩ := Erdos142Scalar.max_norm z
  rw [← eq] at ha
  have hc : Fintype.card Index = 8 := by simp [Index]
  rw [hc] at ha
  refine ⟨θ,t,a,?_⟩
  change _ ≤ 32*‖z a‖
  push_cast at ha
  linarith only [ht,ha]

end Erdos142Circle
#print axioms Erdos142Circle.chart_member
#print axioms Erdos142Circle.char_chart
