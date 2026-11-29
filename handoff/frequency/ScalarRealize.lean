import ScalarFamily
import OAI.Combinatorics.Progressions.Polynomial.PolynomialCoefficientNormalization
import OAI.Combinatorics.Progressions.Nilpotent.PolynomialPatchWeightedChartNiltest
import OAI.Combinatorics.Progressions.Estimates.NativeCommonModelQuadruples

/-! The shear model and coefficient reduction from OpenAI’s port realize every scalar patch as an admissible bounded native function. Thomas Fredrickson with Codex integrated the R1 coordinate conventions. -/
namespace Erdos142Scalar
open Real Set OAI.Erdos3 MvPolynomial
open scoped NNReal BigOperators TensorProduct Classical

theorem realize (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} [NeZero n] {p : ℝ}, 1 ≤ p →
    ∀ g ∈ family n s p, g ∈ nativeCyclicFunctions s n ((p+2)^C) := by
  obtain ⟨C,hC,budget⟩ := exists_normalized_patch_niltest_budget s
  refine ⟨C,hC,?_⟩
  intro n _ p hp g hg
  rcases hg with ⟨d,w,P,b,L,hw,lim,deg,unitv,support,lip,cost,value⟩
  let A : PolynomialPatch Unit s d := {
    weight := w
    weight_pos := fun i => (lim i).1
    weight_le := fun i => (lim i).2
    weight_mono := hw
    form := ⟨P,fun i => deg i⟩
    kernel := ⟨b,fun x => (unitv x).1,fun x => (unitv x).2,support,L,lip⟩ }
  obtain ⟨B,hwB,hb,hcoeff,heval⟩ := A.exists_coefficient_normalized
  letI := polynomialShearIndexFintype B.weight B.weight_pos
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra B.weight ℚ)
  letI := IsModuleTopology.topologicalAddGroup ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra B.weight ℚ)
  letI := realification_moduleTopology_t2 (polynomialShearOrderedBasis B.weight)
  have hd : (d:ℝ) ≤ p := by linarith [log_nonneg (show (1:ℝ) ≤ 2+L by linarith [L.coe_nonneg])]
  have hLip : (B.kernel.lip:ℝ) ≤ exp p := by
    rw [hb]
    change (L:ℝ) ≤ exp p
    have hlog : log (2+(L:ℝ)) ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
    linarith [(log_le_iff_le_exp (show 0 < 2+(L:ℝ) by positivity)).1 hlog]
  obtain ⟨T,ht,htc,htv⟩ := budget B p (by linarith) (by simpa using hp) hd hcoeff hLip
  have hnorm : ∀ x, ‖T.observable x‖ ≤ 1 := by
    intro x
    have hu := ht x
    have heq : T.observable x = ((T.observable x).re : ℂ) := Complex.ext rfl (by simpa using hu.1)
    calc
      ‖T.observable x‖ = ‖((T.observable x).re : ℂ)‖ := congrArg _ heq
      _ = (T.observable x).re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.2.1]
      _ ≤ 1 := hu.2.2
  let U := {T with normBound := min 1 T.normBound, norm_le := fun x => le_min (hnorm x) (T.norm_le x)}
  refine ⟨{
      L := PolynomialShearLieAlgebra B.weight ℚ
      dim := Fintype.card (PolynomialShearIndex B.weight)
      model := polynomialShearNilmanifold B.weight s B.weight_le
      test := U
      norm := min_le_left _ _
      complexity := ⟨htc.1,?_⟩
      eval := ?_ }⟩
  · apply le_trans _ htc.2
    apply Real.log_le_log (by positivity)
    change 2+((min 1 T.normBound : ℝ≥0):ℝ)+(T.lipBound:ℝ) ≤ 2+(T.normBound:ℝ)+(T.lipBound:ℝ)
    have hmin : ((min 1 T.normBound : ℝ≥0):ℝ) ≤ (T.normBound:ℝ) := NNReal.coe_le_coe.mpr (min_le_right _ _)
    linarith only [hmin]
  · intro u
    change g u = T.eval (fun _ => (u.val : ℤ))
    rw [htv,heval]
    simp only [Int.cast_natCast]
    exact value u
end Erdos142Scalar
#print axioms Erdos142Scalar.realize
