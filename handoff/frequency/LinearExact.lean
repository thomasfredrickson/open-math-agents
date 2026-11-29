import CircleChart

/-! R1 degree-one scalar inverse from the published Fourier and chart inputs. OpenAI source, Thomas Fredrickson with Codex integration. -/
namespace Erdos142Circle
open Real Set OAI.Erdos3 MvPolynomial
open scoped BigOperators NNReal
theorem linear_inverse : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
  intro A V fourier
  refine ⟨4,by decide,?_⟩
  intro n p hp f hf d m y cube
  obtain ⟨χ,hχ⟩ := fourier n f hf
  obtain ⟨θ,t,a,ha⟩ := char_chart f χ
  have moment : exp (-p)^4 ≤ gowersNorm 2 f^4 := by
    have h := Erdos142Cube.norm_pow_eq 1 f
    change exp (-p)^4 ≤ Erdos142Cube.moment 2 f at cube
    exact cube.trans_eq h.symm
  have hfour : exp (-p)^4 ≤ ‖𝔼 x, f x*star (χ x)‖^2 :=
    moment.trans ((Erdos142Degrees.mean_identity f).le.trans hχ)
  have hsig : exp (-(2*p)) ≤ ‖𝔼 x, f x*star (χ x)‖ := by
    have id : exp (-(2*p)) = exp (-p)^2 := by rw [pow_two,← exp_add];congr 1;ring
    rw [id]
    apply (sq_le_sq₀ (sq_nonneg _) (norm_nonneg _)).mp
    simpa only [← pow_mul,show 2*2=4 by norm_num] using hfour
  have big : 2*p+150 ≤ y := by
    change 2*p+150 ≤ (p+4)^4
    have lower : (6:ℝ)^2 ≤ (p+4)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have high := mul_le_mul_of_nonneg_right (show 6 ≤ (p+4)^2 by nlinarith only [lower]) (sq_nonneg (p+4))
    nlinarith only [hp,high,sq_nonneg (p-2)]
  refine ⟨fun x => (chartFn θ t a x:ℂ),chart_member θ t a (by linarith only [hp,big]),?_⟩
  have h32 : (32:ℝ) ≤ exp 150 := by linarith [add_one_le_exp (150:ℝ)]
  have low : exp (-y) ≤ exp (-(2*p))/exp 150 := by
    rw [← exp_sub]
    apply exp_le_exp.mpr
    linarith only [big]
  apply low.trans
  apply (div_le_iff₀ (exp_pos _)).2
  simp only [Complex.star_def,Complex.conj_ofReal]
  exact (hsig.trans ha).trans (by
    rw [mul_comm (‖_‖:ℝ)]
    exact mul_le_mul_of_nonneg_right h32 (norm_nonneg _))
end Erdos142Circle
#print axioms Erdos142Circle.linear_inverse
