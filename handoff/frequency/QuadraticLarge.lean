import QuadraticSmall
import ScalarProducer

/-! The large-modulus branch of OpenAI’s quadratic inverse, transferred to scalar polynomial coordinates. Thomas Fredrickson with Codex integrated the exact R1 assumptions. -/
namespace Erdos142Quadratic
open Real Set OAI.Erdos3 Erdos142Scalar
open scoped BigOperators
theorem large : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2
  intro A almost kernel energy
  have eb : Erdos142Period.Input := by
    intro n _ B S L M hB hS hL q hq u hu
    exact almost ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩ B S L M hB hS hL q hq u hu
  obtain ⟨B,hB,inv⟩ := Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus energy kernel eb
  obtain ⟨A₀,hA,atlas⟩ := Erdos142Uniform.atlas 2
  let Q := (Polynomial.X + Polynomial.C B)^B
  obtain ⟨C,hC,bd⟩ := exists_natPolynomial_eval_budget (Q+(Q+3)^A₀+2)
  refine ⟨C,hC,?_⟩
  intro n p hp f hf d₀ m y₀ hn cube
  let q := (p+B)^B
  let y := (q+3)^A₀
  let r := (p+C)^C
  have hq : 0 ≤ q := pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B]) _
  have hy : 0 ≤ y := pow_nonneg (by linarith) _
  have bound : q+y+2 ≤ r := by
    simpa [Q,y,q,r,Polynomial.eval₂_pow] using bd p (show 0 ≤ p by linarith)
  have hh : exp (-p) ≤ gowersNorm 3 f := by
    by_contra! h
    have less := pow_lt_pow_left₀ h (gowersNorm_nonneg 2 f) (by decide : (8:ℕ) ≠ 0)
    have ht : exp (-p)^8 ≤ gowersNorm 3 f ^ 8 := cube.trans_eq (Erdos142Cube.norm_pow_eq 2 f).symm
    exact less.not_ge ht
  obtain ⟨g,⟨M⟩,hc⟩ := inv (by linarith) ((exp_le_exp.mpr (by change q ≤ r;linarith only [bound,hy])).trans hn) f hf hh
  obtain ⟨t,ht⟩ := chooseMask f g
  let v := fun x => complexPositiveMask t (g x)
  obtain ⟨m,hm,hmb,d,P,cost,_,value⟩ := atlas (n:ℕ) (by linarith : 0 ≤ q+1) v (mask hq M t)
  let V := fun (j : Fin m) (x : ZMod (n:ℕ)) => (P j).value (fun _ => (x.val:ℝ))
  let z := fun j => 𝔼 x, f x * (V j x : ℂ)
  have total : (𝔼 x, f x * (v x:ℂ)) = ∑ j, z j := by
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x _
    rw [← Finset.mul_sum,← Complex.ofReal_sum]
    rw [value]
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨j,hj⟩ := max_norm z
  simp only [Fintype.card_fin,← total] at hj
  have strong : exp (-q) ≤ (4*(m:ℝ))*‖z j‖ := by
    calc
      exp (-q) ≤ ‖𝔼 x, f x * star (g x)‖ := hc
      _ ≤ 4*‖𝔼 x, f x*(v x : ℂ)‖ := ht
      _ ≤ _ := by linarith only [hj]
  have hb : (m:ℝ) ≤ exp y := by simpa [y,show q+1+2=q+3 by ring] using hmb
  have hmexp : 4*(m:ℝ) ≤ exp (2+y) := by
    rw [exp_add]
    have hfour : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ)=1+1 by norm_num,exp_add]
      nlinarith [add_one_le_exp (1:ℝ),sq_nonneg (exp 1-2)]
    exact mul_le_mul hfour hb (by positivity) (exp_nonneg _)
  have score : exp (-r) ≤ ‖z j‖ := by
    calc
      exp (-r) ≤ exp (-q-(2+y)) := exp_le_exp.mpr (by linarith)
      _ = exp (-q)/exp (2+y) := exp_sub _ _
      _ ≤ _ := (div_le_iff₀ (exp_pos _)).2 (by simpa [mul_comm] using strong.trans (mul_le_mul_of_nonneg_right hmexp (norm_nonneg _)))
  let U := P j
  refine ⟨(fun x => (V j x : ℂ)),⟨d,U.weight,U.form.center,U.kernel.value,U.kernel.lip,U.weight_mono,
    fun i => ⟨U.weight_pos i,U.weight_le i⟩,U.form.degree,fun z => ⟨U.kernel.nonneg z,U.kernel.le_one z⟩,
    U.kernel.support,U.kernel.lipschitz,?_,fun _ => rfl⟩,?_⟩
  · have hcost : (d:ℝ)+log (2+(U.kernel.lip:ℝ)) ≤ y := by simpa [U,y,show q+1+2=q+3 by ring] using cost j
    exact hcost.trans (by linarith)
  · simpa only [Complex.star_def,Complex.conj_ofReal] using score

theorem previous : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.main small large
end Erdos142Quadratic
#print axioms Erdos142Quadratic.large
#print axioms Erdos142Quadratic.previous
