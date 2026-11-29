import ScalarRoutes
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! The Fourier base, quadratic base and higher-degree step in the published cyclic inverse theorem. OpenAI source integrated by Thomas Fredrickson with Codex. -/
namespace Erdos142Degrees
open Real Set OAI.Erdos3 Erdos142Scalar
open scoped BigOperators TensorProduct
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff
abbrev ScalarAt (s : ℕ) := ∃ C : ℕ, 2 ≤ C ∧ Erdos142Cube.Inverse family s C
abbrev NativeAt (s : ℕ) := ∃ C : ℕ, 2 ≤ C ∧ CyclicNativeInverse s C
abbrev PublicAt (s : ℕ) := ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ f : ZMod n → ℂ,
  (∀ x, ‖f x‖ ≤ 1) → exp (-p)^(2^(s+1):ℕ) ≤ Erdos142Cube.moment (s+1) f →
  ∃ g ∈ family n s ((p+k)^k), exp (-((p+k)^k)) ≤ ‖𝔼 x,f x*star (g x)‖

theorem toNative (s : ℕ) (supply : ScalarAt s) : ∃ C : ℕ, 2 ≤ C ∧ Erdos142Cube.Inverse Erdos142Cube.nativeFamily s C := by
  obtain ⟨D,hD,realize⟩ := realize s
  obtain ⟨B,hB,inv⟩ := supply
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

theorem toScalar (s : ℕ) (input : ∃ C : ℕ, 2 ≤ C ∧ Erdos142Cube.Inverse Erdos142Cube.nativeFamily s C) : ScalarAt s := by
  obtain ⟨A,hA,atlas⟩ := Erdos142Uniform.atlas s
  obtain ⟨B,hB,inv⟩ := input
  let Q := (Polynomial.X + Polynomial.C B)^B
  obtain ⟨C,hC,bd⟩ := exists_natPolynomial_eval_budget (Q+(Q+3)^A+2)
  refine ⟨C,hC,?_⟩
  intro n _ p hp f hf cube
  let q := (p+B)^B
  let y := (q+3)^A
  let r := (p+C)^C
  have hq : 0 ≤ q := pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B]) _
  have hy : 0 ≤ y := pow_nonneg (by linarith) _
  have bound : q+y+2 ≤ r := by
    simpa [Q,y,q,r,Polynomial.eval₂_pow] using bd p (show 0 ≤ p by linarith)
  obtain ⟨g,⟨M⟩,hc⟩ := inv hp f hf cube
  obtain ⟨t,ht⟩ := chooseMask f g
  let v := fun x => complexPositiveMask t (g x)
  obtain ⟨m,hm,hmb,d,P,cost,_,value⟩ := atlas n (by linarith : 0 ≤ q+1) v (mask hq M t)
  let V := fun (j : Fin m) (x : ZMod n) => (P j).value (fun _ => (x.val:ℝ))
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

theorem publicOfNative (s : ℕ) (h : NativeAt s) : PublicAt s := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨C,hC,u⟩ := toScalar s ⟨k,hk,(Erdos142Cube.iff_native s k).2 h⟩
  exact ⟨C,hC,fun _ _ hp f hf hm => u hp f hf hm⟩

theorem nativeOfPublic (s : ℕ) (h : PublicAt s) : NativeAt s := by
  obtain ⟨k,hk,h⟩ := h
  have u : Erdos142Cube.Inverse family s k := by
    intro n _ p hp f hf hm
    exact h ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩ p hp f hf hm
  obtain ⟨C,hC,v⟩ := toNative s ⟨k,hk,u⟩
  exact ⟨C,hC,(Erdos142Cube.iff_native s C).1 v⟩
theorem mean_identity {G : Type} [Fintype G] [AddCommGroup G] (f : G → ℂ) :
    gowersNorm 2 f ^ 4 = 𝔼 h, ‖𝔼 x, f x*star (f (x+h))‖^2 := by
  simpa only [gowersNorm_one,Nat.zero_add,show 2^2=4 by norm_num,show 2^1=2 by norm_num,OAI.Erdos3.multiplicativeDerivative] using gowersNorm_derivative 0 f

theorem fourier : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n f hf
  obtain ⟨c,hc⟩ := exists_large_fourier_of_gowers_two f hf
  refine ⟨c,?_⟩
  rw [← mean_identity]
  simpa only [← pow_mul,finiteFourierCoeff,show 2*2=4 by norm_num] using pow_le_pow_left₀ (sq_nonneg _) hc 2

theorem fromFourier (input : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1) : CyclicNativeInverse 1 2 := by
  intro N _ p hp f hf hG
  obtain ⟨χ, h⟩ := input ⟨N,Nat.pos_of_ne_zero (NeZero.ne N)⟩ f hf
  change AddChar (ZMod N) ℂ at χ
  have hfour : gowersNorm 2 f ^ 4 ≤ ‖finiteFourierCoeff f χ‖^2 := (mean_identity f).le.trans h
  have hχ : gowersNorm 2 f ^ 2 ≤ ‖finiteFourierCoeff f χ‖ := by
    apply (sq_le_sq₀ (sq_nonneg _) (norm_nonneg _)).mp
    simpa only [← pow_mul,show 2*2=4 by norm_num] using hfour
  obtain ⟨T, hTn, hTc, hTeval⟩ := exists_cyclic_character_niltest χ
  have h12 : (12 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
  have h2p : 2 * p ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
  have hcorr : Real.exp (-(2 * p)) ≤ ‖finiteFourierCoeff f χ‖ := by
    calc
      _ = Real.exp (-p) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      _ ≤ gowersNorm 2 f ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) hG 2
      _ ≤ _ := hχ
  let F : NativeCyclicModel 1 N ((p + 2) ^ 2) (fun x => χ x) := {
    L := RationalTorus.Algebra 1
    dim := 1
    model := RationalTorus.nilmanifold 1
    test := T
    norm := hTn
    complexity := hTc.mono h12
    eval := fun x => (hTeval x).symm }
  exact ⟨fun x => χ x, ⟨F⟩, (Real.exp_le_exp.mpr (neg_le_neg h2p)).trans hcorr⟩

theorem linear : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
  intro A V input
  exact publicOfNative 1 ⟨2,le_rfl,fromFourier input⟩

theorem quadratic : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3
  intro A V almost kernel energy
  have eb : Erdos142Period.Input := by
    intro n _ B S L M hB hS hL q hq u hu
    exact almost ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩ B S L M hB hS hL q hq u hu
  exact publicOfNative 2 (Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_two energy kernel eb)

theorem raiseDegree : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4
  intro A V almost kernel energy d ih
  have eb : Erdos142Period.Input := by
    intro n _ B S L M hB hS hL q hq u hu
    exact almost ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩ B S L M hB hS hL q hq u hu
  obtain ⟨k,hk,lower⟩ := nativeOfPublic (d+2) ih
  exact publicOfNative (d+3) (Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_step energy kernel eb d lower)

theorem replay : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.main fourier linear quadratic raiseDegree
end Erdos142Degrees
#print axioms Erdos142Degrees.fourier
#print axioms Erdos142Degrees.linear
#print axioms Erdos142Degrees.quadratic
#print axioms Erdos142Degrees.raiseDegree
#print axioms Erdos142Degrees.replay
