import IntegralPoint
import PeriodCore
import Lean
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Offline replay of the compiled OpenAI proof. Each new theorem receives the real finite moment estimate and is checked again by the Lean kernel. Port and extraction by Thomas Fredrickson with Codex. -/
open Lean Meta Elab Command

private def supplyIntegralKernel (pairs : List (Name × Name)) : MetaM Unit := do
  let mut seen : NameMap Name := {}
  seen := seen.insert `OAI.Erdos3.exists_proper_cyclic_kernel_basis `Erdos142Integral.point
  for (oldName, newName) in pairs do
    let env ← getEnv
    let some (.thmInfo old) := env.checked.get.find? oldName | throwError "missing theorem {oldName}"
    withLocalDeclD `sample (mkConst `Erdos142Integral.Input) fun h => do
      let value := old.value.replace fun e => match e with
        | .const c us => (seen.find? c).map fun r => mkApp (mkConst r us) h
        | _ => none
      let newTy ← mkForallFVars #[h] old.type
      let newVal ← mkLambdaFVars #[h] value
      addDecl (.thmDecl { name := newName, levelParams := old.levelParams, type := newTy, value := newVal })
    seen := seen.insert oldName newName

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  supplyIntegralKernel [
    (`OAI.Erdos3.exists_proper_affine_torus_basis, `Erdos142IntegralDerived.OAI.Erdos3.exists_proper_affine_torus_basis),
    (`OAI.Erdos3.exists_controlled_cyclic_torus_model, `Erdos142IntegralDerived.OAI.Erdos3.exists_controlled_cyclic_torus_model),
    (`OAI.Erdos3.exists_localized_cyclic_torus_chart, `Erdos142IntegralDerived.OAI.Erdos3.exists_localized_cyclic_torus_chart),
    (`OAI.Erdos3.exists_local_affine_polynomial_family, `Erdos142IntegralDerived.OAI.Erdos3.exists_local_affine_polynomial_family),
    (`OAI.Erdos3.NativeRankRelation.CommonData.exists_common_local_marked_family, `Erdos142IntegralDerived.OAI.Erdos3.NativeRankRelation.CommonData.exists_common_local_marked_family),
    (`OAI.Erdos3.NativeRankRelation.CommonData.CorrelatedAffineComparison.localMarkedFamily, `Erdos142IntegralDerived.OAI.Erdos3.NativeRankRelation.CommonData.CorrelatedAffineComparison.localMarkedFamily),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_marked_family, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_marked_family),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_induced_family, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_local_induced_family),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_native_product_correlation, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_product_correlation),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_descent, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_descent),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_zero_reduction, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_rank_zero_reduction),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_retained_inverse_intervals, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_inverse_intervals),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_retained_target_cube_intervals, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_target_cube_intervals),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_retained_sum_target_intervals, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_sum_target_intervals),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_retained_cyclic_sum, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_cyclic_sum),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_pair_factors, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_pair_factors),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_sampled_exchange, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_sampled_exchange),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_cyclic_comparison, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_cyclic_comparison),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_original_integration, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_retained_mixed_original_integration),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_rows, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_rows),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_residual_cross_rows, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_residual_cross_rows),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_gowers, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_gowers),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_correlation_large_modulus, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_mixed_primitive_correlation_large_modulus),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_step, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_step),
    (`OAI.Erdos3.exists_local_affine_scalar_chart, `Erdos142IntegralDerived.OAI.Erdos3.exists_local_affine_scalar_chart),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_local_frequency, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_local_frequency),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_bounded_mixed_correlation, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_bounded_mixed_correlation),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_native_mixed_correlation, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_native_mixed_correlation),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_fixed_mixed_correlation, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_fixed_mixed_correlation),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_corner_model, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_corner_model),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_reflected_model, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_reflected_model),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_cyclic_antisymmetric, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_cyclic_antisymmetric),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_antisymmetric_box, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_antisymmetric_box),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_correlator, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_correlator),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_step_drop, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_step_drop),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_orbit_factors, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_pair_orbit_factors),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_global_exchange, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_global_exchange),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_original_integration, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_original_integration),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_primitive_correlation_large_modulus),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_two, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_two),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_add_two, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_add_two),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_positive, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicNativeInverse_positive),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_native_detector_of_gowers, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_native_detector_of_gowers),
    (`Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_testingFamily_native_detectors, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_testingFamily_native_detectors),
    (`Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_testingFamily_native_detectors, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_testingFamily_native_detectors),
    (`Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.PositiveShiftBasis.exists_bounded_native_contradiction),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_step, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_step),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_succ, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_succ),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_positive, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_positive),
    (`Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated, `Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated)]

namespace Erdos142Integral
open Real Set OAI.Erdos3 MvPolynomial Module
open scoped BigOperators NNReal Classical Pointwise

def ShiftAt (s : ℕ) (epsilon : ℝ) (C : ℕ) : Prop :=
 ∀ (N : ℕ) [NeZero N] {p : ℝ}, 2 ≤ p → Odd N →
      Real.exp ((p + 2) ^ C) ≤ N → ∀ f g J : ZMod N → ℝ,
      (∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p) →
      (∀ x, 0 ≤ g x ∧ g x ≤ Real.exp p) →
      (∀ x, 0 ≤ J x ∧ J x ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C) (Real.exp (-((p + 2) ^ C))) f g →
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-p) * N ∧
        CyclicTranslatedNiltestShiftBound (s - 1) N p (Real.exp (-p))
          (fun x => f x - (1 + epsilon) * g x) J E
def ChartAt (s K : ℕ) : Prop :=
 ∀ (N : ℕ) [NeZero N] q, 13 ≤ q →
 ∀ v, PositiveCyclicNiltest.{0} s N q v → ∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool) (F : ZMod N → ℝ),
 let φ := fun u => (1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2
 let y := (q+2)^K
 exp (-q) ≤ (𝔼 u, F u*φ u*v u) → ∃ (d : ℕ) (w : Fin d → ℕ)
 (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
 Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
 (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧
 (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+Real.log (2+L) ≤ y ∧
 exp (-y) ≤ 𝔼 u : ZMod N, F u*∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
 (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))

theorem chart (s : ℕ) (hs : 1 ≤ s) : ∃ K : ℕ, 2 ≤ K ∧ ChartAt s K := by
  obtain ⟨C,hC,budget⟩ := exists_masked_comparison_budget 1 1 (by norm_num : (0:ℝ)<1)
  obtain ⟨P,_,toPatch⟩ := Erdos142Shared.scored s
  obtain ⟨K,hK,power⟩ := exists_natPolynomial_fixed_power_budget (((Polynomial.X+2)^C+2)^P)
  refine ⟨K,hK,?_⟩
  intro N _ q hq v hv c t F φ y hscore
  let R := (q+2)^C
  have hR : 0 ≤ R := pow_nonneg (by linarith) _
  obtain ⟨_,_,strict,hprod,_⟩ := budget q (by linarith)
  simp only [max_self,pow_one] at strict hprod
  have hφ : PositiveCyclicNiltest.{0} s N (q+2) φ :=
    (positiveCyclicNiltest_characterMask hs c t).mono le_rfl (by linarith)
  have lack : ¬CyclicNiltestUpperComparison.{0} s N R (exp (-R)) F (fun _ => 0) := by
    intro comp
    have mult : CyclicNiltestUpperComparison.{0} s N (q+2) (exp (-R))
        (fun u => F u*φ u) (fun u => 0*φ u) :=
      hφ.mul_upperComparison (low := s) (@comp) le_rfl (by linarith) hprod
    have test := mult.test_positive (show PositiveCyclicNiltest.{0} s N q v from hv)
      (by linarith : q ≤ q+2)
    simp only [zero_mul,sub_zero] at test
    have hlt : q < R := by dsimp [R]; linarith only [strict]
    exact ((exp_lt_exp.mpr (neg_lt_neg hlt)).trans_le hscore).not_ge test
  obtain ⟨V,hV,pos⟩ := exists_positive_score_of_not_upperComparison lack
  simp only [sub_zero] at pos
  obtain ⟨d,Q,cost,det⟩ := toPatch V F hR hV pos.le
  have bound : (R+2)^P ≤ (q+2)^K := by
    simpa [R,Polynomial.eval₂_pow] using power q (show 0 ≤ q by linarith)
  exact ⟨d,Q.weight,Q.form.center,Q.kernel.value,Q.kernel.lip,Q.weight_mono,
    fun i => ⟨Q.weight_pos i,Q.weight_le i⟩,Q.form.degree,fun z => ⟨Q.kernel.nonneg z,Q.kernel.le_one z⟩,
    Q.kernel.support,Q.kernel.lipschitz,cost.trans bound,(exp_le_exp.mpr (neg_le_neg bound)).trans det⟩
theorem offset {P : Prop} (Q : ℕ → Prop) (h : P → ∃ C : ℕ, 2 ≤ C ∧ Q C) :
    ∃ k : ℕ, P → Q (k+2) := by
  by_cases hp : P
  · obtain ⟨C,hC,hQ⟩ := h hp
    exact ⟨C-2,fun _ => (show C-2+2=C by omega) ▸ hQ⟩
  · exact ⟨0,fun hp' => (hp hp').elim⟩
theorem remaining : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  choose K hK using fun s => offset (ChartAt s) (chart s)
  have budget (s : ℕ) (e : ℝ) := offset (P := 1 ≤ s ∧ e ∈ Ioo (0:ℝ) 1 ∧ Erdos142Period.Input ∧ Input)
    (ShiftAt s e) (fun h => Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated h.2.2.2 h.2.2.1 s h.1 h.2.1.1 h.2.1.2)
  choose C hC using budget
  refine ⟨K,C,?_⟩
  intro n G
  let T := fun s p (v : G → ℝ) => PositiveCyclicNiltest.{0} s n p v
  refine ⟨T,?_,?_,?_,?_⟩
  · intro s p hp
    let D := RationalTorus.trivialNilmanifold 0
    let V := RationalFilteredNilmanifold.Niltest.const D (fun _ : Unit => 1) 1
    apply PositiveCyclicNiltest.of_test D (Nat.zero_le s) V
    · intro z; norm_num [V,RationalFilteredNilmanifold.Niltest.const]
    · exact RationalTorus.trivialNilmanifold_const_one_complexity 0 _ hp
    · intro x; simp [V,RationalFilteredNilmanifold.Niltest.evalCyclic]
  · intro s p q hp v hv
    exact hv.mono le_rfl hp
  · intro s p v hv u
    exact (hv.unit_interval u).1
  intro s hs
  refine ⟨?_,?_⟩
  · intro almost basis e he p hp y ho hN f J g I hf hJ hg tests
    have eb : Erdos142Period.Input := by
      intro N _ A S L M hA hS hL q hq u hu
      exact almost ⟨N,Nat.pos_of_ne_zero (NeZero.ne N)⟩ A S L M hA hS hL q hq u hu
    have shift := hC s e ⟨hs,he,eb,basis⟩
    have cmp : CyclicNiltestUpperComparison.{0} s n y (exp (-y)) f (fun _ => g) := by
      intro L _ _ degree dim _ _ _ _ D hd V hv hc
      exact tests _ (PositiveCyclicNiltest.of_test D hd V hv hc (fun _ => rfl))
    obtain ⟨E,hE,good⟩ := shift n hp ho hN f (fun _ => g) J (fun x => ⟨hf.1 x,hf.2 x⟩)
      (fun _ => ⟨by linarith [hg.1],hg.2⟩) (fun x => ⟨hJ.1 x,hJ.2 x⟩) cmp
    exact ⟨E,hE,fun h hh v hv => good h hh v hv h⟩
  intro q hq v hv c t F y hscore
  exact hK s hs n q hq v hv c t F hscore

end Erdos142Integral
#print axioms Erdos142Integral.remaining
