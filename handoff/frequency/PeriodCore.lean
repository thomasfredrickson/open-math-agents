import PeriodKernel
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
namespace Erdos142Period
open Real Set OAI.Erdos3 MvPolynomial
open scoped BigOperators NNReal Classical Pointwise
theorem remaining : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  let T := fun (N : ℕ) [NeZero N] s p v => PositiveCyclicNiltest.{0} s N p v
  refine ⟨T,⟨?_,?_,?_⟩,?_,?_⟩
  · intro N _ s p hp
    let D := RationalTorus.trivialNilmanifold 0
    let V := RationalFilteredNilmanifold.Niltest.const D (fun _ : Unit => 1) 1
    apply PositiveCyclicNiltest.of_test D (Nat.zero_le s) V
    · intro z; norm_num [V,RationalFilteredNilmanifold.Niltest.const]
    · exact RationalTorus.trivialNilmanifold_const_one_complexity 0 _ hp
    · intro x; simp [V,RationalFilteredNilmanifold.Niltest.evalCyclic]
  · intro N _ s p q v hp hv
    exact hv.mono le_rfl hp
  · intro given s hs ε he
    obtain ⟨C,hC,shift⟩ := Erdos142PeriodDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated given s hs he.1 he.2
    refine ⟨C,hC,?_⟩
    intro N _ p hp ho hN f J g hf hJ hg tests
    have base : CyclicNiltestUpperComparison.{0} s N ((p+2)^C) (exp (-((p+2)^C))) f (fun _ => g) := by
      intro L _ _ degree dim _ _ _ _ D hd V hv hc
      exact tests _ (PositiveCyclicNiltest.of_test D hd V hv hc (fun _ => rfl))
    obtain ⟨E,hE,good⟩ := shift N hp ho hN f (fun _ => g) J (fun x => ⟨hf.1 x,hf.2 x⟩) (fun _ => ⟨by linarith [hg.1],hg.2⟩) (fun x => ⟨hJ.1 x,hJ.2 x⟩) base
    exact ⟨E,hE,fun h hh v hv => good h hh v hv h⟩
  · intro N _ s q v hv u
    exact (hv.unit_interval u).1
  intro s hs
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


theorem manuscript_remaining : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := remaining
end Erdos142Period
#print axioms Erdos142Period.remaining
