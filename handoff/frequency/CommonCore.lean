import CommonWitness
import PrimeIndexed
import OAI.Combinatorics.Progressions.Results.Conclusions

/-! OpenAI’s scalar scored-patch construction, specialized directly to cyclic representatives by Thomas Fredrickson with Codex. This proof serves both registry parents. -/
namespace Erdos142Shared
open Real Set OAI.Erdos3 MvPolynomial
open scoped BigOperators NNReal Classical
lemma residues {N : ℕ} [NeZero N] (g : ZMod N → ℝ) :
    (𝔼 z, g z) = 𝔼 i : Fin N, g (i.val : ZMod N) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (𝔼 z : ZMod (n+1), g z) = 𝔼 z : ZMod (n+1), g (z.val : ZMod (n+1))
    simp only [ZMod.natCast_zmod_val]

theorem scored : ∀ s : ℕ, ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N]
      (T a : ZMod N → ℝ) {p : ℝ}, 0 ≤ p → PositiveCyclicNiltest.{0} s N p T →
      exp (-p) ≤ (𝔼 u, a u*T u) → ∃ d : ℕ, ∃ P : PolynomialPatch Unit s d,
      (d:ℝ)+log (2+(P.kernel.lip:ℝ)) ≤ (p+2)^C ∧
      exp (-((p+2)^C)) ≤ 𝔼 u, a u*P.value (fun _ => (u.val:ℝ)) := by
  intro s
  obtain ⟨A,_,convert⟩ := RationalFilteredNilmanifold.nativeIndexed s
  obtain ⟨C,hC,budget⟩ := exists_natPolynomial_fixed_power_budget
    ((Polynomial.X + (Polynomial.X + 2) ^ 2 + 5) ^ A)
  refine ⟨C,hC,?_⟩
  intro N _ T a q hq hT hscore
  rcases hT with @⟨L,lie,alg,s₀,dim,top,add,smul,t2,D,ht,U,hU,hUc,hUeval⟩
  let V := U.raiseStep ht
  let r := raisedNiltestBudget q
  have hqr : q ≤ r := le_raisedNiltestBudget q
  have hv (i : Fin N) : (i.val : ZMod N).val = i.val := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  have heval (i : Fin N) : (V.eval (fun _ : Unit => (i.val:ℤ))).re = T (i.val:ZMod N) := by
    dsimp only [V]
    rw [RationalFilteredNilmanifold.Niltest.raiseStep_eval]
    simpa only [hv,RationalFilteredNilmanifold.Niltest.evalCyclic] using (hUeval (i.val : ZMod N)).symm
  have hsv : exp (-r) ≤ 𝔼 i : Fin N, a (i.val:ZMod N)*(V.eval (fun _ : Unit => (i.val:ℤ))).re := by
    rw [residues] at hscore
    simpa only [heval] using (exp_le_exp.mpr (neg_le_neg hqr)).trans hscore
  obtain ⟨P,hcost,hdet⟩ := convert (D.raiseStep ht) V (fun i => a (i.val:ZMod N)) (hq.trans hqr)
    (U.raiseStep_complexity ht hq hUc) (U.raiseStep_unit_interval ht hU) hsv
  have hb : (r+2)^A ≤ (q+2)^C := by
    have he : r+2=q+(q+2)^2+5 := by dsimp only [r,raisedNiltestBudget]; ring
    rw [he]
    simpa [Polynomial.eval₂_pow] using budget q hq
  refine ⟨_,P,hcost.trans hb,?_⟩
  rw [residues]
  simpa only [hv] using (exp_le_exp.mpr (neg_le_neg hb)).trans hdet

theorem certificate (translated : ∀ (s : ℕ) (hs : 1 ≤ s)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1),
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {p : ℝ}, 2 ≤ p → Odd N →
      Real.exp ((p + 2) ^ C) ≤ N → ∀ f g J : ZMod N → ℝ,
      (∀ x, 0 ≤ f x ∧ f x ≤ Real.exp p) →
      (∀ x, 0 ≤ g x ∧ g x ≤ Real.exp p) →
      (∀ x, 0 ≤ J x ∧ J x ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} s N ((p + 2) ^ C) (Real.exp (-((p + 2) ^ C))) f g →
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-p) * N ∧
        CyclicTranslatedNiltestShiftBound (s - 1) N p (Real.exp (-p))
          (fun x => f x - (1 + epsilon) * g x) J E) (scored : ∀ s : ℕ, ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N]
      (T a : ZMod N → ℝ) {p : ℝ}, 0 ≤ p → PositiveCyclicNiltest.{0} s N p T →
      exp (-p) ≤ (𝔼 u, a u*T u) → ∃ d : ℕ, ∃ P : PolynomialPatch Unit s d,
      (d:ℝ)+log (2+(P.kernel.lip:ℝ)) ≤ (p+2)^C ∧
      exp (-((p+2)^C)) ≤ 𝔼 u, a u*P.value (fun _ => (u.val:ℝ))) : Witness := by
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
  · intro s hs ε he
    obtain ⟨C,hC,shift⟩ := translated s hs he.1 he.2
    refine ⟨C,hC,?_⟩
    intro N _ p hp ho hN f J g hf hJ hg tests
    have base : CyclicNiltestUpperComparison.{0} s N ((p+2)^C) (exp (-((p+2)^C))) f (fun _ => g) := by
      intro L _ _ degree dim _ _ _ _ D hd V hv hc
      exact tests _ (PositiveCyclicNiltest.of_test D hd V hv hc (fun _ => rfl))
    obtain ⟨E,hE,good⟩ := shift N hp ho hN f (fun _ => g) J hf (fun _ => ⟨by linarith [hg.1],hg.2⟩) hJ base
    exact ⟨E,hE,fun h hh v hv => good h hh v hv h⟩
  · intro N _ s q v hv u
    exact (hv.unit_interval u).1
  intro s hs A
  obtain ⟨C,hC,budget⟩ := exists_masked_comparison_budget 1 1 (by norm_num : (0:ℝ)<1)
  obtain ⟨P,_,toPatch⟩ := scored s
  obtain ⟨K,hK,power⟩ := exists_natPolynomial_fixed_power_budget (((Polynomial.X+2)^C+2)^P)
  refine ⟨K,hK,?_⟩
  intro N _ q hq v hv c t φ F hscore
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
  refine ⟨d,fun u => Q.value (fun j => (u j:ℝ)),?_,(exp_le_exp.mpr (neg_le_neg bound)).trans det⟩
  exact ⟨Q.weight,Q.form.center,Q.kernel.value,Q.kernel.lip,Q.weight_mono,
    fun i => ⟨Q.weight_pos i,Q.weight_le i⟩,Q.form.degree,fun z => ⟨Q.kernel.nonneg z,Q.kernel.le_one z⟩,
    Q.kernel.support,Q.kernel.lipschitz,cost.trans bound,fun _ => rfl⟩

theorem closed : Witness := certificate exists_cyclicShiftComparison_translated scored
end Erdos142Shared
