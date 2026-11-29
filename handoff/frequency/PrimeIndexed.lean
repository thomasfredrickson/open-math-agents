import PrimeConversion
import OAI.Combinatorics.Progressions.Sampling.IntegralScoredKernel

/-! The two published score-to-patch arguments specialized in source to Unit and Fin N.
OpenAI mathematics (3344da59991e). Thomas Fredrickson with Codex supplied the registry specialization. -/
namespace OAI.Erdos3.RationalFilteredNilmanifold
open Module
open scoped TensorProduct BigOperators
theorem nativeIndexed (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} {L : Type}
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
      (a : Fin N → ℝ) {p : ℝ},
      0 ≤ p → T.ComplexityLE p → T.UnitIntervalValued →
      Real.exp (-p) ≤ (𝔼 x, a x * (T.eval (fun _ : Unit => (x.val:ℤ))).re) →
      ∃ P : PolynomialPatch Unit s (finrank ℚ L),
        (finrank ℚ L : ℝ) + Real.log (2 + (P.kernel.lip : ℝ)) ≤ (p + 2) ^ C ∧
        Real.exp (-((p + 2) ^ C)) ≤
          (𝔼 x, a x * P.value (fun _ => (x.val:ℝ))) := by
  obtain ⟨C, hC, hkernel⟩ := exists_integral_scored_kernel s
  refine ⟨C + 1, by omega, ?_⟩
  intro N L _ _ d _ _ _ _ D T a p hp hT hpositive hscore
  obtain ⟨E, omega, _, hmono, hcentral, hweights, hlayers, hgrid, _, _, hcoords,
    _, r, z, phi, hr, _, _, _, hphi, hsource, V, _, hV, hscoreV, hinner,
    Phi, hPhiCost, hPhi, _⟩ := hkernel D T a (fun (i : Fin N) (_ : Unit) => (i.val:ℤ)) hp hT hpositive hscore
  let := E.metricSpace
  let P := E.filtration.orderedPolynomialPatch E.basis omega hlayers
    (fun i => (hweights i).1) (fun i => (hweights i).2) hmono (E.grid : ℝ) z⁻¹ V.orbit Phi
  have hsupport : Function.support (fun x => (V.observable x).re) ⊆ phi.target := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := hinner (V.realObservable_tsupport (subset_closure hx))
    exact phi.map_source (closedBox_subset_chart_source phi hr hsource hv)
  have hvalue (v : Unit → ℝ) : P.value v = (V.evalReal v).re := by
    let : MetricSpace (E.filtration.realification.Group ⧸
      E.lattice.map NilpotentLieBCHGroup.realificationHom) := E.metricSpace
    exact E.filtration.orderedPolynomialPatch_chart_value E.basis omega hlayers E.lattice
      hcentral (fun i => (hweights i).1) (fun i => (hweights i).2) hmono E.grid
      (by omega) hcoords z V.orbit phi hphi (fun x => (V.observable x).re) hsupport Phi hPhi v
  have heval (v : Unit → ℤ) : P.value (fun j => (v j : ℝ)) = (V.eval v).re :=
    (hvalue _).trans (congrArg Complex.re (V.evalReal_integer v))
  have hpow : 0 ≤ (p + 2) ^ C := pow_nonneg (by linarith) C
  have hbudget : 2 * (p + 2) ^ C ≤ (p + 2) ^ (C + 1) := by
    rw [pow_succ]
    nlinarith
  refine ⟨P, ?_, ?_⟩
  · have hdim := hV.1.1
    change (finrank ℚ L : ℝ) ≤ (p + 2) ^ C at hdim
    change (finrank ℚ L : ℝ) + Real.log (2 + (Phi.lip : ℝ)) ≤ _
    linarith
  · have hmonoBudget : (p + 2) ^ C ≤ (p + 2) ^ (C + 1) := by linarith
    apply (Real.exp_le_exp.mpr (neg_le_neg hmonoBudget)).trans
    have hfin (i : Fin N) : P.value (fun _ => (i.val:ℝ)) =
        (V.eval (fun _ : Unit => (i.val:ℤ))).re := by
      simpa only [Int.cast_natCast] using heval (fun _ : Unit => (i.val:ℤ))
    simpa only [hfin] using hscoreV

end OAI.Erdos3.RationalFilteredNilmanifold
namespace Erdos142Direct
open OAI.Erdos3 Real Set
open scoped NNReal TensorProduct BigOperators

theorem convertIndexed : PrimeConversion := by
  intro k hk patch
  obtain ⟨A,_,convert⟩ := RationalFilteredNilmanifold.nativeIndexed (k-2)
  obtain ⟨C,hC,budget⟩ := exists_natPolynomial_fixed_power_budget
    ((Polynomial.X + (Polynomial.X + 2) ^ 2 + 5) ^ A)
  refine ⟨C,hC,?_⟩
  intro N hpN q T a hq hT hscore y
  letI : NeZero N := ⟨hpN.ne_zero⟩
  rcases hT with @⟨L,lie,alg,s,dim,top,add,smul,t2,D,ht,U,hU,hUc,hUeval⟩
  let V := U.raiseStep ht
  let r := raisedNiltestBudget q
  have hqr : q ≤ r := le_raisedNiltestBudget q
  have heval (i : Fin N) : (V.eval (fun _ : Unit => (i.val:ℤ))).re = T i.val := by
    have hv : (i.val : ZMod N).val = i.val := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
    dsimp only [V]
    rw [RationalFilteredNilmanifold.Niltest.raiseStep_eval]
    simpa only [hv,RationalFilteredNilmanifold.Niltest.evalCyclic] using (hUeval (i.val : ZMod N)).symm
  have hsv : exp (-r) ≤ 𝔼 i, a i*(V.eval (fun _ : Unit => (i.val:ℤ))).re := by
    simpa only [heval] using (exp_le_exp.mpr (neg_le_neg hqr)).trans hscore
  obtain ⟨P,hcost,hscoreP⟩ := convert (D.raiseStep ht) V a (hq.trans hqr)
    (U.raiseStep_complexity ht hq hUc) (U.raiseStep_unit_interval ht hU) hsv
  have hb : (r+2)^A ≤ y := by
    have he : r+2=q+(q+2)^2+5 := by dsimp only [r,raisedNiltestBudget]; ring
    rw [he]
    simpa [y,Polynomial.eval₂_pow] using budget q hq
  let d := Module.finrank ℚ L
  have hd : (d:ℝ) + log (2+(P.kernel.lip:ℝ)) ≤ y := hcost.trans hb
  refine ⟨d,fun j => P.value (fun _ => (j:ℝ)),Nat.le_floor ?_,
    ⟨P.weight,P.form.center,P.kernel.value,P.kernel.lip,P.weight_mono,
     fun i => ⟨P.weight_pos i,P.weight_le i⟩,P.form.degree,fun z => ⟨P.kernel.nonneg z,P.kernel.le_one z⟩,
     P.kernel.support,P.kernel.lipschitz,?_,fun _ => rfl⟩,fun _ => P.value_mem_Icc _,
    (exp_le_exp.mpr (neg_le_neg hb)).trans hscoreP⟩
  · linarith [log_nonneg (by linarith [P.kernel.lip.coe_nonneg] : 1 ≤ 2+(P.kernel.lip:ℝ))]
  · have hl : log (2+(P.kernel.lip:ℝ)) ≤ y-d := by linarith
    have h := exp_le_exp.mpr hl
    rw [exp_log (by positivity)] at h
    simpa only [add_comm 2 (P.kernel.lip:ℝ)] using h
end Erdos142Direct
