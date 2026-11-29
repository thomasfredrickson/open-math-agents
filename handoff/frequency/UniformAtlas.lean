import OAI.Combinatorics.Progressions.Sampling.IntegralScoredKernel
import OAI.Combinatorics.Progressions.Polynomial.RealCoordinatePolynomialSymbol
import OAI.Combinatorics.Progressions.Nilpotent.NiltestComplement

/-! Pointwise finite atlas of a positive cyclic niltest. Thomas Fredrickson with
Codex combines OpenAI's integral-central lift, finite chart partition and
ordered polynomial-coordinate value formula before a signed weight is chosen. -/
open Real Set OAI.Erdos3 MvPolynomial Module
open scoped BigOperators NNReal TensorProduct Classical
namespace Erdos142Uniform

def IntegralModel (s : ℕ) : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w) {p : ℝ},
      0 ≤ p → T.ComplexityLE p → T.UnitIntervalValued →
      ∃ (E : RationalFilteredNilmanifold L s (finrank ℚ L)) (omega : Fin (finrank ℚ L) → ℕ),
        E.filtration = D.filtration ∧ Monotone omega ∧ IsCentralLieBasis E.basis ∧
        (∀ i, 1 ≤ omega i ∧ omega i ≤ s) ∧
        (∀ k, E.filtration.layer k = Submodule.span ℚ (E.basis '' {i | k ≤ omega i})) ∧
        4 ≤ E.grid ∧ E.lattice ≤ D.lattice ∧ (E.lattice.subgroupOf D.lattice).FiniteIndex ∧
        bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
        (∀ g ∈ E.lattice, ∃! z : Fin (finrank ℚ L) → ℤ,
          integralOrderedBasisProduct E.basis E.filtration.lowerCentralSeries_eq_bot E.grid z = g) ∧
        ∃ U : E.Niltest w, U.UnitIntervalValued ∧ U.ComplexityLE ((p + 2) ^ C) ∧
          ∀ x : σ → ℤ, U.eval x = T.eval x

def ChartPartition (s : ℕ) : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      letI := D.metricSpace
      ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ 1 / (r : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        ∃ centers : Fin n → D.RealGroup,
        ∃ phi : Fin n → OpenPartialHomeomorph (Fin d → ℝ) D.Space,
          (∀ j i, |(D.basis.baseChange ℝ).repr (centers j).coord i| ≤ Real.exp ((p + 2) ^ C)) ∧
          (∀ j v, phi j v = QuotientGroup.mk
            (centers j * (NilpotentLieBCHGroup.basisHomeomorph (D.basis.baseChange ℝ)).symm v)) ∧
          (∀ j, (phi j).source = {v | ∀ i, |v i| < (r : ℝ)}) ∧
          ∃ P : ℝ≥0, (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
          ∃ f : Fin n → D.Space → ℝ,
            (∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) ∧ (∀ x, ∑ j, f j x = 1) ∧
            (∀ j, HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (phi j).target) ∧
            (∀ j, LipschitzWith P (f j)) ∧
            (∀ j, tsupport (f j) ⊆ phi j '' Metric.closedBall 0 (3 * (r : ℝ) / 4)) ∧
            ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
              ∀ j, LipschitzOnWith K (phi j) (phi j).source

theorem atlasOfGeometry (s : ℕ) (model : IntegralModel s) (charts : ChartPartition s) : ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {p : ℝ}, 0 ≤ p →
    ∀ v, PositiveCyclicNiltest.{0} s N p v →
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ exp ((p+2)^C) ∧
    ∃ d : ℕ, ∃ Q : Fin n → PolynomialPatch Unit s d,
    (∀ j, (d:ℝ)+log (2+((Q j).kernel.lip:ℝ)) ≤ (p+2)^C) ∧
    (∀ j z, (Q j).kernel.value z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧
    ∀ u, ∑ j, (Q j).value (fun _ => ((u : ZMod N).val:ℝ)) = v u := by
  obtain ⟨A,hA,lift⟩ := model
  obtain ⟨B,hB,part⟩ := charts
  let R : Polynomial ℕ := Polynomial.X + (Polynomial.X+2)^2+3
  let U : Polynomial ℕ := (R+2)^A
  let V : Polynomial ℕ := (U+2)^B
  obtain ⟨C,hC,bd⟩ := exists_natPolynomial_fixed_power_budget (4*V+24)
  refine ⟨C,hC,?_⟩
  intro N _ p hp v hv
  rcases hv with @⟨L,lie,alg,s₀,dim,top,add,smul,t2,D,ht,T,hpos,hcost,heval⟩
  let T' := T.raiseStep ht
  let r₀ := raisedNiltestBudget p
  have hr₀ : 0 ≤ r₀ := hp.trans (le_raisedNiltestBudget p)
  obtain ⟨E,w,_,hw,hcentral,hws,hlayer,hgrid,_,_,hcoords,_,W,hWpos,hWcost,hWeq⟩ :=
    lift (D.raiseStep ht) T' hr₀ (T.raiseStep_complexity ht hp hcost) (T.raiseStep_unit_interval ht hpos)
  let a := (r₀+2)^A
  let b := (a+2)^B
  have ha : 0 ≤ a := pow_nonneg (by linarith) _
  have hb : 0 ≤ b := pow_nonneg (by linarith) _
  have hab : a ≤ b := le_power_budget ha (by omega)
  have hbig : 4*b+24 ≤ (p+2)^C := by
    simpa [R,U,V,Polynomial.eval₂_pow,b,a,r₀,raisedNiltestBudget] using bd p hp
  let := E.metricSpace
  obtain ⟨r,hr,hr1,hri,n,hn,hnb,cent,φ,_,hφ,hsource,P,hP,f,hfr,hfs,hft,hfLip,hinner,K,hK,hforward⟩ :=
    part E ha hWcost.1
  let Wj := fun j => W.positiveLocalization hWpos (f j) (hfr j) P (hfLip j)
  have pos (j : Fin n) := W.positiveLocalization_unit_interval hWpos (f j) (hfr j) P (hfLip j)
  have cost (j : Fin n) := W.positiveLocalization_complexity hWpos (f j) (hfr j) P (hfLip j) hb (hWcost.mono hab) hP
  have inner (j : Fin n) : tsupport (Wj j).observable ⊆ φ j '' Metric.closedBall 0 (3*(r:ℝ)/4) :=
    (W.positiveLocalization_support hWpos (f j) (hfr j) P (hfLip j)).trans (hinner j)
  let kernel := fun j => (Wj j).chartKernel (pos j) (φ j) K r hr hr1 (hsource j) (inner j) (hforward j) hgrid
  let Q := fun j => E.filtration.orderedPolynomialPatch E.basis w hlayer
    (fun i => (hws i).1) (fun i => (hws i).2) hw (E.grid:ℝ) (cent j)⁻¹ (Wj j).orbit (kernel j)
  have value (j : Fin n) (u : Unit → ℤ) : (Q j).value (fun i => (u i:ℝ)) = ((Wj j).eval u).re := by
    have hsup : Function.support (fun x => ((Wj j).observable x).re) ⊆ (φ j).target := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := inner j ((Wj j).realObservable_tsupport (subset_closure hx))
      exact (φ j).map_source (closedBox_subset_chart_source (φ j) hr (hsource j) hz)
    let : MetricSpace (E.filtration.realification.Group ⧸ E.lattice.map NilpotentLieBCHGroup.realificationHom) := E.metricSpace
    have eq := E.filtration.orderedPolynomialPatch_chart_value E.basis w hlayer E.lattice hcentral
      (fun i => (hws i).1) (fun i => (hws i).2) hw E.grid (by omega) hcoords (cent j) (Wj j).orbit (φ j)
      (hφ j) (fun x => ((Wj j).observable x).re) hsup (kernel j)
      ((Wj j).chartKernel_value (pos j) (φ j) K r hr hr1 (hsource j) (inner j) (hforward j) hgrid)
      (fun i => (u i:ℝ))
    exact eq.trans (congrArg Complex.re ((Wj j).evalReal_integer u))
  refine ⟨n,hn,hnb.trans (exp_le_exp.mpr (by linarith)),_,Q,?_,?_,?_⟩
  · intro j
    have dim := (cost j).1.1
    change (finrank ℚ L:ℝ) ≤ b+4 at dim
    have kl := (Wj j).chartKernel_log_bound (pos j) (φ j) K r hr hr1 (hsource j) (inner j)
      (hforward j) hgrid (by linarith : 0 ≤ b+4) (cost j)
      (hK.trans (exp_le_exp.mpr (by linarith))) (hri.trans (exp_le_exp.mpr (by linarith)))
    change (finrank ℚ L:ℝ)+log (2+((kernel j).lip:ℝ)) ≤ _
    change log (2+((kernel j).lip:ℝ)) ≤ _ at kl
    linarith only [dim,kl,hbig]
  · intro j z hnz i
    have hsupp := (Wj j).realObservable_tsupport.trans (inner j)
    have hsv := chartCoordinateKernel_support (φ j) (fun x => ((Wj j).observable x).re) hr (hsource j) hsupp
      (show chartCoordinateKernel (φ j) (fun x => ((Wj j).observable x).re) ((E.grid:ℝ) • z) ≠ 0 from hnz)
    rw [Metric.mem_closedBall,dist_zero_right] at hsv
    have hi := (norm_le_pi_norm ((E.grid:ℝ) • z) i).trans hsv
    simp only [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hi
    have hg : (4:ℝ) ≤ E.grid := by exact_mod_cast hgrid
    have hr' : (r:ℝ) ≤ 1 := hr1
    have hsmall : (4:ℝ)*|z i| ≤ (E.grid:ℝ)*|z i| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
    have hfour : 4 * |z i| ≤ 3 * (r:ℝ) / 4 := hsmall.trans hi
    have hfour' : 4 * |z i| ≤ 3 / 4 := hfour.trans (by linarith only [hr'])
    linarith only [hfour']
  · intro u
    let x : Unit → ℤ := fun _ => (u.val:ℤ)
    have eq (j : Fin n) : (Q j).value (fun _ => (u.val:ℝ)) =
        (W.eval x).re * f j (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval _ x W.orbit)) := by
      simpa only [x,Int.cast_natCast] using (value j x).trans
        (W.positiveLocalization_eval_re hWpos (f j) (hfr j) P (hfLip j) x)
    simp_rw [eq]
    rw [← Finset.mul_sum,hfs,mul_one,hWeq]
    change (T'.eval x).re = v u
    rw [show T'.eval x = T.eval x from T.raiseStep_eval ht x]
    exact (heval u).symm

theorem atlas (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {p : ℝ}, 0 ≤ p →
    ∀ v, PositiveCyclicNiltest.{0} s N p v →
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ exp ((p+2)^C) ∧
    ∃ d : ℕ, ∃ Q : Fin n → PolynomialPatch Unit s d,
    (∀ j, (d:ℝ)+log (2+((Q j).kernel.lip:ℝ)) ≤ (p+2)^C) ∧
    (∀ j z, (Q j).kernel.value z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧
    ∀ u, ∑ j, (Q j).value (fun _ => ((u : ZMod N).val:ℝ)) = v u :=
  atlasOfGeometry s (RationalFilteredNilmanifold.exists_integral_central_niltest_lift s)
    (RationalFilteredNilmanifold.exists_native_chart_partition s)
end Erdos142Uniform
#print axioms Erdos142Uniform.atlasOfGeometry
#print axioms Erdos142Uniform.atlas
