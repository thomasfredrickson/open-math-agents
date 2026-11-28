import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1
import Erdos142SparseDescent

/-! The patch-source hypothesis from OpenAI Progressions implies the registry formulation on one-based intervals. -/

namespace Erdos142PatchInterface
open OAI.Erdos3 Real MvPolynomial
open scoped BigOperators NNReal

def unshift (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun x => x+1 ∈ S)

lemma unshift_mem {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.Icc 1 N) (x : ℕ) :
    x ∈ unshift N S ↔ x+1 ∈ S := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
  have hu := (Finset.mem_Icc.mp (hs h)).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩

lemma unshift_card {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.Icc 1 N) :
    (unshift N S).card = S.card := by
  have h : (unshift N S).map (addLeftEmbedding 1) = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      change 1+x ∈ S
      simpa only [Nat.add_comm 1 x] using (unshift_mem hs x).mp hx
    · intro hy
      have hl := (Finset.mem_Icc.mp (hs hy)).1
      exact Finset.mem_map.mpr ⟨y-1,(unshift_mem hs _).mpr (by simpa [Nat.sub_add_cancel hl] using hy),
        by change 1+(y-1)=y; omega⟩
  exact (Finset.card_map _).symm.trans (congrArg Finset.card h)

def asInterval {k N : ℕ} {S : Finset ℕ} (hN : 1 < N) (hne : S.Nonempty)
    (hs : S ⊆ Finset.Icc 1 N) (hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) :
    APFreeInterval k :=
  ⟨N,hN,unshift N S,Finset.filter_subset _ _,Finset.card_pos.mp ((unshift_card hs) ▸ hne.card_pos),by
    rintro ⟨a,d,hd,ha⟩
    exact hf ⟨a+1,d,hd,fun i hi => by
      simpa only [Nat.add_right_comm] using (unshift_mem hs _).mp (ha i hi)⟩⟩

lemma interval_parameter {k : ℕ} (X : APFreeInterval k) :
    X.parameter = max 2 (log (2*X.length/(X.points.card : ℝ))) := by
  unfold APFreeInterval.parameter APFreeInterval.density densityParameter intervalDensity
  rw [div_div_eq_mul_div]

end Erdos142PatchInterface

namespace Erdos142PatchInterface
open OAI.Erdos3 Real
open scoped BigOperators NNReal

theorem source_of_correlated_patches
    (source : ∀ k : ℕ, 4 ≤ k → ∃ κ H K B D T : ℝ,
      0 < κ ∧ 1 < κ*H ∧ 2 ≤ K ∧ 0 < B ∧ 0 < D ∧
        SubquadraticPatchSource k (k-2) κ H K 1 1 B D T (log 2)) :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.H1 := by
  intro k hk patch
  obtain ⟨κ,H,K,B,D,T,hκ,hA,hK,hB,hD,src⟩ := source k hk
  refine ⟨κ*H,K,B,D,T,hA,hK,hB,hD,?_⟩
  intro N S α p t β hN hne hs hf hp hinv
  let X := asInterval hN hne hs hf
  have hpar : X.parameter = p := by
    rw [interval_parameter]
    change max 2 (log (2 * N / ((unshift N S).card:ℝ))) = _
    rw [unshift_card hs]
  have hx : X.density = α := by change (unshift N S).card / (N : ℝ) = _; rw [unshift_card hs]
  have indicator (i : ℕ) : intervalIndicator X.points i = (if i+1 ∈ S then 1 else 0) := by
    simp only [intervalIndicator, X, asInterval, unshift_mem hs]
  obtain ⟨d,M,a,q,U,Q,hq,hinside,hU,hlen,hcost,hrank,hlog,hscore⟩ :=
    src X (hpar ▸ hp.le) (by
      change 1 * X.parameter ^ (1 - (gainExponent K - levelCoefficient K * log 1) / 2) + log 2 ≤ log (log N)
      simpa [hpar,β,t,gainExponent,levelCoefficient] using hinv)
  refine ⟨d,M,a,q,U,(fun i => Q.value (fun _ => (i:ℝ))),?_,hq,hinside,hU,hlen,?_,?_,?_⟩
  · exact ⟨Q.weight,Q.form.center,Q.kernel.value,Q.kernel.lip,Q.weight_mono,
      fun i => ⟨Q.weight_pos i,Q.weight_le i⟩,Q.form.degree,
      fun x => ⟨Q.kernel.nonneg x,Q.kernel.le_one x⟩,Q.kernel.support,
      Q.kernel.lipschitz,hcost,fun _ => rfl⟩
  · simpa [hpar] using hrank
  · simpa only [hpar] using hlog
  · have hcancel (v : ℝ) : κ * (κ⁻¹ * v) = v := by field_simp
    simpa only [hpar,hx,indicator,amplificationGain_closed hκ.ne',hcancel,levelCoefficient,t] using hscore

/-- The concrete remaining prime seed and positive-rank lifting inputs imply the
first child of the patch reduction. Rank-zero lifting is proved in the imported file. -/
theorem source_of_prime_seed_and_positive_rank
    (inputs : ∀ s : ℕ, 2 ≤ s →
      PrimeBoxPatch (Fin 1) (s+2) ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
        ∃ E : ℕ, 2 ≤ E ∧ Erdos142Lifting.OneCoordinatePositiveLifting s τ E) :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.H1 := by
  apply source_of_correlated_patches
  intro k hk
  obtain ⟨seed,lift⟩ := inputs (k-2) (by omega)
  simpa only [Nat.sub_add_cancel (show 2 ≤ k by omega)] using
    Erdos142Lifting.patch_source_of_positive_rank_lifting (k-2) (by omega) seed lift

end Erdos142PatchInterface
