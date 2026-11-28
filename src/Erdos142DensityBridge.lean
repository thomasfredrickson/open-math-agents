import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import OAI.Combinatorics.Progressions.Model

/-!
# The OpenAI density estimate implies the exact separated-window step R3.H2

Thomas Fredrickson (@thomasfredrickson), with Codex, 27 November 2026.
Checked with Lean 4.33.1, Formal Conjectures 9097e2f90e66, @mucoucah's
reduction R3, and Progressions/Model.lean from openai/math 3344da59991e.

`WindowEstimate.reciprocal_window_le` is the finite lemma from PR 12335.
`WindowDensity.h2_of_quantitativeDensityTheorem` takes the exact external
proposition as a hypothesis. The external declaration supplying it is
`OAI.Erdos3.manuscriptQuantitativeDensityTheorem` in Progressions/Results/Conclusions.lean.
The independent compilation here covers the model definitions and the bridge.
-/

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R3

namespace WindowEstimate

lemma reciprocal_window_le {k n : ℕ} (hk : 1 < k) (S : Finset ℕ)
    (hw : ∀ x ∈ S, ∃ j ∈ Finset.Ico n (2*n), 4*4^j < x ∧ x ≤ 5*4^j)
    (hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ S) :
    ∑ x ∈ S, (x : ℝ)⁻¹ ≤ n * ((r k (4^n) : ℝ) / (4:ℝ)^n) / 4 := by
  let B (j : ℕ) := (Finset.Icc 1 (4^j)).filter (fun b => 4*4^j+b ∈ S)
  have sub j : B j ⊆ Finset.Icc 1 (4^j) := Finset.filter_subset _ _
  let block j := (B j).map (addLeftEmbedding (4*4^j))
  have cover : S ⊆ (Finset.Ico n (2*n)).biUnion block := by
    intro x hx
    obtain ⟨j, hj, hl, hu⟩ := hw x hx
    refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_map.mpr ⟨x-4*4^j, ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa [Nat.add_sub_of_le hl.le] using hx⟩
    · change 4*4^j+(x-4*4^j) = x
      omega
  have size j : (B j).card ≤ r k (4^j) := by
    apply card_le_r (sub j) ((apFree_iff hk).mpr ?_)
    rintro ⟨a, d, hd, h⟩
    exact hf ⟨4*4^j+a, d, hd, fun i hi => by simpa [Nat.add_assoc] using (Finset.mem_filter.mp (h i hi)).2⟩
  calc
    _ ≤ ∑ x ∈ (Finset.Ico n (2*n)).biUnion block, (x : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg cover (by intros; positivity)
    _ = _ := Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint _ B sub)
    _ ≤ ∑ _j ∈ Finset.Ico n (2*n), ((r k (4^n) : ℝ) / (4:ℝ)^n) / 4 := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ _x ∈ block j, (4 * (4:ℝ)^j)⁻¹ := by
          apply Finset.sum_le_sum
          intro x hx
          apply inv_anti₀ (by positivity)
          exact_mod_cast (mem_shiftBlock_bounds (sub j) hx).1.le
        _ = (B j).card / (4:ℝ)^j / 4 := by simp [block, div_eq_mul_inv]; ring
        _ ≤ (r k (4^j) : ℝ) / (4:ℝ)^j / 4 := by gcongr; exact_mod_cast size j
        _ ≤ _ := div_le_div_of_nonneg_right (blockDensity_antitone hk (Finset.mem_Ico.mp hj).1) (by norm_num)
    _ = _ := by simp [show 2 * n - n = n by omega, mul_div_assoc]

end WindowEstimate

open Erdos142 Filter Real WindowEstimate
open OMA.R_Erdos142_erdos_142_variants_lower_R3

namespace WindowDensity

lemma extremalNumber_eq {k : ℕ} (hk : 1 < k) (N : ℕ) :
    OAI.Erdos3.extremalNumber k N = r k N := by
  classical
  unfold OAI.Erdos3.extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    obtain ⟨hsub, hfree⟩ := Finset.mem_filter.mp hS
    exact card_le_r (Finset.mem_powerset.mp hsub) ((apFree_iff hk).mpr hfree)
  · obtain ⟨S, hsub, hfree, hcard⟩ := exists_maximizer hk N
    rw [hcard]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hsub, (apFree_iff hk).mp hfree⟩)

/-- The internal log-log estimate eventually dominates every fixed logarithmic power. -/
lemma log_powers_of_density {k : ℕ} (hk : 1 < k)
    (h : OAI.Erdos3.QuantitativeDensityBound k) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ C * N / (log N)^p := by
  obtain ⟨C, c, η, hC, hc, hη, hbound⟩ := h
  refine ⟨C, hC, fun p => ?_⟩
  have logs : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have logs₂ := tendsto_log_atTop.comp logs
  have powers := (tendsto_rpow_atTop hη).comp logs₂
  filter_upwards [powers.eventually (eventually_ge_atTop (p/c)),
    logs.eventually (eventually_gt_atTop (1:ℝ)), eventually_ge_atTop 3] with N hpow hlog hN
  have hx : 0 < log (log N) := log_pos hlog
  have hxη : p ≤ c * (log (log N))^η := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp hpow
  have hexp : exp (-c * (log (log N))^(1+η)) ≤ ((log N)^p)⁻¹ := by
    rw [rpow_add hx, rpow_one, rpow_def_of_pos (zero_lt_one.trans hlog), ← exp_neg]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hxη hx.le]
  rw [← extremalNumber_eq hk]
  apply (hbound N hN).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- A log-square estimate yields a uniform reciprocal-window bound with explicit constant. -/
lemma window_rate {k : ℕ} (hk : 1 < k) {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C * N / (log N)^2) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ x ∈ S, ∃ j ∈ Finset.Ico n (2*n), 4*4^j < x ∧ x ≤ 5*4^j) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) →
      (∑ x ∈ S, (x : ℝ)⁻¹) ≤ C/(4*n*(log 4)^2) := by
  have L : 0 < log 4 := log_pos (by norm_num)
  have tend : Tendsto (fun n : ℕ => (4:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [tend.eventually h, eventually_gt_atTop (0:ℕ)] with n hN hn S hw hf
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (reciprocal_window_le hk S hw hf).trans
  push_cast at hN
  rw [log_pow] at hN
  calc
    _ ≤ n * ((C * (4:ℝ)^n / ((n:ℝ)*log 4)^2) / (4:ℝ)^n) / 4 := by gcongr
    _ = _ := by field_simp

theorem h2_of_quantitativeDensityTheorem (h : OAI.Erdos3.QuantitativeDensityTheorem) :
    OMA.R_Erdos142_erdos_142_variants_lower_R3.H2 := by
  intro k hk ε hε
  obtain ⟨C, hC, hb⟩ := log_powers_of_density (k := k) (by omega) (h k (by omega))
  have hs : ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ C * N / (log N)^2 := by
    simpa using hb 2
  have L : 0 < log 4 := log_pos (by norm_num)
  filter_upwards [window_rate (by omega : 1 < k) hC hs,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (C/(4*ε*(log 4)^2))),
    eventually_gt_atTop (0:ℕ)] with n hwin hn hn0 S hw hf
  apply (hwin S hw hf).trans
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := (div_le_iff₀ (by positivity : 0 < 4*ε*(log 4)^2)).mp hn
  linarith only [show (n:ℝ)*(4*ε*(log 4)^2) = ε*(4*n*(log 4)^2) by ring, hh]

end WindowDensity
