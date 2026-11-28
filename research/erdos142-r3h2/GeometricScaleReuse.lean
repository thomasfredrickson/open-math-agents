import CheckedPatchConsequences

/-! Transfer the pointwise quasipolynomial estimate to summability on powers
of four, using a direct comparison with the convergent square-reciprocal series. -/

namespace Erdos142PatchInterface
open Real Filter

theorem loglog_saving_summable :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H2 := by
  intro c η hc hη
  have hlarge : Tendsto (fun n : ℕ => (log n)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
  filter_upwards [hlarge.eventually_ge_atTop (2/c), eventually_ge_atTop (2:ℕ)] with n hb hn
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hln : 0 < log n := log_pos hn1
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hl4 : 1 ≤ log 4 := by
    have he := exp_one_lt_d9
    exact (le_log_iff_exp_le (by norm_num : (0:ℝ)<4)).mpr (by linarith)
  have hlog4 : 0 ≤ log (log 4) := log_nonneg hl4
  have hlower : log n ≤ log (log ((4:ℝ)^n)) := by
    rw [log_pow,log_mul hn0 (by linarith : log 4 ≠ 0)]
    linarith
  have hmul : 2 ≤ c*(log n)^η := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hb
  have hpow : 2*log n ≤ c*(log (log ((4:ℝ)^n)))^(1+η) := by
    calc
      2*log n ≤ (c*(log n)^η) * log n := mul_le_mul_of_nonneg_right hmul hln.le
      _ = c*(log n)^(1+η) := by rw [rpow_add hln,rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow hln.le hlower (by positivity)) hc.le
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _), rpow_def_of_pos (by positivity : (0:ℝ)<n)]
  exact exp_le_exp.mpr (by linarith)

theorem geometric_density_of_two_remaining_inputs
    (inputs : ∀ s : ℕ, 2 ≤ s →
      OAI.Erdos3.PrimeBoxPatch (Fin 1) (s+2) ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
        ∃ E : ℕ, 2 ≤ E ∧ Erdos142Lifting.OneCoordinatePositiveLifting s τ E) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.H2 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.main
    (density_bounds_from_two_remaining_inputs inputs).2 loglog_saving_summable

/-- The three-term summability statement is already settled in the registry.
Combining it with the higher-length branch gives the infinite reciprocal-set theorem. -/
theorem reciprocal_set_of_two_inputs_and_three_term
    (inputs : ∀ s : ℕ, 2 ≤ s →
      OAI.Erdos3.PrimeBoxPatch (Fin 1) (s+2) ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
        ∃ E : ℕ, 2 ≤ E ∧ Erdos142Lifting.OneCoordinatePositiveLifting s τ E)
    (three : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.main three
    (geometric_density_of_two_remaining_inputs inputs)

end Erdos142PatchInterface
