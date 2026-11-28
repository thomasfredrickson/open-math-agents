import Erdos142RegularDrops
import Erdos142ShortTriples
import Erdos142ScaleModels

/-! An unconditional Kelley–Meka control and a doubling-ratio test for the critical density model. -/
open Real Finset Filter Erdos142 ScaleDrops GoodScales
open scoped Topology
namespace ArithmeticTest

theorem three_power_decay (p : ℕ) :
    Tendsto (fun j : ℕ => (j:ℝ)^p*density 3 j) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (ay.FI ((p+1:ℕ):ℝ) (by positivity)).bound
  apply RegularDrops.decay_of_log_bound (C:=C)
  filter_upwards [hC,eventually_ge_atTop 2] with n hn hn2
  have hlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have hpos : 0 ≤ (n:ℝ)/(log n)^((p+1:ℕ):ℝ) := by positivity
  rw [Erdos142KM.z0]
  change ‖(ay.r3 n : ℝ)‖ ≤ C*‖(n:ℝ)/(log n)^((p+1:ℕ):ℝ)‖ at hn
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hpos,mul_div_assoc] using hn

theorem three_regular_doublings {η : ℝ} (hη : 0 < η) (T : ℝ) (hT : 0 ≤ T) (M : ℕ) :
    ∃ j ≥ M, regular 3 η j ∧ regular 3 η (2*j) ∧ T*density 3 (2*j) < density 3 j :=
  RegularDrops.deep_doublings_of_powers (by decide) hη three_power_decay T hT M

theorem critical_ratio {d : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun j : ℕ => (j:ℝ)*d j) atTop (𝓝 c)) :
    Tendsto (fun j : ℕ => d j/d (2*j)) atTop (𝓝 2) := by
  have hmul : Tendsto (fun j : ℕ => 2*j) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj using (by omega)
  have hratio := ((h.div (h.comp hmul) hc.ne').const_mul 2)
  rw [div_self hc.ne',mul_one] at hratio
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  change 2*((j:ℝ)*d j/(((2*j:ℕ):ℝ)*d (2*j))) = _
  push_cast
  by_cases hd : d (2*j)=0
  · simp [hd]
  · field_simp

theorem first_model_ratio :
    Tendsto (fun j : ℕ => ScaleModels.density 1 j / ScaleModels.density 1 (2*j)) atTop (𝓝 2) :=
  critical_ratio (c:=4) (by norm_num) (by simpa only [pow_one] using ScaleModels.grid_limit 1)

end ArithmeticTest
