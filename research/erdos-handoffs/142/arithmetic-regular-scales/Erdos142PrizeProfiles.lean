import Mathlib

/-! Two scalar density profiles compatible with cubic-root log budgets and faster-than-polynomial decay. -/
open Real Filter Finset
open scoped Topology BigOperators
namespace PrizeProfiles

noncomputable def root (j : ℕ) : ℝ := (j:ℝ)^(1/3:ℝ)
noncomputable def profile (a : ℝ) (j : ℕ) : ℝ := exp (-a*root j)

private theorem root_tends : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop

private theorem root_mono : Monotone root :=
  fun _ _ h => rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num)

theorem full_log_loss (a : ℝ) (j : ℕ) : -log (profile a j) = a*root j := by
  rw [profile,log_exp]; ring

theorem drop_budget {a : ℝ} (ha : 0 ≤ a) (J m : ℕ) (t : ℝ) :
    t*((((range J).filter (fun j => profile a (j+m) ≤ exp (-t)*profile a j)).card):ℝ)
      ≤ m*(a*root (J+m)) := by
  let D (j m : ℕ) := a*root (j+m)-a*root j
  let B := (range J).filter (fun j => profile a (j+m) ≤ exp (-t)*profile a j)
  have Dpos (j m : ℕ) : 0 ≤ D j m := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (root_mono (Nat.le_add_right ..)) ha)
  have ht (j : ℕ) (hj : j ∈ B) : t ≤ D j m := by
    have h := (mem_filter.mp hj).2
    simp only [profile,←exp_add,exp_le_exp] at h
    dsimp [D]; linarith
  have telescope (s : ℕ) :
      (∑ j ∈ range J,D j s) = ∑ i ∈ range s, (a*root (J+i)-a*root i) := by
    induction s with
    | zero => simp [D]
    | succ s ih =>
      have he := sum_range_sub (fun j => a*root (j+s)) J
      simp only [Nat.zero_add] at he
      rw [sum_range_succ,←ih,←he,←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      dsimp [D]
      rw [show j+1+s=j+(s+1) by omega]
      ring
  calc
    t*(B.card:ℝ) = ∑ _j ∈ B,t := by simp [mul_comm]
    _ ≤ ∑ j ∈ B,D j m := sum_le_sum ht
    _ ≤ ∑ j ∈ range J,D j m := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; apply Dpos)
    _ = _ := telescope m
    _ ≤ ∑ _i ∈ range m,a*root (J+m) := by
      apply sum_le_sum
      intro i hi
      have h := root_mono (Nat.add_le_add_left (mem_range.mp hi).le J)
      have hn : 0 ≤ root i := by unfold root; positivity
      nlinarith only [mul_le_mul_of_nonneg_left h ha,mul_nonneg ha hn]
    _ = _ := by simp

theorem faster_than_powers {a : ℝ} (ha : 0 < a) (p : ℕ) :
    Tendsto (fun j : ℕ => (j:ℝ)^p*profile a j) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3*p:ℕ):ℝ) a ha).comp root_tends
  apply h.congr
  intro j
  have he : (root j)^3 = (j:ℝ) := by
    simpa [root,one_div] using Real.rpow_inv_natCast_pow (x := (j:ℝ)) (by positivity) (by decide : (3:ℕ)≠0)
  change (root j)^((3*p:ℕ):ℝ)*exp (-a*root j) = _
  rw [Real.rpow_natCast,pow_mul,he]
  rfl

theorem incompatible_orders : Tendsto (fun j => profile 2 j/profile 1 j) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp root_tends
  apply h.congr
  intro j
  change exp (-root j) = exp (-(2:ℝ)*root j)/exp (-(1:ℝ)*root j)
  rw [←exp_sub]
  congr 1; ring

end PrizeProfiles
