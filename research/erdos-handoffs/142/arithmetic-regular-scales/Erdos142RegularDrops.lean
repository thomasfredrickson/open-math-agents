import Erdos142GoodScales

/-! Transfer arbitrarily large dyadic density losses to exact doublings with two regular endpoints. -/
open Real Finset Filter Erdos142 ScaleDrops GoodScales
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology
namespace RegularDrops

private theorem exception_power {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ u : ℝ, u < 1 ∧ ∃ C : ℝ, ∀ J : ℕ, 1 ≤ J →
      (((range J).filter (fun j => η ≤ |BlockProfile.weightedMax k (4^j)/density k j-log (5/4)|)).card:ℝ) ≤ C*(J:ℝ)^u := by
  by_cases hk5 : 5 ≤ k
  · obtain ⟨C,_,hb⟩ := FiveTerm.cube_weighted_exceptions hk5 hη
    exact ⟨1/3,by norm_num,C,hb⟩
  · have hbud (j : ℕ) (_ : 1 ≤ j) :
        -log (density k j) ≤ (4*√(log 4))*(j:ℝ)^(1/2:ℝ) := by
      have hh := log_le_log (exp_pos _) (behrend_density hk j)
      rw [log_exp,Real.sqrt_mul (Nat.cast_nonneg j),Real.sqrt_eq_rpow (j:ℝ)] at hh
      linarith
    obtain ⟨C,_,hb⟩ := LiteratureScales.weighted_exceptions_of_budget hk
      (by norm_num : (0:ℝ) ≤ 1/2) (by positivity) hbud hη
    exact ⟨1/2,by norm_num,C,hb⟩

theorem regular_chain {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ j ∈ Ico n (2*n),
      regular k η j ∧ regular k η (2*j) ∧ regular k η (4*j) := by
  classical
  obtain ⟨u,hu,C,hC⟩ := exception_power hk hη
  have lim := ((tendsto_rpow_neg_atTop (by linarith : (0:ℝ)<1-u)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (3*C*(8:ℝ)^u)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  change (3*C*8^u)*(n:ℝ)^(-(1-u)) < 1 at hn
  rw [show -(1-u)=u-1 by ring,Real.rpow_sub hn0,Real.rpow_one,←mul_div_assoc,
    div_lt_one hn0] at hn
  let bad := (range (8*n)).filter (fun j => ¬regular k η j)
  have hb : (bad.card:ℝ) ≤ C*((8:ℝ)*(n:ℝ))^u := by
    simpa only [bad,regular,not_lt,Nat.cast_mul,Nat.cast_ofNat] using hC (8*n) (by omega)
  rw [Real.mul_rpow (by norm_num) hn0.le] at hb
  have hcount : 3*bad.card < n := by exact_mod_cast (show (3:ℝ)*bad.card < n by nlinarith only [hb,hn])
  let fail (c : ℕ) := (Ico n (2*n)).filter (fun j => ¬regular k η (c*j))
  have hfail {c : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 4) : (fail c).card ≤ bad.card := by
    apply card_le_card_of_injOn (c*·)
    · intro j hj
      obtain ⟨hjI,hjbad⟩ := mem_filter.mp hj
      have hj2 := (mem_Ico.mp hjI).2
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by nlinarith only [Nat.mul_le_mul_right j hc',hj2]),hjbad⟩
    · intro x _ y _ he
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0<c) he
  by_contra! hno
  have sub : Ico n (2*n) ⊆ (fail 1 ∪ fail 2) ∪ fail 4 := by
    intro j hj
    by_cases h1 : regular k η j
    · by_cases h2 : regular k η (2*j)
      · exact mem_union_right _ (mem_filter.mpr ⟨hj,hno j hj h1 h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,h2⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,by simpa using h1⟩))
  have h := (card_le_card sub).trans (card_union_le ..)
  rw [Nat.card_Ico] at h
  have h12 := card_union_le (fail 1) (fail 2)
  have h1 := hfail (c:=1) (by decide) (by decide)
  have h2 := hfail (c:=2) (by decide) (by decide)
  have h4 := hfail (c:=4) (by decide) (by decide)
  omega

/-- A loss between 2n and 4n transfers, up to a square root in the ratio,
    to an exact doubling with regular endpoints. -/
theorem transfer {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
      T^2*density k (4*n) < density k (2*n) →
      ∃ j, n ≤ j ∧ j < 4*n ∧ regular k η j ∧ regular k η (2*j) ∧
        T*density k (2*j) < density k j := by
  filter_upwards [regular_chain hk hη] with n hn
  obtain ⟨j,hj,h1,h2,h4⟩ := hn
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hj
  intro T hT hdrop
  have hl : density k (2*n) ≤ density k j := blockDensity_antitone (by omega) hhi.le
  have hr : density k (4*j) ≤ density k (4*n) := blockDensity_antitone (by omega) (by omega)
  by_cases ha : T*density k (2*j)<density k j
  · exact ⟨j,hlo,by omega,h1,h2,ha⟩
  · refine ⟨2*j,by omega,by omega,h2,by simpa [← mul_assoc] using h4,?_⟩
    rw [show 2*(2*j)=4*j by omega]
    by_contra! hb
    have hx := mul_le_mul_of_nonneg_left hb hT
    nlinarith only [hl,not_lt.mp ha,hx,hdrop,mul_le_mul_of_nonneg_left hr (sq_nonneg T)]

theorem decay_of_log_bound {k p : ℕ} {C : ℝ} (hbnd : ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ C*N/(log N)^((p+1:ℕ):ℝ)) :
    Tendsto (fun j : ℕ => (j:ℝ)^p*density k j) atTop (𝓝 0) := by
  have hev := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4:ℕ))).eventually hbnd
  have hL : 0 < log 4 := log_pos (by norm_num)
  have hzero := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C/(log 4)^(p+1))
  rw [mul_zero] at hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall (fun j => by unfold density; positivity))
  filter_upwards [hev,eventually_gt_atTop 0] with j hj hj0
  have hjR : (0:ℝ)<j := by exact_mod_cast hj0
  push_cast at hj
  rw [log_pow] at hj
  change (r k (4^j):ℝ) ≤ C*(4:ℝ)^j / ((j:ℝ)*log 4)^((p:ℝ)+1) at hj
  rw [← Nat.cast_one (R:=ℝ),←Nat.cast_add,Real.rpow_natCast] at hj
  unfold density
  change (j:ℝ)^p*((r k (4^j):ℝ)/(4:ℝ)^j) ≤ (C/(log 4)^(p+1))*(1/(j:ℝ))
  have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hj
    (by positivity : 0 ≤ (4:ℝ)^j)) (pow_nonneg hjR.le p)
  refine hb.trans_eq ?_
  rw [mul_pow,pow_succ (j:ℝ)]
  field_simp

theorem power_decay {k : ℕ} (hk : 3 ≤ k) (h : OAI.Erdos3.QuantitativeDensityBound k) (p : ℕ) :
    Tendsto (fun j : ℕ => (j:ℝ)^p*density k j) atTop (𝓝 0) := by
  obtain ⟨C,_,hlog⟩ := WindowDensity.log_powers_of_density (by omega : 1<k) h
  exact decay_of_log_bound (hlog (p+1:ℕ))

/-- Superpolynomial decay on the j scale forces arbitrarily deep individual dyadic drops. -/
theorem dyadic_drop {k : ℕ} (hk : 3 ≤ k) (p M : ℕ)
    (h : Tendsto (fun j : ℕ => (j:ℝ)^p*density k j) atTop (𝓝 0)) : ∃ m ≥ M, (2:ℝ)^p * density k (2^(m+1)) < density k (2^m) := by
  by_contra! hn
  let f (m : ℕ) := (((2^m:ℕ):ℝ)^p)*density k (2^m)
  have hmon {m : ℕ} (hm : M ≤ m) : f m ≤ f (m+1) := by
    have hr := mul_le_mul_of_nonneg_left (hn m hm) (show 0 ≤ ((2^m:ℕ):ℝ)^p by positivity)
    dsimp [f]
    rw [pow_succ (2:ℕ),Nat.cast_mul,mul_pow]
    simpa only [pow_succ (2:ℕ) m,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using hr
  have hall (n : ℕ) : f M ≤ f (M+n) := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (hmon (by omega))
  have hlim : Tendsto f atTop (𝓝 0) := h.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  have hp : 0 < f M := mul_pos (by positivity) ((exp_pos _).trans_le (behrend_density hk _))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hp)
  exact (hN (M+N) (by omega)).not_ge (hall N)

theorem deep_doublings_of_powers {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η)
    (h : ∀ p : ℕ, Tendsto (fun j : ℕ => (j:ℝ)^p*density k j) atTop (𝓝 0)) (T : ℝ) (hT : 0 ≤ T) (M : ℕ) :
    ∃ j ≥ M, regular k η j ∧ regular k η (2*j) ∧ T*density k (2*j) < density k j := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (transfer hk hη)
  obtain ⟨p,hp⟩ := exists_nat_gt (T^2)
  have hp' : T^2 ≤ (2:ℝ)^p := hp.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=p)).le)
  obtain ⟨m,hm,hd⟩ := dyadic_drop hk p (max M N+1) (h p)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hl : max M N ≤ 2^l := (show max M N ≤ l by omega).trans Nat.lt_two_pow_self.le
  obtain ⟨j,hj,_,h1,h2,hd'⟩ := hN (2^l) ((le_max_right ..).trans hl) T hT (by
    have hh := (mul_le_mul_of_nonneg_right hp' (show 0 ≤ density k (2^(l+1+1)) by unfold density; positivity)).trans_lt hd
    have e1 : 2^(l+1) = 2*2^l := by rw [pow_succ, Nat.mul_comm]
    have e2 : 2^(l+1+1) = 4*2^l := by rw [pow_succ (2:ℕ) (l+1),e1]; ring
    change T^2*density k (2^(l+1+1)) < density k (2^(l+1)) at hh
    simpa only [e2,e1] using hh)
  exact ⟨j,((le_max_left ..).trans hl).trans hj,h1,h2,hd'⟩

theorem arbitrarily_deep_regular_doublings {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η)
    (h : OAI.Erdos3.QuantitativeDensityBound k) (T : ℝ) (hT : 0 ≤ T) (M : ℕ) :
    ∃ j ≥ M, regular k η j ∧ regular k η (2*j) ∧ T*density k (2*j) < density k j :=
  deep_doublings_of_powers hk hη (power_decay hk h) T hT M

/-- The upstream arithmetic estimate supplies an explicit superlinear excess
    over the m log 2 threshold of the scale-separation criterion. -/
theorem cumulative_lower {k : ℕ} (hk : 3 ≤ k) (h : OAI.Erdos3.QuantitativeDensityBound k) :
    ∃ c η B : ℝ, 0 < c ∧ 0 < η ∧ ∀ m : ℕ,
      c*((m:ℝ)*log 2)^(1+η) - (m:ℝ)*log 2 - B ≤ ScaleLoss.excess (density k) m := by
  obtain ⟨C,c,η,hC,hc,hη,hbd⟩ := h
  refine ⟨c,η,log C-log (density k 1),hc,hη,fun m => ?_⟩
  let j : ℕ := 2^m
  have hj : 1 ≤ j := Nat.one_le_pow m 2 (by decide)
  have hN : 3 ≤ (4:ℕ)^j := by
    exact (by decide : 3 ≤ (4:ℕ)^1).trans (Nat.pow_le_pow_right (by decide) hj)
  have hl4 : 1 ≤ log 4 := ((lt_log_iff_exp_lt (by norm_num)).mpr
    (exp_one_lt_three.trans (by norm_num)) : 1 < log 4).le
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have hl : (m:ℝ)*log 2 ≤ log ((j:ℝ)*log 4) := by
    have h1 := log_le_log hj0 (le_mul_of_one_le_right hj0.le hl4)
    simpa only [j,Nat.cast_pow,Nat.cast_ofNat,log_pow] using h1
  have hb := hbd (4^j) hN
  rw [WindowDensity.extremalNumber_eq (by omega)] at hb
  push_cast at hb
  rw [log_pow] at hb
  have hd : density k j ≤ C*exp (-c*(log ((j:ℝ)*log 4))^(1+η)) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<4^j)).mpr
    linarith only [hb]
  have hlog := log_le_log ((exp_pos _).trans_le (behrend_density hk j)) hd
  rw [log_mul hC.ne' (exp_pos _).ne',log_exp] at hlog
  have hpow := rpow_le_rpow (show 0 ≤ (m:ℝ)*log 2 by positivity) hl (show 0 ≤ 1+η by linarith)
  rw [ScaleLoss.telescope]
  change _ ≤ log (density k 1)-log (density k j)-(m:ℝ)*log 2
  linarith only [hlog,mul_le_mul_of_nonneg_left hpow hc.le]

end RegularDrops
