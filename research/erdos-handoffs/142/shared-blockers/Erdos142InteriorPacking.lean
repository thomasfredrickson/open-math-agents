import Erdos142ForcedBlocker

/-! Removing the two boundary strips costs o(4^j/j) at the short-step cutoff. -/
open Finset Real Filter Erdos142 ShortTriples ScaleDrops GoodScales
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology
namespace InteriorPacking

theorem trim {N : ℕ} (w : ℕ) {S : Finset ℕ} (hS : S ⊆ Icc 1 N) :
    ∃ V ⊆ S, V ⊆ Icc (w+1) (N-w) ∧ S.card ≤ V.card+2*w := by
  let V := S.filter (fun x => x∈Icc (w+1) (N-w))
  have hv : V ⊆ S := filter_subset ..
  refine ⟨V,hv,fun x hx => (mem_filter.mp hx).2,?_⟩
  have hs : S \ V ⊆ Icc 1 w ∪ Ico (N-w+1) (N+1) := by
    intro x hx
    obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hx
    have H := mem_Icc.mp (hS h)
    by_cases hl : x≤w
    · exact mem_union_left _ (mem_Icc.mpr ⟨H.1,hl⟩)
    · apply mem_union_right
      apply mem_Ico.mpr
      have hc : ¬ (w+1≤x ∧ x≤N-w) := fun hh => hn (mem_filter.mpr ⟨h,mem_Icc.mpr hh⟩)
      omega
  have H := (card_le_card hs).trans (card_union_le ..)
  rw [Nat.card_Icc,Nat.card_Ico] at H
  have := card_sdiff_add_card_eq_card hv
  omega

private theorem eventually_half : ∀ᶠ j : ℕ in atTop, 2*shortIndex j≤j := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlim.eventually (eventually_ge_atTop 4),eventually_ge_atTop 4] with j hj hj4
  change 4≤(j:ℝ)^(1/3:ℝ) at hj
  have hx : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have he : (j:ℝ)^(2/3:ℝ)*(j:ℝ)^(1/3:ℝ)=(j:ℝ) := by
    rw [←Real.rpow_add hx,show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_left hj (by positivity : 0≤(j:ℝ)^(2/3:ℝ))
  have hs : (shortIndex j:ℝ) < (j:ℝ)^(2/3:ℝ)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hj4' : (4:ℝ)≤j := by exact_mod_cast hj4
  exact_mod_cast (show 2*(shortIndex j:ℝ)≤j by linarith)

theorem boundary_decay (k : ℕ) :
    Tendsto (fun j : ℕ => (j:ℝ)*((2*k*(4^(shortIndex j)):ℕ):ℝ)/(4:ℝ)^j) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)).const_mul (2*(k:ℝ))
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun j => by positivity)
  filter_upwards [eventually_half] with j hj
  have hpow : (4:ℝ)^(shortIndex j) ≤ 2^j := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hj
  change (j:ℝ)*((2*k*(4^(shortIndex j)):ℕ):ℝ)/(4:ℝ)^j ≤ (2*(k:ℝ))*((j:ℝ)^1/2^j)
  push_cast
  rw [show (4:ℝ)=2*2 by norm_num,mul_pow (2:ℝ) 2 j,pow_one]
  apply (div_le_iff₀ (by positivity)).mpr
  have hr : (2*(k:ℝ))*((j:ℝ)/2^j)*(2^j*2^j) = (j:ℝ)*(2*k)*2^j := by field_simp
  rw [hr]
  have hh := mul_le_mul_of_nonneg_left hpow (show 0≤(j:ℝ)*(2*k) by positivity)
  simpa only [mul_assoc,show (2:ℝ)*2=4 by norm_num] using hh

def CoreThreshold (k : ℕ) (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, regular k η j → ∀ U : Finset ℕ,
    U ⊆ Icc (k*4^(shortIndex j)+1) (4^j-k*4^(shortIndex j)) →
    (U:Set ℕ).IsAPOfLengthFree k → Packed (4^(shortIndex j)) U →
    (j:ℝ)*((U.card:ℝ)/(4:ℝ)^j) ≤ ε

theorem h2_iff_interior {η : ℝ} (hη : 0<η) :
    H2 ↔ ∀ k : ℕ, 5≤k → CoreThreshold k η := by
  constructor
  · intro h k hk ε hε
    filter_upwards [(h2_iff_short_packed hη).mp h k hk ε hε] with j hj
    intro hreg U hU hf hp
    apply hj hreg U (hU.trans (Icc_subset_Icc (by omega) (Nat.sub_le _ _))) hf hp
  · intro h
    apply (GoodScales.registry_h2_iff_regular hη).mpr
    intro k hk ε hε
    filter_upwards [h k hk (ε/3) (by positivity),
      (boundary_decay k).eventually_lt_const (by positivity : (0:ℝ)<ε/3),
      scaled_remainder.eventually_lt_const (by positivity : (0:ℝ)<ε/3),eventually_half] with j hj he hr hhalf
    intro reg
    obtain ⟨S,hS,hf,hcard⟩ := exists_maximizer (by omega : 1<k) (4^j)
    obtain ⟨V,hVS,hV,hc⟩ := trim (k*4^(shortIndex j)) hS
    obtain ⟨U,hUV,hp,hden⟩ := normalized_packing (by omega : shortIndex j≤j) (hVS.trans hS)
    have hfree : (U:Set ℕ).IsAPOfLengthFree k := fun T ht ha => hf T (ht.trans (hUV.trans hVS)) ha
    have hu := hj reg U (hUV.trans hV) hfree hp
    have rc : (S.card:ℝ) ≤ V.card+((2*k*(4^(shortIndex j)):ℕ):ℝ) := by
      exact_mod_cast (by simpa only [Nat.mul_assoc] using hc : S.card ≤ V.card+2*k*4^(shortIndex j))
    have hp4 : (0:ℝ)≤4^j := by positivity
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right rc hp4) (Nat.cast_nonneg j)
    have h2 := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg j)
    rw [add_div,mul_add] at h1
    rw [mul_add] at h2
    change (j:ℝ)*((2*k*(4^(shortIndex j)):ℕ):ℝ)/(4:ℝ)^j < ε/3 at he
    change (j:ℝ)*density 3 (shortIndex j) < ε/3 at hr
    rw [mul_div_assoc] at he
    unfold density; rw [hcard]; linarith only [h1,h2,he,hr,hu]

theorem h2_iff_all_interior {η : ℝ} (hη : 0<η) :
    H2 ↔ ∀ k : ℕ, 4≤k → CoreThreshold k η := by
  constructor
  · intro h k hk ε hε
    filter_upwards [WindowDensity.h2_iff_block_threshold.mp h k hk ε hε] with j hj
    intro _ U hU hf _
    have sub : U ⊆ Icc 1 (4^j) := hU.trans (Icc_subset_Icc (by omega) (Nat.sub_le _ _))
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_r sub hf))
      (by positivity : 0 ≤ (4:ℝ)^j)) (Nat.cast_nonneg j)).trans hj
  · intro h
    exact (h2_iff_interior hη).mpr fun k hk => h k (by omega)

end InteriorPacking
