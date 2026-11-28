import Erdos142MovingBand
import Erdos142BandCapacity

/-! Test the R3.H2 threshold on a prescribed moving additive interval of steps. -/
open Finset Filter Erdos142 ShortTriples SharedBlocker BlockerDistribution GoodScales ScaleDrops
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology
namespace StepBands

def BandThreshold (k T W : ℕ) (X : ℕ → ℕ) (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, regular k η j →
    ∀ (Q : Finset FullIndex) (s d : FullIndex → ℕ),
      let U := Q.biUnion (fun i => triple (s i) (d i))
      Pack k (4^j) (4^(shortIndex j)) Q U s d →
      (∀ i∈Q, X j≤d i ∧ d i≤X j+W) →
      ∃ F, Legal k (4^j) Q U s d F ∧ (j:ℝ)*(((heavy Q F T).card:ℝ)/(4:ℝ)^j) ≤ ε

/-- Prescribe the locations before testing H2. A single fixed sufficient width
    per length can then be chosen independently of all those locations. -/
theorem h2_iff_prescribed_band {η : ℝ} (hη : 0<η) (T : ℕ → ℕ) :
    ∃ W : ℕ → ℕ, ∀ X : ℕ → ℕ → ℕ,
      (∀ k, 4≤k → ∀ᶠ j : ℕ in atTop, X k j+W k≤4^(shortIndex j)) →
      (H2 ↔ ∀ k : ℕ, 4≤k → BandThreshold k (T k) (W k) (X k) η) := by
  classical
  have force (k : ℕ) := moving_band (k:=max 4 k) (le_max_left ..) (T k)
  choose W K pos all using force
  refine ⟨W,?_⟩
  intro X room
  constructor
  · intro h k hk ε hε
    filter_upwards [(h2_iff_covered_heavy hη T).mp h k hk ε hε] with j test
    intro reg Q s d U pack _
    exact test reg Q s d pack
  · intro h
    apply (registry_h2_iff_regular hη).mpr
    intro k hk ε hε
    have hk' : 4≤k := by omega
    have hK : 0<(K k:ℝ) := Nat.cast_pos.mpr (pos k)
    filter_upwards [all k,room k hk',h k hk' (ε/K k) (by positivity)] with j hj hroom ht
    intro reg
    obtain ⟨Q,s,d,pack,band,lb⟩ := hj (X k j) hroom
    rw [max_eq_right hk'] at pack lb
    obtain ⟨F,legal,small⟩ := ht reg Q s d pack band
    have nc := (lb F legal).1
    have hc : (r k (4^j):ℝ) ≤ K k*((heavy Q F (T k)).card:ℝ) := by exact_mod_cast nc
    have bound := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc
      (by positivity : 0≤(4:ℝ)^j)) (Nat.cast_nonneg j)
    rw [le_div_iff₀ hK] at small
    unfold density
    calc
      _ ≤ _ := bound
      _ = _ := (by ring : (j:ℝ)*((K k*((heavy Q F (T k)).card:ℝ))/(4:ℝ)^j)
        = (j*((heavy Q F (T k)).card/(4:ℝ)^j))*K k)
      _ ≤ _ := small

/-- A concrete moving location is half of the short-step cutoff. -/
theorem h2_iff_half_cutoff {η : ℝ} (hη : 0<η) (T : ℕ → ℕ) :
    ∃ W : ℕ → ℕ, H2 ↔ ∀ k : ℕ, 4≤k →
      BandThreshold k (T k) (W k) (fun j => 4^(shortIndex j)/2) η := by
  obtain ⟨W,iff⟩ := h2_iff_prescribed_band hη T
  refine ⟨W,iff (fun _ j => 4^(shortIndex j)/2) ?_⟩
  intro k _
  have lim := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(4:ℕ))).comp shortIndex_tends
  filter_upwards [lim.eventually (eventually_ge_atTop (2*W k))] with j hj
  change 2*W k≤4^(shortIndex j) at hj
  omega

end StepBands
