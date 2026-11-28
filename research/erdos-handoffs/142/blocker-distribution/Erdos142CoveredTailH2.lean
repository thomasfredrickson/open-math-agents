import Erdos142CoveredPacking

/-! Fixed-threshold heavy tails already detect H2 when every occupied point
    belongs to the specified packing. -/
open Finset Real Filter Erdos142 ShortTriples GoodScales ScaleDrops
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology
namespace BlockerDistribution

/-- Every point belongs to exactly one displayed triple. A positive fraction
    depending only on k is forced above T; its size is also of extremal order. -/
theorem covered_extremal_tail {k : ℕ} (hk : 4≤k) (T : ℕ) :
    ∃ K : ℕ, 0<K ∧ ∀ᶠ j : ℕ in atTop,
      ∃ (Q : Finset FullIndex) (s d : FullIndex → ℕ),
        let U := Q.biUnion (fun i => triple (s i) (d i))
        Pack k (4^j) (4^(shortIndex j)) Q U s d ∧
        ∀ F, Legal k (4^j) Q U s d F →
          r k (4^j) ≤ K*(heavy Q F T).card ∧
          Q.card ≤ (4*k+2)*(heavy Q F T).card := by
  obtain ⟨K,D,hK,force⟩ := extremal_tail hk T 2 (by decide)
  obtain ⟨j0,hj0⟩ := eventually_atTop.mp force
  refine ⟨16*K,by positivity,?_⟩
  have powlim := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(4:ℕ))
  filter_upwards [eventually_ge_atTop (j0+2),eventually_ge_atTop 4,
    (powlim.comp shortIndex_tends).eventually (eventually_ge_atTop (5*D)),
    (InteriorPacking.boundary_decay k).eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with j hj hj4 hD hroom
  let L := 4^(shortIndex j)
  let N := 4^(j-2)
  let t := k*L+1
  have eq : 16*N=4^j := by
    dsimp [N]; rw [show 16=4^2 by decide,←pow_add,Nat.add_sub_of_le (by omega : 2≤j)]
  have room : j*(2*k*L)<4^j := by
    change (j:ℝ)*((2*k*L:ℕ):ℝ)/(4:ℝ)^j<1 at hroom
    rw [div_lt_iff₀ (by positivity),one_mul] at hroom
    exact_mod_cast hroom
  have hh := Nat.mul_le_mul_right (2*k*L) hj4
  rw [Nat.mul_assoc 2 k L] at hh room
  have posN : 0<N := by dsimp [N]; positivity
  have hr : t+5*N+2≤4^j-k*L := by dsimp [t]; omega
  obtain ⟨P,S,s,d,pack,size,steps,lb⟩ := hj0 (j-2) (by omega)
  obtain ⟨Q,s',d',full,sz,pull⟩ := complete_packing hk pack
    (fun p hp => (Nat.mul_le_mul_left 5 (steps p hp)).trans hD)
    (show 1≤L by exact Nat.one_le_pow _ _ (by decide)) (le_refl t) hr
  refine ⟨Q,s',d',full,?_⟩
  intro F legal
  obtain ⟨f,hf,cmp⟩ := pull F legal
  obtain ⟨ext,fraction⟩ := lb f hf
  have hge := cmp T
  have lower := r_mul_le (by omega : 1<k) N 16
  rw [eq] at lower
  have H := Nat.mul_le_mul_left 16 (ext.trans (Nat.mul_le_mul_left _ hge))
  have hhalf : P.card ≤ 2*(heavy Q F T).card := by omega
  constructor
  · exact lower.trans (by simpa only [Nat.mul_assoc] using H)
  · have cap := Nat.mul_le_mul_left (2*k+1) hhalf
    nlinarith only [sz,size,cap]

def CoveredTailThreshold (k T : ℕ) (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, regular k η j →
    ∀ (Q : Finset FullIndex) (s d : FullIndex → ℕ),
      let U := Q.biUnion (fun i => triple (s i) (d i))
      Pack k (4^j) (4^(shortIndex j)) Q U s d →
      ∃ F, Legal k (4^j) Q U s d F ∧ (j:ℝ)*(((heavy Q F T).card:ℝ)/(4:ℝ)^j) ≤ ε

theorem h2_iff_covered_heavy {η : ℝ} (hη : 0<η) (T : ℕ → ℕ) :
    H2 ↔ ∀ k : ℕ, 4≤k → CoveredTailThreshold k (T k) η := by
  constructor
  · intro h k hk ε hε
    filter_upwards [WindowDensity.h2_iff_block_threshold.mp h k hk ε hε] with j hj
    intro _ Q s d U pack
    obtain ⟨F,legal⟩ := legal_exists hk pack
    refine ⟨F,legal,?_⟩
    have hc := (card_le_card (filter_subset _ Q) : (heavy Q F (T k)).card ≤ Q.card).trans
      (card_le_extremal pack)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc)
      (by positivity : 0≤(4:ℝ)^j)) (Nat.cast_nonneg j)).trans hj
  · intro h
    apply (registry_h2_iff_regular hη).mpr
    intro k hk ε hε
    obtain ⟨K,hK,force⟩ := covered_extremal_tail (by omega : 4≤k) (T k)
    have Kpos : 0<(K:ℝ) := Nat.cast_pos.mpr hK
    filter_upwards [force,h k (by omega) (ε/K) (by positivity)] with j hforce htest
    intro hreg
    obtain ⟨Q,s,d,pack,lb⟩ := hforce
    obtain ⟨F,hF,small⟩ := htest hreg Q s d pack
    have nc := (lb F hF).1
    have hc : (r k (4^j):ℝ) ≤ K*((heavy Q F (T k)).card:ℝ) := by exact_mod_cast nc
    have bound := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc
      (by positivity : 0≤(4:ℝ)^j)) (Nat.cast_nonneg j)
    rw [le_div_iff₀ Kpos] at small
    unfold density
    calc
      _ ≤ _ := bound
      _ = _ := (by ring : (j:ℝ)*((K*((heavy Q F (T k)).card:ℝ))/(4:ℝ)^j)
        = (j*((heavy Q F (T k)).card/(4:ℝ)^j))*K)
      _ ≤ _ := small

/-- Each heavy triple contributes at least T+1 to the sum of the loads seen
    by triples. Summing by holes gives the usual sum of squared loads. -/
theorem tail_energy {ι : Type} [DecidableEq ι] (P : Finset ι) (f : ι → ℕ) (T : ℕ) :
    (T+1)*(heavy P f T).card ≤ ∑ p ∈ P, load P f (f p) := by
  calc
    _ = ∑ _p ∈ heavy P f T, (T+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ heavy P f T, load P f (f p) :=
      sum_le_sum fun p hp => (mem_filter.mp hp).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)

theorem energy_eq_sum_squares {ι : Type} [DecidableEq ι] (P : Finset ι) (f : ι → ℕ) :
    (∑ p ∈ P, load P f (f p)) = ∑ x ∈ P.image f, (load P f x)^2 := by
  calc
    _ = ∑ x ∈ P.image f, ∑ p ∈ P.filter (fun p => f p=x), load P f (f p) :=
      (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem f hp) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      calc
        _ = ∑ _p ∈ P.filter (fun p => f p=x), load P f x :=
          sum_congr rfl (fun p hp => congrArg (load P f) (mem_filter.mp hp).2)
        _ = _ := by simp [load,pow_two]

/-- In a fully covered pack the occupied mass is exactly three times its triple count. -/
theorem packed_mass {ι : Type} [DecidableEq ι] {P : Finset ι} {S : Finset ℕ} {s d : ι → ℕ}
    {k N L : ℕ} (hp : Pack k N L P S s d) :
    (P.biUnion (fun p => triple (s p) (d p))).card = 3*P.card := by
  rw [card_biUnion hp.disjoint]
  have each (p) (h : p∈P) : (triple (s p) (d p)).card=3 := by
    have hd := (hp.steps p h).1
    unfold triple
    rw [card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),card_singleton]
  rw [sum_congr rfl each]
  simp [Nat.mul_comm]

/-- Any proposed fixed bound on the mean load experienced by a triple is exceeded
    in fully packed examples at arbitrarily large regular or unrestricted scales. -/
theorem unbounded_mean_load {k : ℕ} (hk : 4≤k) (M : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∃ (Q : Finset FullIndex) (s d : FullIndex → ℕ),
      let U := Q.biUnion (fun i => triple (s i) (d i))
      Pack k (4^j) (4^(shortIndex j)) Q U s d ∧
      ∀ F, Legal k (4^j) Q U s d F →
        M*Q.card < ∑ p ∈ Q, load Q F (F p) := by
  obtain ⟨K,_,force⟩ := covered_extremal_tail hk (M*(4*k+2))
  filter_upwards [force] with j hj
  obtain ⟨Q,s,d,pack,bound⟩ := hj
  refine ⟨Q,s,d,pack,?_⟩
  intro F hf
  obtain ⟨ext,frac⟩ := bound F hf
  have single : (({1}:Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨z,e,he,h⟩
    have h0 := mem_singleton.mp (h 0 (by omega))
    have h1 := mem_singleton.mp (h 1 (by omega))
    omega
  have pos : 0<r k (4^j) := by
    have h := card_le_r (show ({1}:Finset ℕ) ⊆ Icc 1 (4^j) by
      apply singleton_subset_iff.mpr
      exact mem_Icc.mpr ⟨le_rfl,Nat.one_le_pow _ _ (by decide)⟩) single
    simp only [card_singleton] at h
    omega
  have ne : 0<(heavy Q F (M*(4*k+2))).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at ext
    omega
  have en := tail_energy Q F (M*(4*k+2))
  have cm := Nat.mul_le_mul_left M frac
  rw [Nat.add_mul,Nat.one_mul] at en
  rw [←Nat.mul_assoc] at cm
  omega

end BlockerDistribution
