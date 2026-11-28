import Erdos142InteriorTail

/-! At every fixed cutoff, the optimal heavy tail is comparable to the full
    extremal function, even after restricting all occupied points to the interior. -/
open Finset Filter Erdos142 ShortTriples BlockerChoices GoodScales ScaleDrops
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology
namespace BlockerDistribution

/-- Simultaneously force extremal-order heavy mass and a fraction at least 1-1/q
    of the distinguished triples above T, for every legal assignment. -/
theorem extremal_tail {k : ℕ} (hk : 4≤k) (T q : ℕ) (hq : 1≤q) :
    ∃ K D : ℕ, 0<K ∧ ∀ᶠ j : ℕ in atTop,
      ∃ (P : Finset Index) (S : Finset ℕ) (s d : Index → ℕ),
        Pack k (4^j) (4^(shortIndex j)) P S s d ∧ S.card ≤ 2*k*P.card ∧ (∀ p∈P, d p≤D) ∧
        ∀ f, Legal k (4^j) P S s d f →
          r k (4^j) ≤ K*(heavy P f T).card ∧
          q*(P.card-(heavy P f T).card) ≤ P.card := by
  classical
  obtain ⟨a,rfl⟩ : ∃a,k=a+4 := ⟨k-4,by omega⟩
  let m := 2*T*q+1
  obtain ⟨n,A,hA,hm,hAf⟩ := alphabet m
  let w := (sites a n A).sup id
  have hw (g) (hg : g∈sites a n A) : g≤w := le_sup (f:=id) hg
  let B := 2*w+1
  have hB : 2*w<B := by dsimp [B]; omega
  have powlim := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(4:ℕ))
  obtain ⟨c,hc⟩ := (powlim.eventually (eventually_ge_atTop (2*(B+w)))).exists
  change 2*(B+w)≤4^c at hc
  refine ⟨4^c,(radix a n)^2+radix a n*n,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop 4,
    (powlim.comp shortIndex_tends).eventually (eventually_ge_atTop ((radix a n)^2+radix a n*n)),
    (InteriorPacking.boundary_decay (a+4)).eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with j hj hj4 hL hroom
  let N := 4^j
  let M := 4^(j-c)
  let L := 4^(shortIndex j)
  have eN : 4^c*M=N := by
    dsimp [M,N]; rw [←pow_add, Nat.add_sub_of_le hj]
  have half : 2*(B*M+w)≤N := by
    have h1 := Nat.mul_le_mul_right M hc
    have h2 := Nat.mul_le_mul_left w (show 1≤M by exact Nat.one_le_pow _ _ (by decide))
    rw [eN] at h1
    nlinarith only [h1,h2]
  have room : j*(2*(a+4)*L)<N := by
    change (j:ℝ)*((2*(a+4)*L:ℕ):ℝ)/(4:ℝ)^j<1 at hroom
    rw [div_lt_iff₀ (by positivity),one_mul] at hroom
    exact_mod_cast hroom
  have hstep : 0<L := by dsimp [L]; positivity
  have hmargin := Nat.mul_le_mul_right (2*(a+4)*L) hj4
  rw [Nat.mul_assoc 2 (a+4) L] at room hmargin
  let t := (a+4)*L+1
  have ht : t+B*M+w≤N-(a+4)*L := by dsimp [t]; omega
  obtain ⟨C,hC,hCf,hcard⟩ := exists_maximizer (by omega : 1<a+4) M
  obtain ⟨S,s,d,pack,hsize,hD,tail⟩ := replicated_tail hA hAf hC hCf hw hB (le_refl t) ht hL
  refine ⟨_,S,s,d,pack,hsize,hD,?_⟩
  intro f hf
  let H := (heavy (C ×ˢ (A ×ˢ A)) f T).card
  let Pcount := C.card*(m*m)
  have hl := tail f hf T
  rw [hm] at hl
  change Pcount ≤ H+C.card*(2*m)*T at hl
  have mq : 2*T*q < m := by dsimp [m]; omega
  have mt : 2*T < m := by have := Nat.mul_le_mul_left (2*T) hq; omega
  have mm : 0 < m := by omega
  have hcredit : C.card+C.card*(2*m)*T ≤ Pcount := by
    have h1 := Nat.mul_le_mul_right m (show 2*T+1 ≤ m by omega)
    have h2 := Nat.mul_le_mul_left C.card (show 1+2*m*T ≤ m*m by nlinarith only [h1,mm])
    dsimp [Pcount]; nlinarith only [h2]
  have placed : C.card≤H := by omega
  have lim := r_mul_le (by omega : 1<a+4) M (4^c)
  rw [eN,hcard] at lim
  constructor
  · exact lim.trans (Nat.mul_le_mul_left _ placed)
  · simp only [card_product,hm]
    change q*(Pcount-H)≤Pcount
    have small := Nat.mul_le_mul_left q (show Pcount-H≤C.card*(2*m)*T by omega)
    have cap := Nat.mul_le_mul_left (C.card*m) mq.le
    dsimp [Pcount]
    exact small.trans (by nlinarith only [cap])

/-- Test only the triples charged above T. The assignment can depend on the packing. -/
def TailThreshold (k T : ℕ) (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, regular k η j →
    ∀ (P : Finset Index) (S : Finset ℕ) (s d : Index → ℕ),
      Pack k (4^j) (4^(shortIndex j)) P S s d →
      ∃ f, Legal k (4^j) P S s d f ∧
        (j:ℝ)*(((heavy P f T).card:ℝ)/(4:ℝ)^j) ≤ ε

/-- The cutoff may be any fixed function of the length. -/
theorem h2_iff_heavy {η : ℝ} (hη : 0<η) (T : ℕ → ℕ) :
    H2 ↔ ∀ k : ℕ, 4≤k → TailThreshold k (T k) η := by
  constructor
  · intro h k hk ε hε
    filter_upwards [WindowDensity.h2_iff_block_threshold.mp h k hk ε hε] with j hj
    intro _ P S s d pack
    obtain ⟨f,hf⟩ := legal_exists hk pack
    refine ⟨f,hf,?_⟩
    have hc := (card_le_card (filter_subset _ P) : (heavy P f (T k)).card ≤ P.card).trans
      (card_le_extremal pack)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc)
      (by positivity : 0≤(4:ℝ)^j)) (Nat.cast_nonneg j)).trans hj
  · intro h
    apply (registry_h2_iff_regular hη).mpr
    intro k hk ε hε
    obtain ⟨K,_,hK,force⟩ := extremal_tail (by omega : 4≤k) (T k) 1 (by decide)
    have Kpos : 0<(K:ℝ) := Nat.cast_pos.mpr hK
    filter_upwards [force,h k (by omega) (ε/K) (by positivity)] with j hforce htest
    intro hreg
    obtain ⟨P,S,s,d,pack,_,_,lb⟩ := hforce
    obtain ⟨f,hf,small⟩ := htest hreg P S s d pack
    have nc := (lb f hf).1
    have hc : (r k (4^j):ℝ) ≤ K*((heavy P f (T k)).card:ℝ) := by exact_mod_cast nc
    have bound := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc
      (by positivity : 0≤(4:ℝ)^j)) (Nat.cast_nonneg j)
    rw [le_div_iff₀ Kpos] at small
    unfold density
    calc
      _ ≤ _ := bound
      _ = _ := (by ring : (j:ℝ)*((K*((heavy P f (T k)).card:ℝ))/(4:ℝ)^j)
        = (j*((heavy P f (T k)).card/(4:ℝ)^j))*K)
      _ ≤ _ := small

end BlockerDistribution
