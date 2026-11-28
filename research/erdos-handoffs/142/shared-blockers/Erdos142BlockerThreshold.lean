import Erdos142SharedBlocker
import Erdos142RegularDrops

/-! Single-hole multiplicity, arbitrary extension positions, and their precise relation to R3.H2. -/
open Finset Real Filter Erdos142 ScaleDrops GoodScales ShortTriples
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology
namespace SharedBlocker

noncomputable def multiplicity (k t L : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ x S D, Fan k t L x S D ∧ D.card=m}

private theorem bounded {k t L : ℕ} (hk : 1<k) (ht : 1≤t) :
    BddAbove {m : ℕ | ∃ x S D, Fan k t L x S D ∧ D.card=m} :=
  ⟨r k L,fun _ ⟨_,_,_,H,he⟩ => he ▸ upper hk ht H⟩

theorem multiplicity_le {k t : ℕ} (hk : 1<k) (ht : 1≤t) (L : ℕ) :
    multiplicity k t L ≤ r k L := by
  apply csSup_le'
  rintro m ⟨_,_,_,H,rfl⟩
  exact upper hk ht H

theorem le_multiplicity {k t L x : ℕ} {S D : Finset ℕ} (hk : 1<k) (ht : 1≤t)
    (H : Fan k t L x S D) : D.card ≤ multiplicity k t L :=
  le_csSup (bounded hk ht) ⟨x,S,D,H,rfl⟩

/-- All t<k layers can be occupied. In particular t=k-1 leaves just the common
    hole missing from each of the selected k-term progressions. -/
theorem full_fan {k t n L : ℕ} (ht : 1≤t) (htk : t<k) (hn : 1≤n)
    (hL : ((t+1)^2+1)*n ≤ L) (x : ℕ) :
    ∃ S D : Finset ℕ, Fan k t L x S D ∧ D.card = r k n ∧ S ⊆ Icc (x+1) (x+t*L) := by
  obtain ⟨B,hB,hf,hcard⟩ := exists_maximizer (by omega : 1<k) n
  obtain ⟨S,D,H,hD,hs⟩ := construct ht htk hn x hB hf
  exact ⟨S,D,{ H with steps := fun d hd => Icc_subset_Icc_right hL (H.steps hd) },
    hD.trans hcard.symm,hs.trans (Icc_subset_Icc_right (Nat.add_le_add_left (Nat.mul_le_mul_left t hL) x))⟩

/-- At every L≥272, the one-sided triple multiplicity is within a factor 18 of r_k(L). -/
theorem sharp_comparison {k L : ℕ} (hk : 4≤k) (hL : 272≤L) :
    multiplicity k 3 L ≤ r k L ∧ r k L ≤ 18*multiplicity k 3 L := by
  let n := L/17
  have hn : 1≤n := by dsimp [n]; omega
  have h17 : ((3+1)^2+1)*n ≤ L := by dsimp [n]; omega
  obtain ⟨S,D,H,hD,_⟩ := full_fan (by decide : 1≤3) (by omega : 3<k) hn h17 1
  have hle := le_multiplicity (by omega) (by decide) H
  have hsize : L≤18*n := by dsimp [n]; omega
  exact ⟨multiplicity_le (by omega) (by decide) L,
    ((r_mono (by omega) hsize).trans (r_mul_le (by omega) n 18)).trans
      (Nat.mul_le_mul_left 18 (hD ▸ hle))⟩

/-- Every triple in the family can use x as a missing point of a containing k-AP
    in its own direction. This allows the blocker to occur on either side. -/
def CanBlock (k x : ℕ) (p : ℕ×ℕ) : Prop :=
  ∃ b u i : ℕ, u+2<k ∧ i<k ∧ p.1=b+u*p.2 ∧ x=b+i*p.2

theorem arbitrary_slots_upper {k L x : ℕ} {F : Finset (ℕ×ℕ)} {S : Finset ℕ}
    (hk : 4≤k) (hL : 1≤L) (hf : (S : Set ℕ).IsAPOfLengthFree k)
    (hs : ∀ p ∈ F, triple p.1 p.2 ⊆ S) (hd : ∀ p ∈ F, p.2 ≤ L)
    (hdis : (F : Set (ℕ×ℕ)).PairwiseDisjoint (fun p => triple p.1 p.2))
    (hblock : ∀ p ∈ F, CanBlock k x p) : F.card ≤ (2*k+1)*r k L := by
  let R := k*L
  let b := x-R
  let A := F.image (fun p => p.1-b+1)
  have dist (p : ℕ×ℕ) (hp : p∈F) : b ≤ p.1 ∧ p.1 ≤ b+2*R := by
    obtain ⟨z,u,i,hu,hi,ha,hx⟩ := hblock p hp
    have h1 : u*p.2 ≤ R := Nat.mul_le_mul (by omega) (hd p hp)
    have h2 : i*p.2 ≤ R := Nat.mul_le_mul hi.le (hd p hp)
    dsimp [b]; omega
  have memstart (p : ℕ×ℕ) (hp : p∈F) : p.1 ∈ S :=
    hs p hp (by simp [triple])
  have hc : A.card=F.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    have h1 := dist p hp
    have h2 := dist q hq
    change p.1-b+1=q.1-b+1 at he
    have eqs : p.1=q.1 := by omega
    by_contra hneq
    exact (disjoint_left.mp (hdis hp hq hneq)) (show p.1 ∈ triple p.1 p.2 by simp [triple])
      (by rw [eqs]; simp [triple])
  have hA : A ⊆ Icc 1 (2*R+1) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have := dist p hp
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have free : (A : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a,d,hd',h⟩
    have ha : 1 ≤ a := by
      simpa using (mem_Icc.mp (hA (h 0 (by omega)))).1
    apply (apFree_iff (by omega)).mp hf
    refine ⟨b+(a-1),d,hd',fun i hi => ?_⟩
    obtain ⟨p,hp,he⟩ := mem_image.mp (h i hi)
    have := dist p hp
    have hh : b+(a-1)+i*d=p.1 := by omega
    rw [hh]; exact memstart p hp
  rw [←hc]
  apply (card_le_r hA free).trans
  apply (r_mono (by omega : 1<k) (show 2*R+1 ≤ (2*k+1)*L by dsimp [R]; nlinarith)).trans
  exact r_mul_le (by omega) L (2*k+1)

theorem h2_iff_multiplicity :
    H2 ↔ ∀ k : ℕ, 4≤k → ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop,
      (j:ℝ)*((multiplicity k 3 (4^j):ℝ)/(4:ℝ)^j) ≤ ε := by
  rw [WindowDensity.h2_iff_block_threshold]
  constructor
  · intro h k hk ε hε
    filter_upwards [h k hk ε hε] with j hj
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (multiplicity_le (by omega : 1<k) (by decide : 1≤3) (4^j))) (by positivity))
      (Nat.cast_nonneg j)).trans hj
  · intro h k hk ε hε
    have htop := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(4:ℕ))).eventually (eventually_ge_atTop 272)
    filter_upwards [h k hk (ε/18) (by positivity),htop] with j hj hbig
    have hcmp := (sharp_comparison hk hbig).2
    have hreal : (r k (4^j):ℝ) ≤ 18*multiplicity k 3 (4^j) := by exact_mod_cast hcmp
    have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hreal (by positivity : 0 ≤ (4:ℝ)^j)) (Nat.cast_nonneg j)
    rw [mul_div_assoc (18:ℝ)] at hh
    nlinarith only [hh,hj]

theorem h2_iff_regular_multiplicity {η : ℝ} (hη : 0<η) :
    H2 ↔ ∀ k : ℕ, 4≤k → ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, regular k η j →
      (j:ℝ)*((multiplicity k 3 (4^j):ℝ)/(4:ℝ)^j) ≤ ε := by
  constructor
  · intro h k hk ε hε
    filter_upwards [h2_iff_multiplicity.mp h k hk ε hε] with j hj using fun _ => hj
  · intro h
    apply (GoodScales.registry_h2_iff_regular hη).mpr
    intro k hk ε hε
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(4:ℕ))).eventually (eventually_ge_atTop 272)
    filter_upwards [h k (by omega) (ε/18) (by positivity),ht] with j hj hb
    intro hr
    have hm := hj hr
    have hreal : (r k (4^j):ℝ) ≤ 18*multiplicity k 3 (4^j) := by exact_mod_cast (sharp_comparison (by omega : 4≤k) hb).2
    have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hreal (by positivity : 0 ≤ (4:ℝ)^j)) (Nat.cast_nonneg j)
    rw [mul_div_assoc (18:ℝ)] at hh
    unfold density
    nlinarith only [hh,hm]

theorem no_triple_below_four {k a d : ℕ} {S : Finset ℕ} (hk : 1<k) (hk3 : k≤3)
    (hf : (S:Set ℕ).IsAPOfLengthFree k) (hd : 0<d) : ¬ triple a d ⊆ S := by
  intro ht
  apply (apFree_iff hk).mp hf
  refine ⟨a,d,hd,fun i hi => ht ?_⟩
  have ii : i<3 := hi.trans_le hk3
  interval_cases i <;> simp [triple]

end SharedBlocker
