import Erdos142GoodScales
import KelleyInput

/-! Bounds for packing short three-term progressions inside a longer-progression-free set. -/
open Finset Real Filter Erdos142 ScaleDrops
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology
namespace ShortTriples

def triple (a d : ℕ) : Finset ℕ := {a, a+d, a+2*d}

/-- A union of vertex-disjoint triples, all with common difference at most L. -/
inductive Packed (L : ℕ) : Finset ℕ → Prop
  | empty : Packed L ∅
  | add {U : Finset ℕ} {a d : ℕ} : Packed L U → 0 < d → d ≤ L →
      Disjoint (triple a d) U → Packed L (triple a d ∪ U)

def ShortFree (L : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → d ≤ L → ¬ triple a d ⊆ S

theorem extract (L : ℕ) (S : Finset ℕ) :
    ∃ U ⊆ S, Packed L U ∧ ShortFree L (S \ U) := by
  classical
  by_cases h : ShortFree L S
  · exact ⟨∅,empty_subset _,.empty,by simpa using h⟩
  simp only [ShortFree,not_forall,not_not] at h
  obtain ⟨a,d,hd,hdL,hT⟩ := h
  let T := triple a d
  have ha : a ∈ T := by simp [T,triple]
  have hlt : (S \ T).card < S.card := by
    rw [card_sdiff_of_subset (show T ⊆ S from hT)]
    have hpos := card_pos.mpr ⟨a,ha⟩
    have hle : T.card ≤ S.card := card_le_card hT
    omega
  obtain ⟨U,hU,hpack,hfree⟩ := extract L (S \ T)
  have hdis : Disjoint T U := disjoint_left.mpr fun x hx hu => (mem_sdiff.mp (hU hu)).2 hx
  refine ⟨T ∪ U,union_subset hT (hU.trans sdiff_subset),.add hpack hd hdL hdis,?_⟩
  convert hfree using 1
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto
termination_by S.card

private theorem subset_triple {a d : ℕ} {S : Finset ℕ}
    (h : ∀ i < 3, a+i*d ∈ S) : triple a d ⊆ S := by
  simpa [triple,Finset.insert_subset_iff,Finset.singleton_subset_iff] using (show a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S from
    ⟨by simpa using h 0 (by decide),by simpa using h 1 (by decide),h 2 (by decide)⟩)

/-- A short-triple-free remainder has at most r₃(L) points per L consecutive sites. -/
theorem remainder_bound (q L : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 (q*L))
    (hf : ShortFree L S) : S.card ≤ q*r 3 L := by
  classical
  induction q generalizing S with
  | zero => simpa using card_le_card hS
  | succ q ih =>
    let M := q*L
    let left := S.filter (· ≤ M)
    let right := S.filter (fun x => ¬x ≤ M)
    let B := (Icc 1 L).filter (fun x => M+x ∈ S)
    have hleft : left ⊆ Icc 1 (q*L) := fun x hx =>
      mem_Icc.mpr ⟨(mem_Icc.mp (hS (mem_filter.mp hx).1)).1,(mem_filter.mp hx).2⟩
    have hl := ih left hleft (fun a d hd hdl hh => hf a d hd hdl (hh.trans (filter_subset ..)))
    have hb : B.card ≤ r 3 L := by
      apply card_le_r (filter_subset ..) ((apFree_iff (by decide)).mpr ?_)
      rintro ⟨a,d,hd,ht⟩
      have hy := (mem_Icc.mp (mem_filter.mp (ht 2 (by decide))).1).2
      apply hf (M+a) d hd (by omega) (subset_triple ?_)
      intro i hi
      simpa only [Nat.add_assoc] using (mem_filter.mp (ht i hi)).2
    have hr : right.card ≤ B.card := by
      apply card_le_card_of_injOn (fun x => x-M)
      · intro x hx
        obtain ⟨hxS,hxM⟩ := mem_filter.mp hx
        have htop := (mem_Icc.mp (hS hxS)).2
        rw [Nat.succ_mul] at htop
        change x-M ∈ B
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by dsimp [M] at *; omega⟩,
          by simpa [Nat.add_sub_of_le (by omega : M ≤ x)] using hxS⟩
      · intro x hx y hy he
        have hxm := (mem_filter.mp hx).2
        have hym := (mem_filter.mp hy).2
        dsimp at he; omega
    have hsplit : left.card+right.card = S.card := card_filter_add_card_filter_not ..
    rw [Nat.succ_mul]
    omega

/-- The first missing term in a prospective extension lies between the fourth and kth terms. -/
theorem blocked_extension {S : Finset ℕ} {k a d : ℕ} (hk : 4 ≤ k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d) (ht : triple a d ⊆ S) :
    ∃ i, 3 ≤ i ∧ i < k ∧ a+i*d ∉ S := by
  by_contra! h
  apply (apFree_iff (by omega)).mp hf
  refine ⟨a,d,hd,fun i hi => ?_⟩
  by_cases hh : 3 ≤ i
  · exact h i hh hi
  · apply ht
    interval_cases i <;> simp [triple]

theorem packing_bound (q L : ℕ) {S : Finset ℕ} (hS : S ⊆ Icc 1 (q*L)) :
    ∃ U ⊆ S, Packed L U ∧ S.card ≤ U.card + q*r 3 L := by
  obtain ⟨U,hU,hpack,hshort⟩ := extract L S
  have hrem := remainder_bound q L (S \ U) (sdiff_subset.trans hS) hshort
  have hs := card_sdiff_add_card_eq_card hU
  exact ⟨U,hU,hpack,by omega⟩


theorem small_remainder :
    ∀ᶠ s : ℕ in atTop, density 3 s ≤ 1/((s:ℝ)*log 4)^2 := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4:ℕ))).eventually Erdos142KM.logSquare
  filter_upwards [ht] with s hs
  unfold density
  apply (div_le_iff₀ (by positivity)).mpr
  push_cast at hs
  rw [log_pow] at hs
  norm_num at hs
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using hs

/-- Multiplying the density of omitted sites by j still gives a vanishing error when s² ≫ j. -/
theorem normalized_packing {s j : ℕ} (hsj : s ≤ j) {S : Finset ℕ} (hS : S ⊆ Icc 1 (4^j)) :
    ∃ U ⊆ S, Packed (4^s) U ∧
      (S.card : ℝ)/(4:ℝ)^j ≤ (U.card:ℝ)/(4:ℝ)^j + density 3 s := by
  have he : (4:ℕ)^(j-s)*4^s = 4^j := by rw [←pow_add,Nat.sub_add_cancel hsj]
  obtain ⟨U,hU,hp,hc⟩ := packing_bound (4^(j-s)) (4^s) (he ▸ hS)
  refine ⟨U,hU,hp,?_⟩
  have hcR : (S.card:ℝ) ≤ U.card+(4:ℝ)^(j-s)*(r 3 (4^s):ℝ) := by exact_mod_cast hc
  have heR : (4:ℝ)^(j-s)*4^s = 4^j := by exact_mod_cast he
  unfold density
  rw [←heR]
  field_simp
  exact hcR

noncomputable def shortIndex (j : ℕ) : ℕ := ⌈(j:ℝ)^(2/3:ℝ)⌉₊

private lemma short_bounds {j : ℕ} (hj : 1 ≤ j) :
    shortIndex j ≤ j ∧ (j:ℝ)^(2/3:ℝ) ≤ shortIndex j := by
  have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact ⟨Nat.ceil_le.mpr (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hjR (by norm_num : (2/3:ℝ) ≤ 1)),Nat.le_ceil _⟩

theorem shortIndex_tends : Tendsto shortIndex atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (b:ℝ))] with j hj
  exact_mod_cast hj.trans (Nat.le_ceil ((j:ℝ)^(2/3:ℝ)))

theorem remainder_rate : ∀ᶠ j : ℕ in atTop,
    (j:ℝ)*density 3 (shortIndex j) ≤ (j:ℝ)^(-(1/3:ℝ))/(log 4)^2 := by
  filter_upwards [shortIndex_tends.eventually small_remainder,eventually_ge_atTop 1] with j hj hj1
  have hx : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have hL : 0 < log 4 := log_pos (by norm_num)
  have hp := (short_bounds hj1).2
  have hcmp := one_div_le_one_div_of_le
    (sq_pos_of_pos (mul_pos (rpow_pos_of_pos hx _) hL))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hp hL.le) 2)
  refine (mul_le_mul_of_nonneg_left (hj.trans hcmp) hx.le).trans_eq ?_
  change (j:ℝ)*(1/((j:ℝ)^(2/3:ℝ)*log 4)^2) = (j:ℝ)^(-(1/3:ℝ))/(log 4)^2
  rw [mul_pow,← Real.rpow_mul_natCast hx.le]
  norm_num only [Nat.cast_ofNat,show (2/3:ℝ)*2=4/3 by norm_num]
  have e := Real.rpow_sub hx (1:ℝ) (4/3:ℝ)
  rw [Real.rpow_one] at e
  rw [show -(1/3:ℝ)=1-4/3 by norm_num,e]
  ring

theorem scaled_remainder : Tendsto (fun j : ℕ => (j:ℝ)*density 3 (shortIndex j)) atTop (𝓝 0) := by
  have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_div] using hpow.div_const ((log 4)^2)) (Eventually.of_forall (fun j => by
      change 0 ≤ (j:ℝ)*((r 3 (4^(shortIndex j)):ℝ)/(4:ℝ)^(shortIndex j)); positivity))
  exact remainder_rate

def PackedThreshold (k : ℕ) (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, GoodScales.regular k η j →
    ∀ U : Finset ℕ, U ⊆ Icc 1 (4^j) → (U : Set ℕ).IsAPOfLengthFree k →
      Packed (4^(shortIndex j)) U → (j:ℝ)*((U.card:ℝ)/(4:ℝ)^j) ≤ ε

theorem h2_iff_short_packed {η : ℝ} (hη : 0 < η) :
    H2 ↔ ∀ k : ℕ, 5 ≤ k → PackedThreshold k η := by
  rw [GoodScales.registry_h2_iff_regular hη]
  constructor
  · intro h k hk ε hε
    filter_upwards [h k hk ε hε] with j hj
    intro hreg U hU hf _
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_r hU hf)) (by positivity : 0 ≤ (4:ℝ)^j)) (Nat.cast_nonneg j)).trans (hj hreg)
  · intro h k hk ε hε
    filter_upwards [h k hk (ε/2) (by positivity),
      scaled_remainder.eventually_lt_const (show (0:ℝ)<ε/2 by positivity),eventually_ge_atTop 1] with j hj herr hj1
    intro hreg
    obtain ⟨S,hS,hf,hcard⟩ := exists_maximizer (by omega : 1<k) (4^j)
    obtain ⟨U,hU,hp,hbound⟩ := normalized_packing (short_bounds hj1).1 hS
    have hu := hj hreg U (hU.trans hS) (fun T ht hAP => hf T (ht.trans hU) hAP) hp
    unfold density
    rw [hcard]
    change (j:ℝ)*density 3 (shortIndex j) < ε/2 at herr
    nlinarith only [mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg j),hu,herr]


/-- A missing point can be taken inside the ambient interval by extending the triple
    towards the side that has enough room. The slot u locates its first point. -/
theorem internal_blocker {k N L a d : ℕ} {S : Finset ℕ} (hk : 4 ≤ k)
    (hwide : 2*k*L < N) (hS : S ⊆ Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k)
    (hd : 0 < d) (hL : d ≤ L) (ht : triple a d ⊆ S) :
    ∃ b u : ℕ, 1 ≤ b ∧ b+(k-1)*d ≤ N ∧ a = b+u*d ∧ u+2 < k ∧
      ∃ i < k, b+i*d ∉ S := by
  have hfirst := (mem_Icc.mp (hS (ht (show a ∈ triple a d by simp [triple])))).1
  have hlast := (mem_Icc.mp (hS (ht (show a+2*d ∈ triple a d by simp [triple])))).2
  have hole (b : ℕ) : ∃ i < k, b+i*d ∉ S := by
    by_contra! hall
    exact (apFree_iff (by omega)).mp hf ⟨b,d,hd,hall⟩
  by_cases hright : a+(k-1)*d ≤ N
  · exact ⟨a,0,hfirst,hright,by simp,by omega,hole a⟩
  · have hroom : 2*((k-1)*d) < N := by
      have hh := Nat.mul_le_mul (show k-1 ≤ k by omega) hL
      rw [Nat.mul_assoc] at hwide
      omega
    have he : (k-1)*d = (k-3)*d+2*d := by
      rw [←Nat.add_mul,show k-3+2=k-1 by omega]
    let b := a-(k-3)*d
    have hb : 1 ≤ b := by dsimp [b]; omega
    have heq : a = b+(k-3)*d := by dsimp [b]; omega
    exact ⟨b,k-3,hb,by omega,heq,by omega,hole b⟩

/-- At critical density, disjoint short triples can cover any fixed fraction below one. -/
theorem near_cover {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 (4^j) →
      c ≤ (j:ℝ)*((S.card:ℝ)/(4:ℝ)^j) →
      ∃ U ⊆ S, Packed (4^(shortIndex j)) U ∧
        (1-ε)*(S.card:ℝ) ≤ (U.card:ℝ) := by
  filter_upwards [scaled_remainder.eventually_lt_const (mul_pos hε hc),
    eventually_ge_atTop 1] with j herr hj1
  intro S hS hcrit
  obtain ⟨U,hU,hp,hb⟩ := normalized_packing (short_bounds hj1).1 hS
  refine ⟨U,hU,hp,?_⟩
  change (j:ℝ)*density 3 (shortIndex j) < ε*c at herr
  have hjpos : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have htot := mul_le_mul_of_nonneg_left hb hjpos.le
  have hcut := mul_le_mul_of_nonneg_left hcrit hε.le
  have hstep : (j:ℝ)*((1-ε)*(S.card:ℝ)/(4:ℝ)^j) ≤ j*((U.card:ℝ)/(4:ℝ)^j) := by
    rw [mul_div_assoc]
    nlinarith only [htot,hcut,herr]
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<4^j)).mp ((mul_le_mul_iff_right₀ hjpos).mp hstep)

end ShortTriples
