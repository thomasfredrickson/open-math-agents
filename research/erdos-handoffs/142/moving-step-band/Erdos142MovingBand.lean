import Erdos142BandCopies
import Erdos142BandCompletion

/-! Extremal-order heavy mass with every step in one moving interval of fixed width. -/
open Finset Filter Erdos142 ShortTriples SharedBlocker BlockerDistribution BlockerChoices GoodScales ScaleDrops
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology
namespace StepBands

/-- Width and comparison constant are independent of the scale index and band location. -/
theorem moving_band {k : ℕ} (hk : 4≤k) (T : ℕ) :
    ∃ W K : ℕ, 0<K ∧ ∀ᶠ j : ℕ in atTop, ∀ X : ℕ, X+W≤4^(shortIndex j) →
      ∃ (Q : Finset FullIndex) (s d : FullIndex → ℕ),
        let U := Q.biUnion (fun i => triple (s i) (d i))
        Pack k (4^j) (4^(shortIndex j)) Q U s d ∧
        (∀ i∈Q, X≤d i ∧ d i≤X+W) ∧
        ∀ F, Legal k (4^j) Q U s d F →
          r k (4^j) ≤ K*(heavy Q F T).card ∧ Q.card ≤ (4*k+2)*(heavy Q F T).card := by
  classical
  obtain ⟨a,rfl⟩ : ∃ a,k=a+4 := ⟨k-4,by omega⟩
  let m := 4*T+2
  obtain ⟨n,A,hA,hm,hAf⟩ := alphabet m
  let w := (sites a n A).sup id
  have hw (g) (hg : g∈sites a n A) : g≤w := le_sup (f:=id) hg
  let B := 2*w+1
  let J := 2*lengthIndex a+1
  let D := (radix a n)^2+radix a n*n
  let W := 10*B+5*D+1
  let V := B+2*B*J
  let R := 2*(a+4)+J+w+8
  have hB : 2*w<B := by dsimp [B]; omega
  have hJ : 2*lengthIndex a<J := by dsimp [J]; omega
  have powlim := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(4:ℕ))
  obtain ⟨c,hc⟩ := (powlim.eventually (eventually_ge_atTop (64*V))).exists
  change 64*V≤4^c at hc
  refine ⟨W,4^c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop 64,
    (InteriorPacking.boundary_decay R).eventually_lt_const (by norm_num : (0:ℝ)<1)]
    with j hj hj64 room
  intro X hX
  let L := 4^(shortIndex j)
  let N := 4^j
  let N₀ := 4^(j-2)
  let M := 4^(j-c)
  let t := (a+4)*L+1
  have eN : 4^c*M=N := by dsimp [M,N]; rw [←pow_add,Nat.add_sub_of_le hj]
  have e16 : 16*N₀=N := by
    dsimp [N₀,N]; rw [show 16=4^2 by decide,←pow_add,Nat.add_sub_of_le (by omega : 2≤j)]
  have hL1 : 1≤L := Nat.one_le_pow _ _ (by decide)
  have small : j*(2*R*L)<N := by
    change (j:ℝ)*((2*R*L:ℕ):ℝ)/(4:ℝ)^j<1 at room
    rw [div_lt_iff₀ (by positivity),one_mul] at room
    exact_mod_cast room
  have marg := Nat.mul_le_mul_right (2*R*L) hj64
  rw [Nat.mul_assoc 2 R L] at small marg
  have hcM : 64*(V*M)≤N := by
    have h := Nat.mul_le_mul_right M hc
    rwa [Nat.mul_assoc,eN] at h
  have hR : 4*(R*L)≤N₀ := by omega
  have hV : 4*(V*M)≤N₀ := by omega
  let h := X/(10*B)+1
  let Y := 2*B*h
  have hpos : 0<h := by exact Nat.succ_pos _
  have eY : 5*Y=10*B*(X/(10*B))+10*B := by dsimp [Y,h]; ring
  have win : X≤5*Y ∧ 5*Y≤X+10*B := by
    have := Nat.mod_add_div X (10*B)
    have := Nat.mod_lt X (show 0<10*B by omega)
    omega
  change X+W≤L at hX
  have bend : 5*(Y+D)+1≤L := by dsimp [W] at hX; omega
  have reach : Y*J≤J*L := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left J (by omega)
  have hwL := Nat.mul_le_mul_left w hL1
  have cap : 2*((a+4)*L)+J*L+w+1 ≤ R*L := by dsimp [R]; nlinarith only [hwL,hL1]
  have tin : t+V*M+Y*J+w≤N₀-(a+4)*L := by dsimp [t]; omega
  have control : 2*((a+4)*L)+2*L+1≤R*L := by dsimp [R]; nlinarith only [hL1,Nat.zero_le (J*L),Nat.zero_le (w*L)]
  have tout : t+5*N₀+2*(5*Y+1)≤N-(a+4)*L := by dsimp [t]; omega
  obtain ⟨C,hC,hCf,hcard⟩ := exists_maximizer (by omega : 1<a+4) M
  let P := C ×ˢ (A ×ˢ A)
  obtain ⟨S,s,d,pack,size,band,tail⟩ := band_copies hA hAf hC hCf hpos hw hB hJ (le_refl t) tin
    (show Y+D≤L by omega)
  obtain ⟨Q,s',d',full,finalBand,sz,pull⟩ := complete_band (by omega : 4≤a+4) pack band bend (le_refl t) tout
  refine ⟨Q,s',d',full,?_,?_⟩
  · intro i hi
    have b := finalBand i hi
    change 5*Y≤d' i ∧ d' i≤5*Y+5*D+1 at b
    dsimp [W]; omega
  · intro F hF
    obtain ⟨f,hf,cmp⟩ := pull F hF
    have low := tail f hf T
    have pcard : P.card=C.card*(m*m) := by simp [P,card_product,hm]
    change P.card ≤ (heavy P f T).card+C.card*(2*A.card)*T at low
    rw [hm] at low
    have weight : 2*(C.card*(2*m)*T) ≤ P.card := by
      rw [pcard]
      have hh := Nat.mul_le_mul_left (C.card*m) (show 4*T ≤ m by dsimp [m]; omega)
      nlinarith only [hh]
    have cmp' := cmp T
    change (heavy P f T).card≤(heavy Q F T).card at cmp'
    have half : P.card≤2*(heavy Q F T).card := by omega
    have two : 2*C.card≤P.card := by
      rw [pcard]; rw [Nat.mul_comm 2]; apply Nat.mul_le_mul_left
      have mm : 2 ≤ m := by dsimp [m]; omega
      nlinarith only [Nat.mul_le_mul mm mm]
    have ext := r_mul_le (by omega : 1<a+4) M (4^c)
    rw [eN,hcard] at ext
    refine ⟨ext.trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
    change S.card≤2*(a+4)*P.card at size
    change Q.card≤P.card+S.card at sz
    have credit := Nat.mul_le_mul_left (2*(a+4)+1) half
    nlinarith only [sz,size,credit]

end StepBands
