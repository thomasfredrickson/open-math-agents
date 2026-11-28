import Erdos142BlockerChoices

/-! The single-hole upper bound remains sharp when the missing extension is chosen optimally.
    The construction uses the left end of the positive integers. -/
open Finset Filter Erdos142 ShortTriples SharedBlocker GoodScales
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace ForcedBlocker

def base (k n : ℕ) := (2*k+7)*n
def start (n b : ℕ) := 1+3*(n-b)
def direction (k n b : ℕ) := base k n+b
def pos (k n t b : ℕ) := start n b + t*direction k n b
def hub (k n : ℕ) := 1+3*n+3*base k n
def sites (k n : ℕ) (B : Finset ℕ) :=
  ((range k).erase 3).biUnion (fun t => B.image (pos k n t))

private def digit (n t b : ℕ) := t*b+3*(n-b)
private lemma encode (k n t b : ℕ) :
    pos k n t b = 1+digit n t b+base k n*t := by
  unfold pos start direction digit; ring

private lemma digit_bound {k n t b : ℕ} (ht : t<k) (hb : b≤n) :
    digit n t b ≤ (k+3)*n := by
  have h1 := Nat.mul_le_mul ht.le hb
  have h2 := Nat.mul_le_mul_left 3 (Nat.sub_le n b)
  unfold digit; nlinarith only [h1,h2]

private lemma midpoint_label {k n t u v b c e : ℕ} (hn : 0<n)
    (ht : t<k) (hu : u<k) (hv : v<k) (hb : b≤n) (hc : c≤n) (he : e≤n)
    (H : pos k n t b+pos k n v e=pos k n u c+pos k n u c) : t+v=u+u := by
  simp only [encode] at H
  have h1 := digit_bound ht hb
  have h2 := digit_bound hu hc
  have h3 := digit_bound hv he
  have hbase : 2*((k+3)*n)<base k n := by unfold base; nlinarith only [hn]
  apply (BlockerChoices.split_digits (V:=base k n) (a:=digit n t b+digit n v e)
    (b:=digit n u c+digit n u c) (by omega) (by omega) (by nlinarith only [H])).2

private lemma unique_label {k n t u b c : ℕ} (hn : 0<n)
    (ht : t<k) (hu : u<k) (hb : b≤n) (hc : c≤n) (H : pos k n t b=pos k n u c) : t=u := by
  have h1 := digit_bound ht hb
  have h2 := digit_bound hu hc
  have hbase : (k+3)*n<base k n := by unfold base; nlinarith only [hn,Nat.zero_le (k*n)]
  rw [encode,encode] at H
  exact (BlockerChoices.split_digits (V:=base k n) (a:=digit n t b) (b:=digit n u c)
    (by omega) (by omega) (by omega)).2

private lemma pos_int {k n t b : ℕ} (hb : b≤n) :
    (pos k n t b:ℤ)=1+3*(n:ℤ)+(base k n:ℤ)*t+((t:ℤ)-3)*b := by
  unfold pos start direction
  push_cast [Nat.cast_sub hb]; ring

private lemma no_line {k : ℕ} {B : Finset ℕ} (hk : 1<k)
    (hf : (B:Set ℕ).IsAPOfLengthFree k) (g : Fin k → ℕ) (hg : ∀j,g j∈B)
    (d : ℤ) (line : ∀j,(g j:ℤ)=g ⟨0,by omega⟩+(j.val:ℤ)*d) : d=0 := by
  by_contra hd
  apply (apFree_iff hk).mp hf
  rcases lt_or_gt_of_ne hd with hneg|hpos
  · let e : Fin k := ⟨k-1,by omega⟩
    refine ⟨g e,(-d).toNat,by omega,fun i hi => ?_⟩
    let j : Fin k := ⟨k-1-i,by omega⟩
    have h1 := line e
    have h2 := line j
    have hej : (j.val:ℤ)=(e.val:ℤ)-i := by dsimp [j,e]; rw [Nat.cast_sub (by omega)]
    rw [hej] at h2
    have eq : g e+i*(-d).toNat=g j := by
      apply Nat.cast_injective (R:=ℤ)
      push_cast [Int.toNat_of_nonneg (show 0≤ -d by omega)]
      linarith only [h1,h2]
    rw [eq]; exact hg j
  · refine ⟨g ⟨0,by omega⟩,d.toNat,by omega,fun i hi => ?_⟩
    have eq : g ⟨0,by omega⟩+i*d.toNat=g ⟨i,hi⟩ := by
      apply Nat.cast_injective (R:=ℤ)
      push_cast [Int.toNat_of_nonneg hpos.le]; exact (line ⟨i,hi⟩).symm
    rw [eq]; exact hg _

theorem free {a n : ℕ} (hn : 0<n) {B : Finset ℕ} (hB : B ⊆ Icc 1 n)
    (hf : (B:Set ℕ).IsAPOfLengthFree (a+4)) :
    ((sites (a+4) n B : Finset ℕ):Set ℕ).IsAPOfLengthFree (a+4) := by
  apply (apFree_iff (by omega : 1<a+4)).mpr
  rintro ⟨c,d,hd,ha⟩
  have reps (j : Fin (a+4)) : ∃ t ∈ (range (a+4)).erase 3, ∃ b ∈ B,
      pos (a+4) n t b=c+j.val*d := by
    obtain ⟨t,ht,hh⟩ := mem_biUnion.mp (ha j.val j.isLt)
    obtain ⟨b,hb,he⟩ := mem_image.mp hh
    exact ⟨t,ht,b,hb,he⟩
  choose t ht b hb eq using reps
  have tlt j := mem_range.mp (mem_erase.mp (ht j)).2
  have bnd j := (mem_Icc.mp (hB (hb j))).2
  let f (j : Fin (a+4)) := a+1+t j
  have lab (j) : f j ∈ BlockerChoices.labels a := by
    have hh := tlt j
    have hne := (mem_erase.mp (ht j)).1
    apply mem_filter.mpr
    dsimp [f,BlockerChoices.lengthIndex]
    exact ⟨mem_range.mpr (by omega),by omega⟩
  have mids (i : ℕ) (hi : i+2<a+4) :=
    midpoint_label hn (tlt ⟨i,by omega⟩) (tlt ⟨i+1,by omega⟩) (tlt ⟨i+2,hi⟩)
      (bnd ⟨i,by omega⟩) (bnd ⟨i+1,by omega⟩) (bnd ⟨i+2,hi⟩)
      (by rw [eq,eq,eq]; simp only [Nat.add_mul]; omega)
  have fixed := BlockerChoices.label_rigid a f lab (fun i hi => by dsimp [f]; have := mids i hi; omega)
  let z : Fin (a+4) := ⟨0,by omega⟩
  let o : Fin (a+4) := ⟨1,by omega⟩
  have const (j) : t j=t z := Nat.add_left_cancel (fixed j)
  have inner (j) : 1+3*(n:ℤ)+(base (a+4) n:ℤ)*t z+((t z:ℤ)-3)*b j =
      c+(j.val:ℤ)*d := by
    have hh := congrArg (Nat.cast : ℕ → ℤ) (eq j)
    rw [pos_int (bnd j),const j] at hh; push_cast at hh; exact hh
  have h0 := inner z
  have h1 := inner o
  simp only [z,Nat.cast_zero,zero_mul,add_zero] at h0
  simp only [o,Nat.cast_one,one_mul] at h1
  let s : ℤ := (b o:ℤ)-b z
  have slope : ((t z:ℤ)-3)*s=d := by dsimp [s]; linarith only [h0,h1]
  have hcoef : (t z:ℤ)-3 ≠ 0 := by have := (mem_erase.mp (ht z)).1; omega
  have line (j) : (b j:ℤ)=b z+(j.val:ℤ)*s := by
    apply mul_left_cancel₀ hcoef
    rw [mul_add,show ((t z:ℤ)-3)*((j.val:ℤ)*s)=(j.val:ℤ)*(((t z:ℤ)-3)*s) by ring,slope]
    linarith only [inner j,h0]
  have hz := no_line (by omega : 1<a+4) hf b hb s line
  rw [hz,mul_zero] at slope
  omega

theorem internal_hub {k n b : ℕ} (hb : b≤n) : pos k n 3 b = hub k n := by
  apply Nat.cast_injective (R:=ℤ)
  rw [pos_int hb]; unfold hub; push_cast; ring

theorem occupied_and_forced {a n : ℕ} (hn : 0<n) {B : Finset ℕ} (hB : B ⊆ Icc 1 n)
    {b : ℕ} (hb : b∈B) :
    triple (start n b) (direction (a+4) n b) ⊆ sites (a+4) n B ∧
    ∀ x, (x ∉ sites (a+4) n B ∧ CanBlock (a+4) x (start n b,direction (a+4) n b)) ↔
      x=hub (a+4) n := by
  have hbr := (mem_Icc.mp (hB hb)).2
  have has (t : ℕ) (ht : t<a+4) (h3 : t≠3) : pos (a+4) n t b∈sites (a+4) n B :=
    mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨h3,mem_range.mpr ht⟩,mem_image.mpr ⟨b,hb,rfl⟩⟩
  have miss : hub (a+4) n ∉ sites (a+4) n B := by
    intro h
    obtain ⟨t,ht,hh⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,he⟩ := mem_image.mp hh
    rw [←internal_hub (k:=a+4) hbr] at he
    exact (mem_erase.mp ht).1 (unique_label hn (mem_range.mp (mem_erase.mp ht).2) (by omega)
      (mem_Icc.mp (hB hv)).2 hbr he)
  have small : start n b < direction (a+4) n b := by
    unfold start direction base
    have hsub := Nat.sub_le n b
    nlinarith only [hsub,hn,Nat.zero_le (a*n)]
  constructor
  · intro y hy
    simp only [triple,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · simpa [pos] using has 0 (by omega) (by decide)
    · simpa [pos] using has 1 (by omega) (by decide)
    · exact has 2 (by omega) (by decide)
  · intro x
    constructor
    · rintro ⟨hm,c,u,i,_,hi,hs,hx⟩
      change start n b=c+u*direction (a+4) n b at hs
      change x=c+i*direction (a+4) n b at hx
      have hu : u=0 := by
        by_contra! h
        have hh := Nat.mul_le_mul_right (direction (a+4) n b) (show 1≤u by omega)
        simp only [one_mul] at hh; omega
      subst u
      simp only [zero_mul,add_zero] at hs
      subst c
      have he : pos (a+4) n i b = x := hx.symm
      by_cases h : i=3
      · subst i; exact he.symm.trans (internal_hub hbr)
      · exact (hm (he ▸ has i hi h)).elim
    · rintro rfl
      exact ⟨miss,start n b,0,3,by omega,by omega,by simp,(internal_hub hbr).symm⟩

theorem disjoint_triples {a n : ℕ} (hn : 0<n) {B : Finset ℕ} (hB : B ⊆ Icc 1 n) :
    (B : Set ℕ).PairwiseDisjoint (fun b => triple (start n b) (direction (a+4) n b)) := by
  have rep (b y : ℕ) (hy : y∈triple (start n b) (direction (a+4) n b)) :
      ∃ t≤2, pos (a+4) n t b=y := by
    simp only [triple,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact ⟨0,by decide,by simp [pos]⟩
    · exact ⟨1,by decide,by simp [pos]⟩
    · exact ⟨2,by decide,rfl⟩
  intro b hb c hc hne
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨t,ht,he⟩ := rep b y hy
  obtain ⟨u,hu,he'⟩ := rep c y hy'
  have bnd := (mem_Icc.mp (hB hb)).2
  have cnd := (mem_Icc.mp (hB hc)).2
  have H := he.trans he'.symm
  have tu := unique_label hn (by omega : t<a+4) (by omega : u<a+4) bnd cnd H
  subst u
  have hh := congrArg (Nat.cast : ℕ → ℤ) H
  rw [pos_int bnd,pos_int cnd] at hh
  have hprod : ((t:ℤ)-3)*((b:ℤ)-c)=0 := by linarith only [hh]
  have := (mul_eq_zero.mp hprod).resolve_left (by omega)
  exact hne (by omega)


/-- Every chosen triple is witnessed by a full k-window in [1,N]. The equivalence
    excludes even alternative missing slots on any natural-number k-window. -/
structure Certificate (k L N : ℕ) (S B : Finset ℕ) (x : ℕ) (s d : ℕ→ℕ) : Prop where
  subset_interval : S ⊆ Icc 1 N
  free_set : (S:Set ℕ).IsAPOfLengthFree k
  hole : x ∈ Icc 1 N ∧ x ∉ S
  steps : ∀ b∈B, 0<d b ∧ d b≤L
  windows : ∀ b∈B, 1 ≤ s b ∧ s b+(k-1)*d b≤N ∧ x=s b+3*d b
  occupied : ∀ b∈B, triple (s b) (d b) ⊆ S
  disjoint : (B : Set ℕ).PairwiseDisjoint (fun b => triple (s b) (d b))
  unique_hole : ∀ b∈B, ∀ y, (y∉S ∧ CanBlock k y (s b,d b)) ↔ y=x

theorem optimal_lower {k L N : ℕ} (hk : 4≤k) (hL : (2*k+8)^2≤L)
    (hN : 1+(k+1)*L≤N) :
    ∃ S B x s d, Certificate k L N S B x s d ∧ r k L ≤ (2*k+9)*B.card := by
  obtain ⟨a,rfl⟩ : ∃a, k=a+4 := ⟨k-4,by omega⟩
  let C := 2*(a+4)+8
  let n := L/C
  have hC : 0<C := by dsimp [C]; omega
  have hsq : C*C≤L := by simpa only [C,pow_two] using hL
  have hcn : C≤n := Nat.le_div_iff_mul_le hC |>.mpr hsq
  have hn : 0<n := hC.trans_le hcn
  have hle : C*n≤L := Nat.mul_div_le L C
  have hmod : L%C+C*n=L := Nat.mod_add_div L C
  have hrest := Nat.mod_lt L hC
  have htop : L≤(C+1)*n := by rw [Nat.add_mul,one_mul]; omega
  obtain ⟨B,hB,hf,hcard⟩ := exists_maximizer (by omega : 1<a+4) n
  have cap (b : ℕ) (hb : b≤n) : direction (a+4) n b≤L := by
    unfold direction base
    have eq : C*n=(2*(a+4)+7)*n+n := by dsimp [C]; ring
    omega
  have len (b : ℕ) (hb : b≤n) (t : ℕ) (ht : t≤a+4) :
      pos (a+4) n t b ∈ Icc 1 N := by
    have ds := cap b hb
    have hs : 3*(n-b)≤L := by
      have H := Nat.mul_le_mul (show 3≤C by dsimp [C]; omega) (Nat.sub_le n b)
      omega
    have H := Nat.mul_le_mul ht ds
    unfold pos start
    apply mem_Icc.mpr
    rw [Nat.add_mul,one_mul] at hN
    exact ⟨by omega,by omega⟩
  have hbnd (b) (hb : b∈B) := (mem_Icc.mp (hB hb)).2
  have hS : sites (a+4) n B ⊆ Icc 1 N := by
    intro y hy
    obtain ⟨t,ht,hh⟩ := mem_biUnion.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hh
    exact len b (hbnd _ hb) t (mem_range.mp (mem_erase.mp ht).2).le
  have hfree := free (a:=a) hn hB hf
  have facts b hb := occupied_and_forced (a:=a) hn hB (b:=b) hb
  have hhub : hub (a+4) n ∈ Icc 1 N := by
    rw [←internal_hub (b:=0) (Nat.zero_le n)]
    exact len 0 (Nat.zero_le _) 3 (by omega)
  have hmissing : hub (a+4) n ∉ sites (a+4) n B := by
    by_cases he : B.Nonempty
    · obtain ⟨b,hb⟩ := he
      exact (((facts b hb).2 _).mpr rfl).1
    · rw [not_nonempty_iff_eq_empty.mp he]; simp [sites]
  refine ⟨sites (a+4) n B,B,hub (a+4) n,start n,direction (a+4) n,
    ⟨hS,hfree,⟨hhub,hmissing⟩,?_,?_,fun b hb => (facts b hb).1,disjoint_triples hn hB,fun b hb => (facts b hb).2⟩,?_⟩
  · intro b hb
    have h1 := (mem_Icc.mp (hB hb)).1
    exact ⟨by unfold direction; omega,cap b (hbnd _ hb)⟩
  · intro b hb
    exact ⟨by unfold start; omega,(mem_Icc.mp (len _ (hbnd _ hb) (a+4-1) (by omega))).2,
      (internal_hub (k:=a+4) (hbnd _ hb)).symm⟩
  · have hr := (r_mono (by omega : 1<a+4) htop).trans (r_mul_le (by omega) n (C+1))
    simpa only [hcard,C,show 2*(a+4)+8+1=2*(a+4)+9 by omega] using hr

private lemma short_room (R : ℕ) : ∀ᶠ j : ℕ in atTop, shortIndex j+R≤j := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlim.eventually (eventually_ge_atTop 2),eventually_ge_atTop (2*R+1)] with j hj hR
  change 2≤(j:ℝ)^(1/3:ℝ) at hj
  have hx : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have he : (j:ℝ)^(2/3:ℝ)*(j:ℝ)^(1/3:ℝ)=(j:ℝ) := by
    rw [←Real.rpow_add hx,show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_left hj (by positivity : 0≤(j:ℝ)^(2/3:ℝ))
  have hR' : 2*(R:ℝ)+1≤j := by exact_mod_cast hR
  have hs : shortIndex j≤j-R := Nat.ceil_le.mpr (by rw [Nat.cast_sub (by omega : R≤j)]; linarith)
  omega

/-- The forced lower bound applies on all sufficiently large scales at the precise
    short-step cutoff used in the pinned H2 reduction. -/
theorem at_short_scales {k : ℕ} (hk : 4≤k) :
    ∀ᶠ j : ℕ in atTop, ∃ S B x s d, Certificate k (4^(shortIndex j)) (4^j) S B x s d ∧
      r k (4^(shortIndex j)) ≤ (2*k+9)*B.card := by
  obtain ⟨R,hR⟩ := pow_unbounded_of_one_lt (k+2) (by decide : 1<(4:ℕ))
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(4:ℕ))).comp shortIndex_tends
  filter_upwards [ht.eventually (eventually_ge_atTop ((2*k+8)^2)),short_room R] with j hj hs
  apply optimal_lower hk hj
  have hh := Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) hs
  rw [pow_add] at hh
  have hp := Nat.mul_le_mul_left (4^(shortIndex j)) hR.le
  have hpos := Nat.one_le_pow (shortIndex j) 4 (by decide)
  change 1+(k+1)*4^(shortIndex j)≤4^j
  nlinarith only [hh,hp,hpos]

end ForcedBlocker
