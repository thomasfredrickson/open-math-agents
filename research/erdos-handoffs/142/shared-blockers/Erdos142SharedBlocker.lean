import Erdos142ShortTriples

/-! Multiplicity of a missing extension among disjoint progressions in actual AP-free sets. -/
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace SharedBlocker

/-- The t occupied points immediately after a hole x, in direction d. -/
def arm (t x d : ℕ) : Finset ℕ := (Icc 1 t).image (fun i => x+i*d)

/-- A set with disjoint arms sharing an unoccupied point. -/
structure Fan (k t L x : ℕ) (S D : Finset ℕ) : Prop where
  free : (S : Set ℕ).IsAPOfLengthFree k
  missing : x ∉ S
  steps : D ⊆ Icc 1 L
  occupied : ∀ d ∈ D, arm t x d ⊆ S
  disjoint : (D : Set ℕ).PairwiseDisjoint (arm t x)

/-- Pulling back the first occupied layer bounds the number of directions. -/
theorem upper {k t L x : ℕ} {S D : Finset ℕ} (hk : 1 < k) (ht : 1 ≤ t)
    (H : Fan k t L x S D) : D.card ≤ r k L := by
  apply card_le_r H.steps ((apFree_iff hk).mpr ?_)
  rintro ⟨a,d,hd,hterms⟩
  apply (apFree_iff hk).mp H.free
  refine ⟨x+a,d,hd,fun i hi => ?_⟩
  have hh := H.occupied (a+i*d) (hterms i hi)
    (mem_image.mpr ⟨1,mem_Icc.mpr ⟨by decide,ht⟩,rfl⟩)
  change x+a+i*d ∈ S
  simpa only [one_mul,Nat.add_assoc] using hh

private def base (t n : ℕ) := (t+1)^2*n
private def wideSet (t n x : ℕ) (B : Finset ℕ) :=
  (Icc 1 t).biUnion (fun i => B.image (fun b => x+i*(base t n+b)))

private theorem gap {t n i h b c : ℕ} (_hn : 1 ≤ n) (hi : i ≤ t) (hih : i < h)
    (hb : b ≤ n) :
    i*(base t n+b) + (base t n-t*n) ≤ h*(base t n+c) := by
  have hM : t*n ≤ base t n := by
    unfold base
    exact Nat.mul_le_mul_right n (by nlinarith [sq_nonneg (t:ℤ)])
  have he := Nat.sub_add_cancel hM
  have h1 := Nat.mul_le_mul hi hb
  have h2 := Nat.mul_le_mul_right (base t n) (show i+1 ≤ h by omega)
  rw [Nat.add_mul,one_mul] at h2
  rw [Nat.mul_add,Nat.mul_add]
  omega

private theorem wide_free {k t n x : ℕ} (ht : 1 ≤ t) (htk : t < k) (hn : 1 ≤ n)
    {B : Finset ℕ} (hB : B ⊆ Icc 1 n) (hf : (B : Set ℕ).IsAPOfLengthFree k) :
    ((wideSet t n x B : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  have hk : 1 < k := by omega
  apply (apFree_iff hk).mpr
  rintro ⟨a,q,hq,hap⟩
  have reps (j : Fin k) : ∃ i ∈ Icc 1 t, ∃ b ∈ B, x+i*(base t n+b)=a+j.val*q := by
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp (hap j.val j.isLt)
    obtain ⟨b,hB,he⟩ := mem_image.mp hb
    exact ⟨i,hi,b,hB,he⟩
  choose idx hidx val hval he using reps
  have hi j := mem_Icc.mp (hidx j)
  have hv j := mem_Icc.mp (hB (hval j))
  let z : Fin k := ⟨0,by omega⟩
  let e : Fin k := ⟨t,htk⟩
  have h0 : x+idx z*(base t n+val z)=a := by simpa [z] using he z
  have ht' : x+idx e*(base t n+val e)=a+t*q := he e
  have hlo : x+base t n ≤ a := by
    have H := Nat.mul_le_mul (hi z).1 (show base t n ≤ base t n+val z by omega)
    simp only [one_mul] at H; omega
  have hhi := Nat.mul_le_mul (hi e).2 (Nat.add_le_add_left (hv e).2 (base t n))
  have hsmall : q < base t n-t*n := by
    by_contra! hh
    have hM : t*n ≤ base t n := by
      unfold base
      exact Nat.mul_le_mul_right n (by nlinarith [sq_nonneg (t:ℤ)])
    have hprod := Nat.mul_le_mul_left t hh
    have hcancel := Nat.sub_add_cancel hM
    have heq := congrArg (t*·) hcancel
    simp only [Nat.mul_add] at heq
    rw [Nat.mul_add t] at hhi
    have hstrict : t*(t*n)+t*n < base t n := by
      unfold base
      nlinarith only [show 0<n by omega, Nat.zero_le (t*n)]
    omega
  have adjacent (j : ℕ) (hj : j+1<k) :
      idx ⟨j,by omega⟩ = idx ⟨j+1,hj⟩ := by
    let u : Fin k := ⟨j,by omega⟩
    let v : Fin k := ⟨j+1,hj⟩
    change idx u = idx v
    have hu : x+idx u*(base t n+val u)=a+j*q := he u
    have hv' : x+idx v*(base t n+val v)=a+(j+1)*q := he v
    rw [Nat.add_mul,one_mul] at hv'
    rcases lt_trichotomy (idx u) (idx v) with h|h|h
    · have H := gap (c:=val v) hn (hi u).2 h (hv u).2
      omega
    · exact h
    · have H := gap (c:=val u) hn (hi v).2 h (hv v).2
      omega
  have fixed (j : ℕ) (hj : j<k) : idx ⟨j,hj⟩ = idx z := by
    induction j with
    | zero => rfl
    | succ j ih => exact (adjacent j hj).symm.trans (ih (by omega))
  let o : Fin k := ⟨1,hk⟩
  have ho := he o
  rw [fixed 1 hk] at ho
  change x+idx z*(base t n+val o)=a+1*q at ho
  rw [one_mul] at ho
  have hvlt : val z < val o := by
    by_contra! h
    have := Nat.mul_le_mul_left (idx z) (Nat.add_le_add_left h (base t n))
    omega
  let d := val o-val z
  have hd : 0 < d := by dsimp [d]; omega
  have heqd : idx z*d=q := by
    have hh : val o=val z+d := by dsimp [d]; omega
    rw [hh,←Nat.add_assoc,Nat.mul_add] at ho
    omega
  apply (apFree_iff hk).mp hf
  refine ⟨val z,d,hd,fun i hib => ?_⟩
  let u : Fin k := ⟨i,hib⟩
  have Hu : x+idx z*(base t n+val u)=a+i*q := by simpa only [u,fixed] using he u
  have eq : idx z*(base t n+val u) = idx z*(base t n+(val z+i*d)) := by
    have hcalc : idx z*(base t n+(val z+i*d)) = idx z*(base t n+val z) + i*(idx z*d) := by ring
    rw [hcalc,heqd]
    omega
  have eq' := Nat.eq_of_mul_eq_mul_left (hi z).1 eq
  have hu' : val u=val z+i*d := by omega
  change val z+i*d ∈ B
  simpa only [←hu'] using hval u

/-- For any k-free B in [1,n], the separated dilates pack |B| directions at a single hole. -/
theorem construct {k t n : ℕ} (ht : 1 ≤ t) (htk : t<k) (hn : 1 ≤ n) (x : ℕ)
    {B : Finset ℕ} (hB : B ⊆ Icc 1 n) (hf : (B : Set ℕ).IsAPOfLengthFree k) :
    ∃ S D : Finset ℕ, Fan k t (((t+1)^2+1)*n) x S D ∧ D.card=B.card ∧
      S ⊆ Icc (x+1) (x+t*(((t+1)^2+1)*n)) := by
  let D := B.image (fun b => base t n+b)
  let S := wideSet t n x B
  have hcap : ((t+1)^2+1)*n = base t n+n := by unfold base; ring
  have contain : S ⊆ Icc (x+1) (x+t*(((t+1)^2+1)*n)) := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp (hB hb)
    have H := Nat.mul_le_mul hi2 (Nat.add_le_add_left hb2 (base t n))
    exact mem_Icc.mpr ⟨by nlinarith [Nat.mul_le_mul hi1 (show 1 ≤ base t n+b by omega)],by rw [hcap]; omega⟩
  refine ⟨S,D,⟨wide_free ht htk hn hB hf,fun hx => by have := (mem_Icc.mp (contain hx)).1; omega,?_,?_,?_⟩,
    card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),contain⟩
  · intro d hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp (hB hb)
    rw [hcap]; exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro d hd y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨b,hb,rfl⟩⟩
  · intro d hd d' hd' hne
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd'
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨i,hi,he⟩ := mem_image.mp hy
    obtain ⟨h,hh,he'⟩ := mem_image.mp hy'
    have hgap : 0 < base t n-t*n := by
      unfold base; apply Nat.sub_pos_of_lt
      exact Nat.mul_lt_mul_of_pos_right (by nlinarith only [Nat.zero_le (t*t)]) (by omega)
    rcases lt_trichotomy i h with hlt|rfl|hlt
    · have H := gap (c:=c) hn (mem_Icc.mp hi).2 hlt (mem_Icc.mp (hB hb)).2
      omega
    · have e := Nat.eq_of_mul_eq_mul_left (mem_Icc.mp hi).1 (Nat.add_left_cancel (he.trans he'.symm))
      exact hne e
    · have H := gap (c:=b) hn (mem_Icc.mp hh).2 hlt (mem_Icc.mp (hB hc)).2
      omega

end SharedBlocker
