import Erdos142CoveredTailH2

/-! Separate the digits of a center and a labelled finite pattern while shifting
    every distinguished step by the same freely chosen large amount. -/
open Finset Erdos142 ShortTriples SharedBlocker BlockerDistribution BlockerChoices
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace StepBands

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

/-- A sequence of k points in a k-free set satisfying all midpoint equations is constant. -/
theorem rigid {k : ℕ} (hk : 1<k) {S : Finset ℕ} (hf : (S:Set ℕ).IsAPOfLengthFree k)
    (u : Fin k → ℕ) (hu : ∀ j, u j∈S)
    (mid : ∀ i (hi : i+2<k), u ⟨i,by omega⟩+u ⟨i+2,hi⟩ =
      u ⟨i+1,by omega⟩+u ⟨i+1,by omega⟩) :
    ∀ j, u j=u ⟨0,by omega⟩ := by
  let z : Fin k := ⟨0,by omega⟩
  let o : Fin k := ⟨1,by omega⟩
  let d : ℤ := (u o:ℤ)-u z
  have line (j : ℕ) (hj : j<k) : (u ⟨j,hj⟩:ℤ) = u z+(j:ℤ)*d := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [z]
      | succ j =>
        cases j with
        | zero => simp [d,o]
        | succ j =>
          have h1 := ih j (by omega) (by omega)
          have h2 := ih (j+1) (by omega) (by omega)
          have he : (u ⟨j,by omega⟩:ℤ)+u ⟨j+2,hj⟩ =
              u ⟨j+1,by omega⟩+u ⟨j+1,by omega⟩ := by exact_mod_cast mid j hj
          push_cast at h2 ⊢
          linarith
  have hd := no_line hk hf u hu d fun j => line j.val j.isLt
  intro j; simpa [hd,z] using line j.val j.isLt

def encode (B J h c g b : ℕ) := g+B*(c%h+2*h*(b+J*(c/h)))

theorem encode_formula (B J h c g b : ℕ) :
    encode B J h c g b=encode B J h c 0 0+g+(2*B*h)*b := by
  unfold encode; ring

private theorem decode_sum {B J h c₁ c₂ c₃ c₄ g₁ g₂ g₃ g₄ b₁ b₂ b₃ b₄ : ℕ}
    (hh : 0<h) (hg : g₁+g₂<B) (hg' : g₃+g₄<B) (hb : b₁+b₂<J) (hb' : b₃+b₄<J)
    (he : encode B J h c₁ g₁ b₁+encode B J h c₂ g₂ b₂ =
      encode B J h c₃ g₃ b₃+encode B J h c₄ g₄ b₄) :
    g₁+g₂=g₃+g₄ ∧ c₁+c₂=c₃+c₄ := by
  unfold encode at he
  have eq := split_digits hg hg' (show g₁+g₂+B*((c₁%h+2*h*(b₁+J*(c₁/h)))+
    (c₂%h+2*h*(b₂+J*(c₂/h))))=g₃+g₄+B*((c₃%h+2*h*(b₃+J*(c₃/h)))+
    (c₄%h+2*h*(b₄+J*(c₄/h)))) by nlinarith only [he])
  have d (x : ℕ) := Nat.mod_lt x hh
  have eq' := split_digits (V:=2*h) (show c₁%h+c₂%h<2*h by have := d c₁; have := d c₂; omega)
    (show c₃%h+c₄%h<2*h by have := d c₃; have := d c₄; omega)
    (show c₁%h+c₂%h+2*h*((b₁+J*(c₁/h))+(b₂+J*(c₂/h))) =
      c₃%h+c₄%h+2*h*((b₃+J*(c₃/h))+(b₄+J*(c₄/h))) by nlinarith only [eq.2])
  have eq'' := split_digits hb hb' (show b₁+b₂+J*(c₁/h+c₂/h)=b₃+b₄+J*(c₃/h+c₄/h)
    by nlinarith only [eq'.2])
  exact ⟨eq.1,by nlinarith only [Nat.mod_add_div c₁ h,Nat.mod_add_div c₂ h,
    Nat.mod_add_div c₃ h,Nat.mod_add_div c₄ h,eq'.1,congrArg (h*·) eq''.2]⟩

theorem encode_injective {B J h c c' g g' b b' : ℕ} (hh : 0<h)
    (hg : 2*g<B) (hg' : 2*g'<B) (hb : 2*b<J) (hb' : 2*b'<J)
    (eq : encode B J h c g b=encode B J h c' g' b') : c=c' ∧ g=g' ∧ b=b' := by
  have e := decode_sum hh (by omega : g+g<B) (by omega : g'+g'<B)
    (by omega : b+b<J) (by omega : b'+b'<J) (congrArg₂ (·+·) eq eq)
  have ec : c=c' := by omega
  have eg : g=g' := by omega
  subst c'; subst g'
  rw [encode_formula B J h c g b,encode_formula B J h c g b'] at eq
  have pos : 0<2*B*h := Nat.mul_pos (by omega) hh
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)⟩

theorem encode_free {k B J h t : ℕ} {C G : Finset ℕ} {F : Finset (ℕ×ℕ)}
    (hk : 1<k) (hh : 0<h) (hC : (C:Set ℕ).IsAPOfLengthFree k)
    (hG : (G:Set ℕ).IsAPOfLengthFree k)
    (ok : ∀ p∈F, p.1∈G ∧ 2*p.1<B ∧ 2*p.2<J)
    (unique : ∀ p∈F, ∀ q∈F, p.1=q.1 → p.2=q.2) :
    ((C.biUnion (fun c => F.image (fun p => t+encode B J h c p.1 p.2)):Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
  apply (apFree_iff hk).mpr
  rintro ⟨z,d,hd,ha⟩
  have rep (i : Fin k) : ∃ c ∈ C, ∃ p ∈ F, t+encode B J h c p.1 p.2=z+i.val*d := by
    obtain ⟨c,hc,hp⟩ := mem_biUnion.mp (ha i.val i.isLt)
    obtain ⟨p,hp,he⟩ := mem_image.mp hp
    exact ⟨c,hc,p,hp,he⟩
  choose c hc p hp he using rep
  have mid (i : ℕ) (hi : i+2<k) :
      (p ⟨i,by omega⟩).1+(p ⟨i+2,hi⟩).1=(p ⟨i+1,by omega⟩).1+(p ⟨i+1,by omega⟩).1 ∧
      c ⟨i,by omega⟩+c ⟨i+2,hi⟩=c ⟨i+1,by omega⟩+c ⟨i+1,by omega⟩ := by
    let a : Fin k := ⟨i,by omega⟩
    let b : Fin k := ⟨i+1,by omega⟩
    let e : Fin k := ⟨i+2,hi⟩
    have u := ok _ (hp a); have v := ok _ (hp b); have w := ok _ (hp e)
    have ea := he a; have eb := he b; have ee := he e
    have decoded := decode_sum hh (show (p a).1+(p e).1<B by omega)
      (show (p b).1+(p b).1<B by omega) (show (p a).2+(p e).2<J by omega)
      (show (p b).2+(p b).2<J by omega)
      (show encode B J h (c a) (p a).1 (p a).2+encode B J h (c e) (p e).1 (p e).2 =
          encode B J h (c b) (p b).1 (p b).2+encode B J h (c b) (p b).1 (p b).2 by
        change t+_=z+i*d at ea
        change t+_=z+(i+1)*d at eb
        change t+_=z+(i+2)*d at ee
        nlinarith only [ea,eb,ee])
    exact decoded
  have Cfix := rigid hk hC c hc fun i hi => (mid i hi).2
  have Gfix := rigid hk hG (fun i => (p i).1) (fun i => (ok _ (hp i)).1) fun i hi => (mid i hi).1
  let z0 : Fin k := ⟨0,by omega⟩
  let z1 : Fin k := ⟨1,by omega⟩
  have fixp : p z1=p z0 := Prod.ext (Gfix z1) (unique _ (hp z1) _ (hp z0) (Gfix z1))
  have h1 := he z1
  rw [show c z1=c z0 from Cfix z1,fixp] at h1
  have h0 := he z0
  change t+_=z+0*d at h0
  change t+_=z+1*d at h1
  omega

end StepBands
