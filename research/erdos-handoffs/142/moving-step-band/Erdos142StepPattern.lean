import Erdos142StepDigits

/-! Shear the layered two-hole pattern while preserving all eligible extensions. -/
open Finset Erdos142 ShortTriples SharedBlocker BlockerDistribution BlockerChoices
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace StepBands

def pattern (a n : ℕ) (A : Finset ℕ) : Finset (ℕ×ℕ) :=
  (labels a).biUnion fun b => (A ×ˢ A).image (fun p => (site a n b p,b))

theorem pattern_mem {a n b : ℕ} {A : Finset ℕ} {p : ℕ×ℕ}
    (hb : b≤lengthIndex a) (good : b≠a ∧ b≠a+4) (hp : p∈A ×ˢ A) :
    (site a n b p,b)∈pattern a n A :=
  mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_range.mpr (by omega),good⟩,mem_image.mpr ⟨p,hp,rfl⟩⟩

private theorem digit_bounds {a n b v : ℕ} (hb : b≤lengthIndex a) (hv : v≤n) :
    b*v+a*(n-v)<radix a n ∧ (lengthIndex a-b)*v+a*(n-v)<radix a n := by
  have h1 := Nat.mul_le_mul hb hv
  have h2 := Nat.mul_le_mul (Nat.sub_le (lengthIndex a) b) hv
  have h3 := Nat.mul_le_mul_left a (Nat.sub_le n v)
  unfold radix lengthIndex at *; constructor <;> nlinarith only [h1,h2,h3]

/-- The stored label of each finite site is unique, including erased labels. -/
theorem site_label {a n b e : ℕ} {p q : ℕ×ℕ}
    (hb : b≤lengthIndex a) (he : e≤lengthIndex a)
    (hp : p.1≤n ∧ p.2≤n) (hq : q.1≤n ∧ q.2≤n)
    (eq : site a n b p=site a n e q) : b=e := by
  let V := radix a n
  let y (b v : ℕ) := b*v+a*(n-v)
  let z (b u : ℕ) := (lengthIndex a-b)*u+a*(n-u)
  change 1+(z b p.1+V*(y b p.2+V*b))=1+(z e q.1+V*(y e q.2+V*e)) at eq
  have h := split_digits (digit_bounds hb hp.1).2 (digit_bounds he hq.1).2 (Nat.add_left_cancel eq)
  exact (split_digits (digit_bounds hb hp.2).1 (digit_bounds he hq.2).1 h.2).2

private theorem pb {n : ℕ} {A : Finset ℕ} (hA : A⊆range n) {p : ℕ×ℕ} (hp : p∈A ×ˢ A) :
    p.1≤n ∧ p.2≤n :=
  ⟨(mem_range.mp (hA (mem_product.mp hp).1)).le,(mem_range.mp (hA (mem_product.mp hp).2)).le⟩

theorem pattern_unique {a n : ℕ} {A : Finset ℕ} (hA : A⊆range n) :
    ∀ p∈pattern a n A, ∀ q∈pattern a n A, p.1=q.1 → p.2=q.2 := by
  intro p hp q hq
  obtain ⟨b,hb,hi⟩ := mem_biUnion.mp hp
  obtain ⟨e,he,hj⟩ := mem_biUnion.mp hq
  obtain ⟨i,hpi,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hpj,rfl⟩ := mem_image.mp hj
  exact site_label (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1))
    (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp he).1)) (pb hA hpi) (pb hA hpj)

theorem pattern_bounds {a n : ℕ} {A : Finset ℕ} {p : ℕ×ℕ} (hp : p∈pattern a n A) :
    p.1∈sites a n A ∧ p.2≤lengthIndex a := by
  obtain ⟨b,hb,h⟩ := mem_biUnion.mp hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨i,hi,rfl⟩⟩,
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)⟩

def vertex (a n B J h t c b : ℕ) (p : ℕ×ℕ) := t+encode B J h c (site a n b p) b

theorem vertex_line {a n B J h t c b : ℕ} {A : Finset ℕ} {p : ℕ×ℕ}
    (hA : A⊆range n) (hp : p∈A ×ˢ A) (hb : b≤lengthIndex a) :
    vertex a n B J h t c b p=vertex a n B J h t c 0 p+b*(2*B*h+step a n p) := by
  unfold vertex
  rw [encode_formula B J h c (site a n b p) b,encode_formula B J h c (site a n 0 p) 0,
    site_formula hb (pb hA hp)]
  ring

theorem tiles_decode {a n B J h t c x : ℕ} {A : Finset ℕ} {p : ℕ×ℕ}
    (hA : A⊆range n) (hp : p∈A ×ˢ A)
    (hx : x∈triple (vertex a n B J h t c (a+1) p) (2*B*h+step a n p)) :
    ∃ b, a+1≤b ∧ b≤a+3 ∧ x=vertex a n B J h t c b p ∧
      site a n b p∈triple (site a n (a+1) p) (step a n p) := by
  have line (b : ℕ) (hb : b≤a+3) := vertex_line (B:=B) (J:=J) (h:=h) (t:=t) (c:=c)
    hA hp (show b≤lengthIndex a by unfold lengthIndex; omega)
  have base (b : ℕ) (hb : b≤a+3) := site_formula (a:=a) (n:=n) (p:=p) (h:=b)
    (show b≤lengthIndex a by unfold lengthIndex; omega) (pb hA hp)
  simp only [triple,mem_insert,mem_singleton] at hx ⊢
  rcases hx with hx|hx|hx
  · exact ⟨a+1,le_rfl,by omega,hx,Or.inl rfl⟩
  · refine ⟨a+2,by omega,by omega,?_,Or.inr (Or.inl ?_)⟩
    · rw [hx,line (a+1) (by omega),line (a+2) (by omega)]; ring
    · rw [base (a+2) (by omega),base (a+1) (by omega)]; ring
  · refine ⟨a+3,by omega,le_rfl,?_,Or.inr (Or.inr ?_)⟩
    · rw [hx,line (a+1) (by omega),line (a+3) (by omega)]; ring
    · rw [base (a+3) (by omega),base (a+1) (by omega)]; ring

theorem shifted_choices {a n B J h t c x : ℕ} {S A : Finset ℕ} {p : ℕ×ℕ}
    (hA : A⊆range n) (hp : p∈A ×ˢ A)
    (filled : ∀ b≤lengthIndex a, b≠a → b≠a+4 → vertex a n B J h t c b p ∈ S)
    (miss : x∉S) (legal : CanBlock (a+4) x
      (vertex a n B J h t c (a+1) p,2*B*h+step a n p)) :
    x=t+encode B J h c (leftHole a n p.1) a ∨
    x=t+encode B J h c (rightHole a n p.2) (a+4) := by
  obtain ⟨z,u,i,hu,hi,hs,hx⟩ := legal
  let D := 2*B*h+step a n p
  let b := a+1-u+i
  have hb : b≤lengthIndex a := by dsimp [b,lengthIndex]; omega
  have vline := vertex_line (B:=B) (J:=J) (h:=h) (t:=t) (c:=c) hA hp hb
  have hs' := vertex_line (B:=B) (J:=J) (h:=h) (t:=t) (c:=c) hA hp
    (show a+1≤lengthIndex a by unfold lengthIndex; omega)
  change vertex a n B J h t c (a+1) p=z+u*D at hs
  change x=z+i*D at hx
  have rel : b+u=a+1+i := by dsimp [b]; omega
  have br := congrArg (·*D) rel
  change (b+u)*D=(a+1+i)*D at br
  rw [Nat.add_mul b u,Nat.add_mul (a+1) i] at br
  change _=_+b*D at vline
  change _=_+(a+1)*D at hs'
  have eq : x=vertex a n B J h t c b p := by omega
  have either : b=a ∨ b=a+4 := by
    by_contra! hn; exact miss (eq ▸ filled b hb hn.1 hn.2)
  rcases either with e|e
  · left; rw [eq,e]; unfold vertex
    have ep : site a n a p=leftHole a n p.1 := by
      change 1+(_+radix a n*((a*p.2+a*(n-p.2))+radix a n*a))=_
      have pb' := (pb hA hp).2
      have v : a*p.2+a*(n-p.2)=a*n := by rw [←Nat.mul_add,Nat.add_sub_of_le pb']
      change 1+(_+radix a n*((a*p.2+a*(n-p.2))+radix a n*a))=
        1+(_+radix a n*((a*0+a*(n-0))+radix a n*a))
      rw [v]; simp
    rw [ep]
  · right; rw [eq,e]; unfold vertex
    have ep : site a n (a+4) p=rightHole a n p.2 := by
      have pbound := (pb hA hp).1
      have u : lengthIndex a-(a+4)=a := by unfold lengthIndex; omega
      change 1+(((lengthIndex a-(a+4))*p.1+a*(n-p.1))+_)=
        1+(((lengthIndex a-(a+4))*0+a*(n-0))+_)
      rw [u,←Nat.mul_add,Nat.add_sub_of_le pbound]; simp
    rw [ep]

end StepBands
