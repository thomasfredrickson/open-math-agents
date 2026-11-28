import Erdos142BlockerDistribution

/-! Carry-free replication preserves progression-freeness and the two-hole support. -/
open Finset Erdos142 ShortTriples SharedBlocker
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace BlockerDistribution

/-- The lower digits and the coarse set are independently k-AP-free. The lower
    digit bound makes the midpoint identities valid in each coordinate. -/
theorem replicate_free {k B w t : ℕ} {C G : Finset ℕ} (hk : 1<k) (hw : 2*w<B)
    (hg : ∀ g∈G, g≤w) (hC : (C:Set ℕ).IsAPOfLengthFree k)
    (hG : (G:Set ℕ).IsAPOfLengthFree k) :
    ((C.biUnion (fun b => G.image (fun g => t+B*b+g)) : Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
  apply (apFree_iff hk).mpr
  rintro ⟨z,d,hd,ha⟩
  have rep (j : Fin k) : ∃ c ∈ C, ∃ g ∈ G, t+B*c+g=z+j.val*d := by
    obtain ⟨c,hc,h⟩ := mem_biUnion.mp (ha j.val j.isLt)
    obtain ⟨g,hg',he⟩ := mem_image.mp h
    exact ⟨c,hc,g,hg',he⟩
  choose c hc g hGmem eq using rep
  let zero : Fin k := ⟨0,by omega⟩
  let one : Fin k := ⟨1,by omega⟩
  have mono01 : c zero ≤ c one := by
    by_contra! h
    have hh := Nat.mul_le_mul_left B (show c one+1 ≤ c zero by omega)
    have e0 := eq zero
    have e1 := eq one
    have hb := hg _ (hGmem one)
    dsimp [one,zero] at e0 e1 hh hb ⊢
    rw [Nat.mul_add,Nat.mul_one] at hh
    simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at e0 e1
    omega
  let e := c one-c zero
  have line (j : ℕ) (hj : j<k) : c ⟨j,hj⟩=c zero+j*e := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [zero]
      | succ j =>
        cases j with
        | zero => simpa [e,one,zero] using (Nat.add_sub_of_le mono01).symm
        | succ j =>
          let u : Fin k := ⟨j,by omega⟩
          let v : Fin k := ⟨j+1,by omega⟩
          let l : Fin k := ⟨j+2,hj⟩
          have aa := eq u
          have bb := eq v
          have cc := eq l
          have mid : g u+g l+B*(c u+c l)=g v+g v+B*(c v+c v) := by
            dsimp [u,v,l] at aa bb cc ⊢
            simp only [Nat.add_mul,Nat.one_mul] at bb cc
            nlinarith only [aa,bb,cc]
          have coarse := (BlockerChoices.split_digits (V:=B)
            (show g u+g l<B by have := hg _ (hGmem u); have := hg _ (hGmem l); omega)
            (show g v+g v<B by have := hg _ (hGmem v); omega) mid).2
          have h1 := ih j (by omega) u.isLt
          have h2 := ih (j+1) (by omega) v.isLt
          dsimp [u,v,l] at coarse
          change c ⟨j+2,hj⟩=c zero+(j+2)*e
          simp only [h1,h2,Nat.add_mul,Nat.one_mul,Nat.two_mul] at coarse ⊢
          omega
  have en : e=0 := by
    by_contra hn
    exact (apFree_iff hk).mp hC ⟨c zero,e,by omega,fun j hj => (line j hj) ▸ hc ⟨j,hj⟩⟩
  apply (apFree_iff hk).mp hG
  refine ⟨g zero,d,hd,fun j hj => ?_⟩
  have h0 := eq zero
  have hj' := eq ⟨j,hj⟩
  have cj : c ⟨j,hj⟩=c zero := by simpa [en] using line j hj
  rw [cj] at hj'
  change t+B*c zero+g zero=z+0*d at h0
  change t+B*c zero+g ⟨j,hj⟩=z+j*d at hj'
  rw [show g zero+j*d=g ⟨j,hj⟩ by omega]
  exact hGmem _

/-- A window containing this triple cannot reach left of the translated copy.
    Hence every legal missing site decodes to one of its original two holes. -/
theorem translated_choices {a n t x : ℕ} {A S : Finset ℕ} (hA : A⊆range n)
    (hsub : ∀ y∈BlockerChoices.sites a n A, t+y∈S)
    {p : ℕ×ℕ} (hp : p∈A ×ˢ A) (hm : x∉S)
    (hc : CanBlock (a+4) x (t+BlockerChoices.site a n (a+1) p,BlockerChoices.step a n p)) :
    x=t+BlockerChoices.leftHole a n p.1 ∨ x=t+BlockerChoices.rightHole a n p.2 := by
  obtain ⟨b,u,i,hu,hi,hs,hx⟩ := hc
  let d := BlockerChoices.step a n p
  let s := BlockerChoices.site a n (a+1) p
  change t+s=b+u*d at hs
  change x=b+i*d at hx
  have bound := BlockerChoices.site_formula (a:=a) (n:=n) (h:=a+1) (p:=p)
    (by unfold BlockerChoices.lengthIndex; omega)
    ⟨(mem_range.mp (hA (mem_product.mp hp).1)).le,(mem_range.mp (hA (mem_product.mp hp).2)).le⟩
  have hle := Nat.mul_le_mul_right d (show u≤a+1 by omega)
  change s=_+(a+1)*d at bound
  have bt : t≤b := by omega
  have xt : t≤x := by omega
  have choices := (BlockerChoices.only_two_choices hA hp (x:=x-t)).mp
    ⟨fun h => hm (by simpa [Nat.add_sub_of_le xt] using hsub (x-t) h),
      b-t,u,i,hu,hi,(by change s=b-t+u*d; omega),(by change x-t=b-t+i*d; omega)⟩
  omega

end BlockerDistribution
