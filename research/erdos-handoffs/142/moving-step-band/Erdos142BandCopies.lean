import Erdos142StepPattern

/-! Many disjoint copies at a common additive step band. -/
open Finset Erdos142 ShortTriples SharedBlocker BlockerDistribution BlockerChoices
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace StepBands

theorem encode_bound {B J h c g b w M : ℕ} (hc : c≤M) (hg : g≤w) (hb : b≤J) :
    encode B J h c g b ≤ (B+2*B*J)*M + (2*B*h)*J+w := by
  have low := Nat.mul_le_mul_left B (Nat.mod_le c h)
  have hi := Nat.mul_le_mul_left (2*B*J) (Nat.mul_div_le c h)
  have mid := Nat.mul_le_mul_left (2*B*h) hb
  have top := Nat.mul_le_mul_left (B+2*B*J) hc
  unfold encode
  nlinarith only [low,hi,mid,top,hg]

theorem band_copies {a n B J h t w M L N : ℕ} {A C : Finset ℕ}
    (hA : A⊆range n) (hAf : ThreeAPFree (A:Set ℕ))
    (hC : C⊆Icc 1 M) (hCf : (C:Set ℕ).IsAPOfLengthFree (a+4))
    (hh : 0<h) (hw : ∀ g∈sites a n A,g≤w) (hB : 2*w<B) (hJ : 2*lengthIndex a<J)
    (hleft : (a+4)*L+1≤t) (hright : t+(B+2*B*J)*M+(2*B*h)*J+w≤N-(a+4)*L)
    (hL : 2*B*h+((radix a n)^2+radix a n*n)≤L) :
    ∃ (S : Finset ℕ) (s d : Index → ℕ), let P := C ×ˢ (A ×ˢ A)
      Pack (a+4) N L P S s d ∧ S.card≤2*(a+4)*P.card ∧
      (∀ i∈P, 2*B*h≤d i ∧ d i≤2*B*h+((radix a n)^2+radix a n*n)) ∧
      ∀ f, Legal (a+4) N P S s d f → ∀ T,
        P.card ≤ (heavy P f T).card+C.card*(2*A.card)*T := by
  classical
  let F := pattern a n A
  let S := C.biUnion (fun c => F.image (fun g => t+encode B J h c g.1 g.2))
  let s (i : Index) := vertex a n B J h t i.1 (a+1) i.2
  let d (i : Index) := 2*B*h+step a n i.2
  have ok (p) (hp : p∈F) : p.1∈sites a n A ∧ 2*p.1<B ∧ 2*p.2<J := by
    have h := pattern_bounds hp; have := hw _ h.1; exact ⟨h.1,by omega,by omega⟩
  have filled {c p b} (hc : c∈C) (hp : p∈A ×ˢ A) (hb : b≤lengthIndex a)
      (h₁ : b≠a) (h₂ : b≠a+4) : vertex a n B J h t c b p∈S :=
    mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨_,pattern_mem hb ⟨h₁,h₂⟩ hp,rfl⟩⟩
  have stepB (i : Index) (hi : i∈C ×ˢ (A ×ˢ A)) :
      0<step a n i.2 ∧ step a n i.2≤(radix a n)^2+radix a n*n := by
    obtain ⟨u,v⟩ := mem_product.mp (mem_product.mp hi).2
    exact step_bounds ⟨(mem_range.mp (hA u)).le,(mem_range.mp (hA v)).le⟩
  refine ⟨S,s,d,⟨?_,encode_free (by omega) hh hCf (BlockerChoices.free hA hAf) ok
    (pattern_unique hA),?_,?_,?_⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,hi⟩ := mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have f := pattern_bounds hp
    have eb := encode_bound (B:=B) (h:=h) (mem_Icc.mp (hC hc)).2 (hw _ f.1)
      (show p.2≤J by omega)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i hi
    have h := stepB i hi
    dsimp [d]; omega
  · intro i hi x hx
    obtain ⟨hc,hp⟩ := mem_product.mp hi
    obtain ⟨b,lo,up,rfl,_⟩ := tiles_decode hA hp hx
    exact filled hc hp (by unfold lengthIndex; omega) (by omega) (by omega)
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hc,hp⟩ := mem_product.mp hi
    obtain ⟨hc',hq⟩ := mem_product.mp hj
    obtain ⟨b,bl,bu,eb,gb⟩ := tiles_decode hA hp hxi
    obtain ⟨e,el,eu,ee,ge⟩ := tiles_decode hA hq hxj
    have bound₁ := hw _ (occupied_tiles hA hp gb)
    have bound₂ := hw _ (occupied_tiles hA hq ge)
    have eq := encode_injective hh (by omega : 2*site a n b i.2<B)
      (by omega : 2*site a n e j.2<B)
      (show 2*b<J by unfold lengthIndex at hJ; omega)
      (show 2*e<J by unfold lengthIndex at hJ; omega) (Nat.add_left_cancel (eb.symm.trans ee))
    have hne : i.2≠j.2 := fun he => ne (Prod.ext eq.1 he)
    exact disjoint_left.mp (disjoint_tiles hA hp hq hne) gb (eq.2.1 ▸ ge)
  · have sizeF : F.card ≤ (labels a).card*(A ×ˢ A).card := by
      apply card_biUnion_le.trans
      exact (sum_le_sum (fun b (_ : b∈labels a) => card_image_le (s:=A ×ˢ A)
        (f:=fun p => (site a n b p,b)))).trans (by simp)
    have lab : (labels a).card≤2*(a+4) := by
      have hr := card_le_card (filter_subset _ (range (lengthIndex a+1)) : labels a ⊆ _)
      exact hr.trans (by rw [card_range]; unfold lengthIndex; omega)
    have cap : S.card≤C.card*F.card := card_biUnion_le.trans ((sum_le_sum
      (fun c (_ : c∈C) => card_image_le (s:=F) (f:=fun p => t+encode B J h c p.1 p.2))).trans (by simp))
    have hb := Nat.mul_le_mul_left C.card (sizeF.trans (Nat.mul_le_mul_right _ lab))
    rw [card_product C]; exact cap.trans (hb.trans_eq (by ac_rfl))
  · intro i hi
    have := stepB i hi; dsimp [d]; omega
  · intro f hf T
    let H := A.image (fun u => (leftHole a n u,a)) ∪ A.image (fun v => (rightHole a n v,a+4))
    let allH := (C ×ˢ H).image (fun p : Index => t+encode B J h p.1 p.2.1 p.2.2)
    have hc : H.card ≤ 2*A.card := (card_union_le ..).trans (by
      have := card_image_le (s:=A) (f:=fun u => (leftHole a n u,a))
      have := card_image_le (s:=A) (f:=fun v => (rightHole a n v,a+4)); omega)
    have into (i : Index) (hi : i∈C ×ˢ (A ×ˢ A)) : f i∈allH := by
      obtain ⟨hc,hp⟩ := mem_product.mp hi
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      have he := shifted_choices hA hp (fun _ => filled hc hp) (hf i hi).2.1 (hf i hi).2.2
      rcases he with he|he
      · exact mem_image.mpr ⟨(i.1,leftHole a n i.2.1,a),mem_product.mpr ⟨hc,mem_union_left _
          (mem_image.mpr ⟨_,hu,rfl⟩)⟩,he.symm⟩
      · exact mem_image.mpr ⟨(i.1,rightHole a n i.2.2,a+4),mem_product.mpr ⟨hc,mem_union_right _
          (mem_image.mpr ⟨_,hv,rfl⟩)⟩,he.symm⟩
    have cap : allH.card≤C.card*(2*A.card) := card_image_le.trans
      ((card_product ..).le.trans (Nat.mul_le_mul_left _ hc))
    exact (light_capacity _ f allH T into).trans (Nat.add_le_add_left (Nat.mul_le_mul_right T cap) _)

end StepBands
