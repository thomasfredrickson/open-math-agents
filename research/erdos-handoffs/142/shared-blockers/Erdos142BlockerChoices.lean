import Erdos142BlockerThreshold

/-! All admissible missing extensions of disjoint triples can encode the edges
    of a complete bipartite graph, for every k = pad+4. -/
open Finset Erdos142 ShortTriples SharedBlocker
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace BlockerChoices

private def word (V i y z : ℕ) := z+V*(y+V*i)
theorem split_digits {V u v a b : ℕ} (ha : a<V) (hb : b<V)
    (h : a+V*u=b+V*v) : a=b ∧ u=v := by
  rcases lt_trichotomy u v with hlt|he|hlt
  · have hh := Nat.mul_le_mul_left V (show u+1≤v by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh; omega
  · simp only [he] at h; exact ⟨Nat.add_right_cancel h,he⟩
  · have hh := Nat.mul_le_mul_left V (show v+1≤u by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh; omega

private lemma decode {V i h y v z w : ℕ} (hy : y<V) (hv : v<V) (hz : z<V) (hw : w<V)
    (he : word V i y z=word V h v w) : i=h ∧ y=v ∧ z=w := by
  obtain ⟨ez,er⟩ := split_digits hz hw he
  obtain ⟨ey,ei⟩ := split_digits hy hv er
  exact ⟨ei,ey,ez⟩

def lengthIndex (pad : ℕ) := 2*pad+4
def radix (pad n : ℕ) := 2*((3*pad+4)*n)+n+2
private def yd (pad n h v : ℕ) := h*v+pad*(n-v)
private def zd (pad n h u : ℕ) := (lengthIndex pad-h)*u+pad*(n-u)
def site (pad n h : ℕ) (p : ℕ×ℕ) :=
  1+word (radix pad n) h (yd pad n h p.2) (zd pad n h p.1)
def step (pad n : ℕ) (p : ℕ×ℕ) := (radix pad n)^2+radix pad n*p.2-p.1
def leftHole (pad n u : ℕ) := site pad n pad (u,0)
def rightHole (pad n v : ℕ) := site pad n (pad+4) (0,v)
def labels (pad : ℕ) := (range (lengthIndex pad+1)).filter (fun h => h≠pad ∧ h≠pad+4)
def sites (pad n : ℕ) (A : Finset ℕ) :=
  (labels pad).biUnion (fun h => (A ×ˢ A).image (site pad n h))

private lemma pair_bound {n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n)
    {p : ℕ×ℕ} (hp : p∈A ×ˢ A) : p.1≤n ∧ p.2≤n :=
  ⟨(mem_range.mp (hA (mem_product.mp hp).1)).le,(mem_range.mp (hA (mem_product.mp hp).2)).le⟩

private lemma digits_bound {pad n h w : ℕ} (hh : h≤lengthIndex pad) (hw : w≤n) :
    yd pad n h w ≤ (3*pad+4)*n ∧ zd pad n h w ≤ (3*pad+4)*n := by
  have h1 := Nat.mul_le_mul hh hw
  have h2 := Nat.mul_le_mul (Nat.sub_le (lengthIndex pad) h) hw
  have h3 := Nat.mul_le_mul_left pad (Nat.sub_le n w)
  unfold yd zd lengthIndex at *
  constructor <;> nlinarith only [h1,h2,h3]

private lemma zd_aff {pad n h u : ℕ} (hh : h≤lengthIndex pad) (hu : u≤n) :
    (zd pad n h u : ℤ) = (pad:ℤ)*n + ((pad:ℤ)+4-h)*u := by
  unfold zd
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hh,Nat.cast_mul,Nat.cast_sub hu]
  unfold lengthIndex; push_cast; ring

private lemma yd_aff {pad n h v : ℕ} (hv : v≤n) :
    (yd pad n h v : ℤ) = (pad:ℤ)*n + ((h:ℤ)-pad)*v := by
  unfold yd; rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv]; ring

private lemma mid {a n i j k : ℕ} {p q r : ℕ×ℕ}
    (hi : i≤lengthIndex a) (hj : j≤lengthIndex a) (hk : k≤lengthIndex a)
    (hp : p.1≤n ∧ p.2≤n) (hq : q.1≤n ∧ q.2≤n) (hr : r.1≤n ∧ r.2≤n)
    (he : site a n i p+site a n k r=site a n j q+site a n j q) :
    i+k=j+j ∧ yd a n i p.2+yd a n k r.2=yd a n j q.2+yd a n j q.2 ∧
      zd a n i p.1+zd a n k r.1=zd a n j q.1+zd a n j q.1 := by
  have h1 := (digits_bound hi hp.2).1
  have h2 := (digits_bound hj hq.2).1
  have h3 := (digits_bound hk hr.2).1
  have h4 := (digits_bound hi hp.1).2
  have h5 := (digits_bound hj hq.1).2
  have h6 := (digits_bound hk hr.1).2
  apply decode (V:=radix a n) (by unfold radix; omega) (by unfold radix; omega)
    (by unfold radix; omega) (by unfold radix; omega)
  unfold site word at he; unfold word
  nlinarith only [he]

private lemma same_site {a n i j : ℕ} {p q : ℕ×ℕ}
    (hi : i≤lengthIndex a) (hj : j≤lengthIndex a)
    (hp : p.1≤n ∧ p.2≤n) (hq : q.1≤n ∧ q.2≤n) (he : site a n i p=site a n j q) :
    i=j ∧ yd a n i p.2=yd a n j q.2 ∧ zd a n i p.1=zd a n j q.1 := by
  have h1 := (digits_bound hi hp.1).2
  have h2 := (digits_bound hi hp.2).1
  have h3 := (digits_bound hj hq.1).2
  have h4 := (digits_bound hj hq.2).1
  apply decode (V:=radix a n) (by unfold radix; omega) (by unfold radix; omega)
    (by unfold radix; omega) (by unfold radix; omega)
  exact Nat.add_left_cancel he

/-- A progression of pad+4 labels in [0,2pad+4] missing pad and pad+4 is constant,
    including when the label progression runs in decreasing order. -/
theorem label_rigid (a : ℕ) (f : Fin (a+4) → ℕ) (hb : ∀ j, f j ∈ labels a)
    (hm : ∀ j (hj : j+2<a+4), f ⟨j,by omega⟩ + f ⟨j+2,hj⟩ =
        f ⟨j+1,by omega⟩ + f ⟨j+1,by omega⟩) :
    ∀ j, f j=f ⟨0,by omega⟩ := by
  let z : Fin (a+4) := ⟨0,by omega⟩
  let o : Fin (a+4) := ⟨1,by omega⟩
  let d : ℤ := (f o:ℤ)-f z
  have line (j : ℕ) (hj : j<a+4) : (f ⟨j,hj⟩:ℤ) = f z+(j:ℤ)*d := by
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
          have he : (f ⟨j,by omega⟩:ℤ) + f ⟨j+2,hj⟩ =
              f ⟨j+1,by omega⟩ + f ⟨j+1,by omega⟩ := by exact_mod_cast hm j hj
          push_cast at h2 ⊢
          linarith
  have bounds (j) : f j≤2*a+4 ∧ f j≠a ∧ f j≠a+4 := by
    obtain ⟨h,r⟩ := mem_filter.mp (hb j)
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp h),r⟩
  let last : Fin (a+4) := ⟨a+3,by omega⟩
  have tail : (f last:ℤ) = f z+((a:ℤ)+3)*d := by simpa [last] using line (a+3) (by omega)
  have bf := bounds last
  have bz := bounds z
  have small : -1 ≤ d ∧ d ≤ 1 := by
    constructor
    · by_contra! h
      have hh : d ≤ -2 := by omega
      have hr := mul_le_mul_of_nonneg_left hh (show 0 ≤ (a:ℤ)+3 by positivity)
      omega
    · by_contra! h
      have hh : 2 ≤ d := by omega
      have hr := mul_le_mul_of_nonneg_left hh (show 0 ≤ (a:ℤ)+3 by positivity)
      omega
  have zero : d=0 := by
    by_contra hz
    have walk (i : ℕ) (hi : i<a+4) := line i hi
    rcases (show d=1 ∨ d=(-1) by omega) with hd|hd
    · rw [hd,mul_one] at tail
      by_cases h : f z≤a
      · let j := a-f z
        have hj : j<a+4 := by dsimp [j]; omega
        have H := walk j hj
        have B := bounds ⟨j,hj⟩
        rw [hd,mul_one] at H; dsimp [j] at H B; omega
      · have H := walk 3 (by omega)
        have B := bounds ⟨3,by omega⟩
        rw [hd,mul_one] at H; omega
    · rw [hd,mul_neg_one] at tail
      by_cases h : a+4≤f z
      · let j := f z-(a+4)
        have hj : j<a+4 := by dsimp [j]; omega
        have H := walk j hj
        have B := bounds ⟨j,hj⟩
        rw [hd,mul_neg_one] at H; dsimp [j] at H B; omega
      · have H := walk 3 (by omega)
        have B := bounds ⟨3,by omega⟩
        rw [hd,mul_neg_one] at H; omega
  intro j
  simpa [zero,z] using line j.val j.isLt

theorem free {a n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n) (hf : ThreeAPFree (A : Set ℕ)) :
    ((sites a n A : Finset ℕ) : Set ℕ).IsAPOfLengthFree (a+4) := by
  apply (apFree_iff (by omega : 1<a+4)).mpr
  rintro ⟨b,d,hd,hap⟩
  have rep (u : Fin (a+4)) : ∃ i ∈ labels a, ∃ p ∈ A ×ˢ A, site a n i p=b+u.val*d := by
    obtain ⟨i,hi,hs⟩ := mem_biUnion.mp (hap u.val u.isLt)
    obtain ⟨p,hp,he⟩ := mem_image.mp hs
    exact ⟨i,hi,p,hp,he⟩
  choose f hF p hp he using rep
  have bound j : f j ≤ lengthIndex a := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (hF j)).1)
  have pb j := pair_bound hA (hp j)
  have mids (j) (hj : j+2<a+4) := mid (bound ⟨j,by omega⟩) (bound ⟨j+1,by omega⟩)
    (bound ⟨j+2,hj⟩) (pb ⟨j,by omega⟩) (pb ⟨j+1,by omega⟩) (pb ⟨j+2,hj⟩) (by
      rw [he,he,he]; simp only [Nat.add_mul]; omega)
  have eqs := label_rigid a f hF fun j hj => (mids j hj).1
  let z : Fin (a+4) := ⟨0,by omega⟩
  let o : Fin (a+4) := ⟨1,by omega⟩
  let t : Fin (a+4) := ⟨2,by omega⟩
  have hmid := (mids 0 (by omega)).2
  change yd a n (f z) (p z).2+yd a n (f t) (p t).2=yd a n (f o) (p o).2+yd a n (f o) (p o).2 ∧
    zd a n (f z) (p z).1+zd a n (f t) (p t).1=zd a n (f o) (p o).1+zd a n (f o) (p o).1 at hmid
  have et : f t=f z := eqs t
  have eo : f o=f z := eqs o
  rw [et,eo] at hmid
  have ky := congrArg (Nat.cast : ℕ → ℤ) hmid.1
  have kz := congrArg (Nat.cast : ℕ → ℤ) hmid.2
  push_cast only [Nat.cast_add] at ky kz
  simp only [yd_aff (pb _).2] at ky
  simp only [zd_aff (bound z) (pb _).1] at kz
  have bad := (mem_filter.mp (hF z)).2
  have ny : (f z:ℤ)-a ≠ 0 := by omega
  have nz : (a:ℤ)+4-f z ≠ 0 := by omega
  have sy : (p z).2+(p t).2=(p o).2+(p o).2 := by
    have H : ((f z:ℤ)-a)*((p z).2+(p t).2-(p o).2-(p o).2)=0 := by linarith only [ky]
    have := (mul_eq_zero.mp H).resolve_left ny
    omega
  have sz : (p z).1+(p t).1=(p o).1+(p o).1 := by
    have H : ((a:ℤ)+4-f z)*((p z).1+(p t).1-(p o).1-(p o).1)=0 := by linarith only [kz]
    have := (mul_eq_zero.mp H).resolve_left nz
    omega
  have f3 := threeAPFree_iff_eq_right.mp hf
  have py := f3 (mem_product.mp (hp z)).2 (mem_product.mp (hp o)).2 (mem_product.mp (hp t)).2 sy
  have px := f3 (mem_product.mp (hp z)).1 (mem_product.mp (hp o)).1 (mem_product.mp (hp t)).1 sz
  have sp : p z=p t := Prod.ext px py
  have e0 := he z
  rw [←et,sp,he] at e0
  simp [z,t] at e0
  omega

theorem step_bounds {a n : ℕ} {p : ℕ×ℕ} (hp : p.1≤n ∧ p.2≤n) :
    0 < step a n p ∧ step a n p ≤ (radix a n)^2+radix a n*n := by
  have hv : n < radix a n := by unfold radix; omega
  have hsq : radix a n ≤ (radix a n)^2 := by nlinarith [Nat.mul_le_mul_left (radix a n) (show 1≤radix a n by omega)]
  have h := Nat.mul_le_mul_left (radix a n) hp.2
  unfold step; omega

private theorem site_integer {a n h : ℕ} {p : ℕ×ℕ} (hh : h≤lengthIndex a) (hp : p.1≤n ∧ p.2≤n) :
    (site a n h p : ℤ) = 1 + ((a:ℤ)*n+((a:ℤ)+4-h)*p.1) +
      radix a n*((a:ℤ)*n+((h:ℤ)-a)*p.2+(radix a n:ℤ)*h) := by
  unfold site word
  push_cast
  rw [yd_aff hp.2,zd_aff hh hp.1]
  ring

theorem site_formula {a n h : ℕ} {p : ℕ×ℕ} (hh : h≤lengthIndex a) (hp : p.1≤n ∧ p.2≤n) :
    site a n h p=site a n 0 p+h*step a n p := by
  have hs := (step_bounds (a:=a) hp).1
  have hn : p.1 ≤ (radix a n)^2+radix a n*p.2 := by unfold step at hs; omega
  apply Nat.cast_injective (R:=ℤ)
  push_cast
  rw [site_integer hh hp,site_integer (Nat.zero_le _) hp]
  unfold step; rw [Nat.cast_sub hn]; push_cast; ring

private lemma endpoints_eq {a n : ℕ} {p : ℕ×ℕ} (hp : p.1≤n ∧ p.2≤n) :
    site a n a p = leftHole a n p.1 ∧ site a n (a+4) p = rightHole a n p.2 := by
  have H (u : ℕ) : u=a ∨ u=a+4 → u≤lengthIndex a := by unfold lengthIndex; omega
  constructor
  · apply Nat.cast_injective (R:=ℤ)
    unfold leftHole
    rw [site_integer (H _ (Or.inl rfl)) hp,site_integer (p:=(p.1,0)) (H _ (Or.inl rfl)) ⟨hp.1,Nat.zero_le n⟩]
    simp
  · apply Nat.cast_injective (R:=ℤ)
    unfold rightHole
    rw [site_integer (H _ (Or.inr rfl)) hp,site_integer (p:=(0,p.2)) (H _ (Or.inr rfl)) ⟨Nat.zero_le n,hp.2⟩]
    push_cast; simp

private theorem site_mem_iff {a n h : ℕ} {A : Finset ℕ} (hA : A ⊆ range n)
    {p : ℕ×ℕ} (hp : p∈A ×ˢ A) (hh : h≤lengthIndex a) :
    site a n h p ∈ sites a n A ↔ h≠a ∧ h≠a+4 := by
  constructor
  · intro hm
    obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hm
    obtain ⟨q,hq,he⟩ := mem_image.mp hq
    have hb := mem_filter.mp hi
    have ei := (same_site (Nat.lt_succ_iff.mp (mem_range.mp hb.1)) hh (pair_bound hA hq) (pair_bound hA hp) he).1
    exact ei ▸ hb.2
  · intro hn
    exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩,mem_image.mpr ⟨p,hp,rfl⟩⟩

private def tile (a n : ℕ) (p : ℕ×ℕ) :=
  triple (site a n (a+1) p) (step a n p)

private lemma tile_mem {a n : ℕ} {p : ℕ×ℕ} (hp : p.1≤n ∧ p.2≤n) (y : ℕ) :
    y ∈ tile a n p ↔ ∃ i ∈ Icc 1 3, site a n (a+i) p=y := by
  have h (i : ℕ) (hi : i≤3) := site_formula (a:=a) (h:=a+i) (by unfold lengthIndex; omega) hp
  unfold tile triple
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,by rw [h 2 (by decide),h 1 (by decide)]; ring⟩
    · exact ⟨3,by decide,by rw [h 3 (by decide),h 1 (by decide)]; ring⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨_,_⟩ := mem_Icc.mp hi
    interval_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by rw [h 2 (by decide),h 1 (by decide)]; ring))
    · exact Or.inr (Or.inr (by rw [h 3 (by decide),h 1 (by decide)]; ring))

theorem disjoint_tiles {a n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n) :
    ((A ×ˢ A : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)).PairwiseDisjoint
      (fun p => triple (site a n (a+1) p) (step a n p)) := by
  intro p hp q hq hne
  have pb := pair_bound hA hp
  have qb := pair_bound hA hq
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨i,hi,he⟩ := (tile_mem pb y).mp hy
  obtain ⟨j,hj,he'⟩ := (tile_mem qb y).mp hy'
  have h1 := mem_Icc.mp hi
  have h2 := mem_Icc.mp hj
  have hI : a+i≤lengthIndex a := by unfold lengthIndex; omega
  obtain ⟨hij,hy,hz⟩ := same_site hI (by unfold lengthIndex; omega) pb qb (he.trans he'.symm)
  have ij : i=j := by omega
  subst j
  have ky := congrArg (Nat.cast : ℕ → ℤ) hy
  have kz := congrArg (Nat.cast : ℕ → ℤ) hz
  rw [yd_aff pb.2,yd_aff qb.2] at ky
  rw [zd_aff hI pb.1,zd_aff hI qb.1] at kz
  push_cast at ky kz
  have ueq : (4-(i:ℤ))*((p.1:ℤ)-q.1)=0 := by linarith only [kz]
  have veq : (i:ℤ)*((p.2:ℤ)-q.2)=0 := by linarith only [ky]
  have hu := (mul_eq_zero.mp ueq).resolve_left (by omega)
  have hv := (mul_eq_zero.mp veq).resolve_left (by omega)
  exact hne (Prod.ext (by omega) (by omega))

theorem occupied_tiles {a n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n)
    {p : ℕ×ℕ} (hp : p∈A ×ˢ A) :
    triple (site a n (a+1) p) (step a n p) ⊆ sites a n A := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := (tile_mem (pair_bound hA hp) y).mp hy
  have h := mem_Icc.mp hi
  exact (site_mem_iff hA hp (by unfold lengthIndex; omega)).mpr (by omega)

theorem only_two_choices {a n x : ℕ} {A : Finset ℕ} (hA : A ⊆ range n)
    {p : ℕ×ℕ} (hp : p∈A ×ˢ A) :
    (x ∉ sites a n A ∧ CanBlock (a+4) x (site a n (a+1) p,step a n p)) ↔
      x = leftHole a n p.1 ∨ x = rightHole a n p.2 := by
  have pb := pair_bound hA hp
  have ends := endpoints_eq (a:=a) pb
  have cap (j : ℕ) (hj : j≤a+4) : j≤lengthIndex a := by unfold lengthIndex; omega
  have form j (hj : j≤lengthIndex a) := site_formula (n:=n) hj pb
  constructor
  · rintro ⟨hx,b,u,i,hu,hi,hs,he⟩
    change site a n (a+1) p=b+u*step a n p at hs
    change x=b+i*step a n p at he
    let h := a+1-u+i
    have hb : h≤lengthIndex a := by dsimp [h,lengthIndex]; omega
    have eqh : site a n h p=x := by
      rw [form _ hb]
      have hu' : a+1=(a+1-u)+u := by omega
      rw [form _ (cap _ (by omega))] at hs
      have hsum := congrArg (·*step a n p) hu'
      change (a+1)*step a n p=((a+1-u)+u)*step a n p at hsum
      rw [Nat.add_mul (a+1-u) u] at hsum
      dsimp [h]; rw [Nat.add_mul]; omega
    have nh : ¬(h≠a ∧ h≠a+4) := by
      intro hn
      exact hx (eqh ▸ (site_mem_iff hA hp hb).mpr hn)
    rcases (show h=a ∨ h=a+4 by tauto) with h|h
    · rw [h] at eqh; exact Or.inl (eqh.symm.trans ends.1)
    · rw [h] at eqh; exact Or.inr (eqh.symm.trans ends.2)
  · rintro (rfl|rfl)
    · rw [←ends.1]
      refine ⟨fun h => ((site_mem_iff hA hp (cap _ (by omega))).mp h).1 rfl,
        site a n a p,1,0,by omega,by omega,?_,by simp⟩
      change site a n (a+1) p=site a n a p+1*step a n p
      rw [form (a+1) (cap _ (by omega)),form a (cap _ (by omega))]
      ring
    · rw [←ends.2]
      refine ⟨fun h => ((site_mem_iff hA hp (cap _ (by omega))).mp h).2 rfl,
        site a n (a+1) p,0,3,by omega,by omega,by simp,?_⟩
      change site a n (a+4) p=site a n (a+1) p+3*step a n p
      rw [form (a+4) (cap _ (by omega)),form (a+1) (cap _ (by omega))]
      ring


/-- No choice rule can assign the m² disjoint triples to the 2m possible holes
    with every load strictly below m/2. -/
theorem assignment_load {a n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n) (hne : A.Nonempty)
    (f : ℕ×ℕ → ℕ) (hf : ∀ p ∈ A ×ˢ A, f p ∉ sites a n A ∧
      CanBlock (a+4) (f p) (site a n (a+1) p,step a n p)) :
    ∃ x, x ∉ sites a n A ∧ A.card ≤ 2*((A ×ˢ A).filter (fun p => f p=x)).card := by
  classical
  let H := A.image (leftHole a n) ∪ A.image (rightHole a n)
  have into (p) (hp : p ∈ A ×ˢ A) : f p ∈ H := by
    rcases (only_two_choices hA hp).mp (hf p hp) with he|he
    · exact mem_union_left _ (mem_image.mpr ⟨_,(mem_product.mp hp).1,he.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,(mem_product.mp hp).2,he.symm⟩)
  have hm : H.card ≤ 2*A.card := (card_union_le ..).trans (by
    have h1 := card_image_le (s:=A) (f:=leftHole a n)
    have h2 := card_image_le (s:=A) (f:=rightHole a n)
    omega)
  let b := (A.card-1)/2
  have hpos : 0<A.card := card_pos.mpr hne
  have hb : 2*b<A.card := by dsimp [b]; omega
  have hlt : H.card*b < (A ×ˢ A).card := by
    rw [card_product]
    have hh := Nat.mul_lt_mul_of_pos_right hb hpos
    nlinarith only [Nat.mul_le_mul_right b hm,hh]
  obtain ⟨x,_,hx⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to into hlt
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<((A ×ˢ A).filter (fun p => f p=x)).card by omega)
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact ⟨x,he ▸ (hf p hp).1,by dsimp [b] at hx; omega⟩

/-- Explicit unbounded supply of finite 3-AP-free alphabets. -/
theorem alphabet (m : ℕ) : ∃ n : ℕ, ∃ A : Finset ℕ, A ⊆ range n ∧ A.card=m ∧ ThreeAPFree (A : Set ℕ) := by
  classical
  induction m with
  | zero => exact ⟨0,∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨n,A,hA,hc,hf⟩ := ih
    let v := 2*n+1
    have bound {u} (h : u∈A) : u<n := mem_range.mp (hA h)
    have hv : v∉A := by intro h; have := bound h; dsimp [v] at this; omega
    refine ⟨v+1,insert v A,?_,by rw [card_insert_of_notMem hv,hc],threeAPFree_iff_eq_right.mpr ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|h
      · simp
      · exact mem_range.mpr (by have := bound h; dsimp [v]; omega)
    · intro x hx y hy z hz he
      change x ∈ insert v A at hx
      change y ∈ insert v A at hy
      change z ∈ insert v A at hz
      rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy <;> rcases mem_insert.mp hz with rfl|hz
      all_goals first | rfl | exact (threeAPFree_iff_eq_right.mp hf hx hy hz he) |
        solve | (try have := bound hx); (try have := bound hy); (try have := bound hz); dsimp [v] at *; omega

end BlockerChoices
