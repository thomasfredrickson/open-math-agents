import Erdos142StepDigits

/-! An individual hole has capacity controlled by the width of the step interval. -/
open Finset Erdos142 ShortTriples SharedBlocker BlockerDistribution
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace StepBands

/-- A hole sees at most (2k+1) r_k(W+1) compatible triples whose steps lie
    in an arithmetic progression with W+1 slots, at any location and spacing. -/
theorem grid_capacity {ι : Type} [DecidableEq ι] {k N L X G W x : ℕ} {P : Finset ι}
    {S : Finset ℕ} {s d : ι → ℕ} (hk : 4≤k) (pack : Pack k N L P S s d)
    {H : Finset ι} (sub : H⊆P) (grid : ∀ p∈H, ∃ u≤W, d p=X+G*u)
    (compatible : ∀ p∈H, CanBlock k x (s p,d p)) :
    H.card ≤ (2*k+1)*r k (W+1) := by
  classical
  have ex (p) (hp : p∈H) : ∃ b∈range (2*k+1),
      (s p:ℤ)=(x:ℤ)+((b:ℤ)-k)*(d p:ℤ) := by
    obtain ⟨z,u,i,hu,hi,hs,hx⟩ := compatible p hp
    refine ⟨k+u-i,mem_range.mpr (by omega),?_⟩
    change s p=z+u*d p at hs
    change x=z+i*d p at hx
    have h₁ := congrArg (Nat.cast : ℕ → ℤ) hs
    have h₂ := congrArg (Nat.cast : ℕ → ℤ) hx
    push_cast at h₁ h₂
    push_cast [Nat.cast_sub (show i≤k+u by omega)]
    linarith only [h₁,h₂]
  let b (p : ι) := if hp : p∈H then (ex p hp).choose else 0
  have spec (p) (hp : p∈H) : b p∈range (2*k+1) ∧ (s p:ℤ)=(x:ℤ)+((b p:ℤ)-k)*(d p:ℤ) := by
    simpa only [b,dif_pos hp] using (ex p hp).choose_spec
  have inj : Set.InjOn s (P:Set ι) := by
    intro p hp q hq eq
    by_contra ne
    apply disjoint_left.mp (pack.disjoint hp hq ne) (show s p∈triple (s p) (d p) by simp [triple])
    simp [eq,triple]
  let slot (p : ι) := if hp : p∈H then (grid p hp).choose+1 else 0
  have slot_bounds (p) (hp : p∈H) : 1 ≤ slot p ∧ slot p ≤ W+1 ∧ d p+G=X+G*slot p := by
    have u := (grid p hp).choose_spec
    simp only [slot,dif_pos hp,Nat.mul_add,Nat.mul_one]
    omega
  have fiber (v : ℕ) : (H.filter (fun p => b p=v)).card ≤ r k (W+1) := by
    let E := H.filter (fun p => b p=v)
    let A := E.image slot
    have es (p) (hp : p∈E) := (spec p (mem_filter.mp hp).1).2
    have line (p) (hp : p∈E) : (s p:ℤ)=(x:ℤ)+((v:ℤ)-k)*(d p:ℤ) := by
      rw [←(mem_filter.mp hp).2]; exact es p hp
    have steps (p) (hp : p∈E) := slot_bounds p (mem_filter.mp hp).1
    have recov (p) (hp : p∈E) : d p+G=X+G*slot p := (steps p hp).2.2
    have cap : A ⊆ Icc 1 (W+1) := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      have hb := steps p hp
      exact mem_Icc.mpr ⟨hb.1,hb.2.1⟩
    have hcard : A.card=E.card := by
      apply card_image_of_injOn
      intro p hp q hq eq
      have h₁ := recov p hp; have h₂ := recov q hq
      have dd : d p=d q := by rw [eq] at h₁; omega
      have l₁ := line p hp; have l₂ := line q hq
      rw [dd] at l₁
      exact inj (sub (mem_filter.mp hp).1) (sub (mem_filter.mp hq).1) (by omega)
    change E.card≤_
    rw [←hcard]
    apply card_le_r cap
    apply (apFree_iff (by omega)).mpr
    rintro ⟨z,e,he,hap⟩
    have rep (j : Fin k) : ∃ p∈E, slot p=z+j.val*e := mem_image.mp (hap j.val j.isLt)
    choose p hp eq using rep
    have inside (j) := pack.occupied (p j) (sub (mem_filter.mp (hp j)).1)
      (show s (p j)∈triple (s (p j)) (d (p j)) by simp [triple])
    have mid (i : ℕ) (hi : i+2<k) :
        s (p ⟨i,by omega⟩)+s (p ⟨i+2,hi⟩)=s (p ⟨i+1,by omega⟩)+s (p ⟨i+1,by omega⟩) := by
      let a : Fin k := ⟨i,by omega⟩
      let b' : Fin k := ⟨i+1,by omega⟩
      let c : Fin k := ⟨i+2,hi⟩
      have vals (j : Fin k) : d (p j)+G=X+G*(z+j.val*e) := eq j ▸ recov (p j) (hp j)
      have ea := vals a; have eb := vals b'; have ec := vals c
      change _=X+G*(z+i*e) at ea
      change _=X+G*(z+(i+1)*e) at eb
      change _=X+G*(z+(i+2)*e) at ec
      have ee : d (p a)+d (p c)=d (p b')+d (p b') := by nlinarith only [ea,eb,ec]
      have zz := congrArg (Nat.cast : ℕ → ℤ) ee
      push_cast at zz
      have scaled := congrArg (((v:ℤ)-k)*·) zz
      have la := line _ (hp a); have lb := line _ (hp b'); have lc := line _ (hp c)
      change s (p a)+s (p c)=s (p b')+s (p b')
      exact_mod_cast (show (s (p a):ℤ)+s (p c)=s (p b')+s (p b') by
        nlinarith only [la,lb,lc,scaled])
    let a : Fin k := ⟨0,by omega⟩
    let o : Fin k := ⟨1,by omega⟩
    have same := rigid (by omega) pack.free (fun j => s (p j)) inside mid o
    have pp : p o=p a := inj (sub (mem_filter.mp (hp o)).1) (sub (mem_filter.mp (hp a)).1) same
    have e₁ := eq o; have e₀ := eq a
    rw [pp] at e₁
    change slot (p a)=z+1*e at e₁
    change slot (p a)=z+0*e at e₀
    omega
  calc
    H.card = ∑ v ∈ range (2*k+1), (H.filter (fun p => b p=v)).card := by
      rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun p hp => (spec p hp).1)]
    _ ≤ ∑ _v ∈ range (2*k+1), r k (W+1) := sum_le_sum fun v _ => fiber v
    _ = _ := by simp

theorem band_capacity {ι : Type} [DecidableEq ι] {k N L X W x : ℕ} {P H : Finset ι}
    {S : Finset ℕ} {s d : ι → ℕ} (hk : 4≤k) (pack : Pack k N L P S s d)
    (sub : H⊆P) (band : ∀ p∈H, X≤d p ∧ d p≤X+W)
    (compatible : ∀ p∈H, CanBlock k x (s p,d p)) :
    H.card ≤ (2*k+1)*r k (W+1) := by
  apply grid_capacity (X:=X) (G:=1) hk pack sub _ compatible
  intro p hp
  have b := band p hp
  exact ⟨d p-X,by omega,by omega⟩

end StepBands
