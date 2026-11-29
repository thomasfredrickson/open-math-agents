import FrequencyRoutes
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

namespace Erdos142Coordinates
open Real Set OAI.Erdos3
open scoped BigOperators Classical Finset
def Input : Prop :=
 ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 0 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let G := ZMod n
 let m := 𝔼 h : Fin 3 → G, 𝔼 x, ∏ v : Fin 3 → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp (-p)^8 ≤ m.re → ∃ H : Finset G, exp (-y)*n ≤ #H ∧ ∃ (r : ℕ) (R : Fin r → ℕ) (e a : (Fin r → ℤ) →+ G) (u v : G),
 let D := {x | ∀ i, |x i| ≤ (R i:ℤ)}
 (r:ℝ) ≤ y ∧ InjOn e D ∧ ∀ h ∈ H, ∃ z ∈ D, h=u+e z ∧
 exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddChar.zmodAddEquiv (v+a z) x)‖

theorem supplied : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1
  intro model almost energy
  have eb : Erdos142Period.Input := by
    intro n _ B S L M hB hS hL q hq u hu
    exact almost ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩ B S L M hB hS hL q hq u hu
  obtain ⟨k,hk,loc⟩ := Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_affine_frequency_coordinates_budget model energy eb
  refine ⟨k,hk,?_⟩
  intro n p hp f hf G m y mass
  have hG : exp (-p) ≤ gowersNorm 3 f := by
    by_contra! low
    have h := pow_lt_pow_left₀ low (gowersNorm_nonneg 2 f) (by decide : (8:ℕ) ≠ 0)
    exact h.not_ge (mass.trans_eq (Erdos142Cube.norm_pow_eq 2 f).symm)
  obtain ⟨H,_,hd,r,R,e,a,u,v,hr,inj,per⟩ := loc hp f hf hG
  have hD : (centeredIntegerBox R : Set (Fin r → ℤ)) = {x : Fin r → ℤ | ∀ i, |x i| ≤ (R i:ℤ)} := by
    ext x
    exact mem_centeredIntegerBox R x
  exact ⟨H,hd,r,R,e,a,u,v,hr,hD ▸ inj,per⟩

theorem point (input : Input) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ (r : ℕ) (R : Fin r → ℕ) (η ξ : (Fin r → ℤ) →+ ZMod N) (h₀ ξ₀ : ZMod N),
          (r : ℝ) ≤ (p + C) ^ C ∧ Set.InjOn η (centeredIntegerBox R : Set _) ∧
          ∀ h ∈ H, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x ∧
            Real.exp (-((p + C) ^ C)) ≤ ‖finiteFourierCoeff (multiplicativeDerivative f h)
              (AddChar.zmodAddEquiv (ξ₀ + ξ x))‖ := by
  obtain ⟨k,hk,loc⟩ := input
  refine ⟨k,hk,?_⟩
  intro n _ p hp f hf hG
  have hmass : exp (-p)^8 ≤ Erdos142Cube.moment 3 f :=
    (pow_le_pow_left₀ (exp_nonneg _) hG 8).trans_eq (Erdos142Cube.norm_pow_eq 2 f)
  obtain ⟨H,hd,r,R,e,a,u,v,hr,inj,per⟩ := loc ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩ p hp f hf hmass
  have hpos : 0 < (#H:ℝ) := lt_of_lt_of_le (mul_pos (exp_pos _) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))) hd
  have hne : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  have hD : (centeredIntegerBox R : Set (Fin r → ℤ)) = {x : Fin r → ℤ | ∀ i, |x i| ≤ (R i:ℤ)} := by
    ext x
    exact mem_centeredIntegerBox R x
  exact ⟨H,hne,hd,r,R,e,a,u,v,hr,hD.symm ▸ inj,per⟩
end Erdos142Coordinates
#print axioms Erdos142Coordinates.supplied
#print axioms Erdos142Coordinates.point
