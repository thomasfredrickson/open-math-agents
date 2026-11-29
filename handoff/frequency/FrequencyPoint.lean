import FreimanRoutes
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Exact passage between the Boolean cube, rectangular local frequencies and OpenAI’s quadratic frequency detector. Thomas Fredrickson with Codex integration. -/
namespace Erdos142Frequency
open Real Set OAI.Erdos3
open scoped BigOperators Classical Finset
def Input : Prop :=
 ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 0 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
 let G := ZMod n
 let m := 𝔼 h : Fin 3 → G, 𝔼 x, ∏ v : Fin 3 → Bool,
  let z := f (x+∑ i, if v i then h i else 0)
  if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z
 let y := (p+k)^k
 exp (-p)^8 ≤ m.re → ∃ H : Finset G, exp (-y)*n ≤ #H ∧ ∃ (r : ℕ) (t c b : Fin r → ℝ) (a : ℝ) (u : G),
 (r:ℝ) ≤ y ∧ (∀ i, t i ∈ Ico 0 1 ∧ (∃ z : ℤ, (n:ℝ)*t i=z) ∧ |c i| ≤ exp y) ∧
 ∀ h ∈ H, let l i := (AddCircle.equivIco 1 (-(1/2)) ((((h.val:ℝ)-u.val)*t i-c i : ℝ) : UnitAddCircle)).val
 (∀ i, |l i| ≤ 1/16) ∧ exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddCircle.toCircle
 ((x.val*(a+∑ i, l i*b i) : ℝ) : UnitAddCircle) : ℂ)‖

theorem supplied : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1
  intro model almost basis energy
  have eb : Erdos142Period.Input := by
    intro n _ B S L M hB hS hL q hq u hu
    exact almost ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩ B S L M hB hS hL q hq u hu
  obtain ⟨k,hk,loc⟩ := Erdos142FreimanDerived.Erdos142EnergyDerived.Erdos142IntegralDerived.Erdos142PeriodDerived.OAI.Erdos3.exists_quadratic_local_frequency model energy basis eb
  refine ⟨k,hk,?_⟩
  intro n p hp f hf G m y mass
  have hG : exp (-p) ≤ gowersNorm 3 f := by
    by_contra! low
    have h := pow_lt_pow_left₀ low (gowersNorm_nonneg 2 f) (by decide : (8:ℕ) ≠ 0)
    exact h.not_ge (mass.trans_eq (Erdos142Cube.norm_pow_eq 2 f).symm)
  obtain ⟨H,_,hd,r,t,c,b,a,u,hr,ht,htn,hc,score⟩ := loc hp f hf hG
  exact ⟨H,hd,r,t,c,b,a,u,hr,fun i => ⟨ht i,htn i,hc i⟩,score⟩

theorem point (input : Input) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ gowersNorm 3 f →
      ∃ H : Finset (ZMod N), H.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∃ (r : ℕ) (t c b : Fin r → ℝ) (a : ℝ) (h₀ : ZMod N),
          (r : ℝ) ≤ (p + C) ^ C ∧
          (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
          (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
          (∀ i, |c i| ≤ Real.exp ((p + C) ^ C)) ∧
          ∀ h ∈ H, (∀ i, |affineCyclicTorusLocalLift t c h₀ h i| ≤ 1 / 16) ∧
            Real.exp (-((p + C) ^ C)) ≤
              ‖𝔼 n : ZMod N, multiplicativeDerivative f h n *
                star (CircleFourier.character
                  (((n.val : ℝ) * (a + ∑ i, affineCyclicTorusLocalLift t c h₀ h i * b i) : ℝ) :
                    CircleFourier.Circle))‖ := by
  obtain ⟨k,hk,loc⟩ := input
  refine ⟨k,hk,?_⟩
  intro n _ p hp f hf hG
  have hmass : exp (-p)^8 ≤ Erdos142Cube.moment 3 f :=
    (pow_le_pow_left₀ (exp_nonneg _) hG 8).trans_eq (Erdos142Cube.norm_pow_eq 2 f)
  obtain ⟨H,hd,r,t,c,b,a,u,hr,ht,hs⟩ := loc ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩ p hp f hf hmass
  have hpos : 0 < (#H:ℝ) := lt_of_lt_of_le (mul_pos (exp_pos _) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))) hd
  have hne : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  exact ⟨H,hne,hd,r,t,c,b,a,u,hr,fun i => (ht i).1,fun i => (ht i).2.1,fun i => (ht i).2.2,hs⟩
end Erdos142Frequency
#print axioms Erdos142Frequency.supplied
#print axioms Erdos142Frequency.point
