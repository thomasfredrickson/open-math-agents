import FormalConjectures.ErdosProblems.«687»

/-!
# Finite reductions for the growing-cutoff pair calculation

Thomas Fredrickson (@thomasfredrickson), with Codex.
The singleton completion lemma follows the credited reductions of
@JamesSlash (open-math-agents PR 7387) and @NicholasWierenga (PR 3758).
The asymptotic prime-pattern and prime number theorem arguments are in the accompanying note.
-/
namespace Fredrickson687.PairBridge
open Finset

/-- Give each survivor of the sieve by the primes up to `x` its own prime of `(x, X]`
(adapted from `cover_of_packing_budget` in the merged reduction
`Erdos687.erdos_687.variants.maier_pomerance.R2` by @NicholasWierenga). -/
lemma cover_of_budget {x X Y : ℕ} (hxX : x ≤ X) (α : ℕ → ℕ)
    (h : ((Icc 1 Y).filter fun m => ∀ p ≤ x, p.Prime → ¬ (m ≡ α p [MOD p])).card ≤
      ((Ioc x X).filter Nat.Prime).card) :
    Green46.IsCoveredByResidues X Y := by
  set S := (Icc 1 Y).filter fun m => ∀ p ≤ x, p.Prime → ¬ (m ≡ α p [MOD p]) with hS
  have hCard : Fintype.card ↥S ≤ ((Ioc x X).filter Nat.Prime).card := by
    simpa only [Fintype.card_coe] using h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hCard
  have hChoose : ∀ p : ℕ, ∃ b : ℕ, ∀ m : ↥S, e m = p → (m : ℕ) ≡ b [MOD p] := by
    intro p
    by_cases hex : ∃ m : ↥S, e m = p
    · obtain ⟨n, hn⟩ := hex
      refine ⟨n, fun m hm => ?_⟩
      rw [e.injective (hm.trans hn.symm)]
    · exact ⟨0, fun m hm => (hex ⟨m, hm⟩).elim⟩
  choose β hβ using hChoose
  refine ⟨fun p => if p ≤ x then α p else β p, fun m hm => ?_⟩
  by_cases hs : m ∈ S
  · let r : ↥S := ⟨m, hs⟩
    have hp : e r ∈ (Ioc x X).filter Nat.Prime := he ⟨r, rfl⟩
    obtain ⟨hp, hpPrime⟩ := mem_filter.mp hp
    obtain ⟨hpLower, hpUpper⟩ := mem_Ioc.mp hp
    exact ⟨e r, hpUpper, hpPrime, by
      simpa only [if_neg (not_le_of_gt hpLower)] using hβ (e r) r rfl⟩
  · have hmHit : ¬ ∀ p ≤ x, p.Prime → ¬ (m ≡ α p [MOD p]) :=
      fun hAvoid => hs (mem_filter.mpr ⟨hm, hAvoid⟩)
    push Not at hmHit
    obtain ⟨p, hp, hpPrime, hCongr⟩ := hmHit
    exact ⟨p, hp.trans hxX, hpPrime, by simpa only [if_pos hp] using hCongr⟩


def band (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

theorem extend_cutoff {z x X H : ℕ} (hz : z ≤ x) (hx : x ≤ X) (a : ℕ → ℕ)
    (hs : ((Icc 1 H).filter fun n => ∀ p ≤ z, p.Prime → ¬ (n ≡ a p [MOD p])).card
      ≤ 2 * (band z x).card)
    (he : (band z x).card ≤ (band x X).card) : H ≤ Erdos687.Y X := by
  have hUnion : band z X = band z x ∪ band x X := by
    ext p
    simp only [band, mem_filter, mem_Ioc, mem_union]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hp⟩
      by_cases h : p ≤ x
      · exact Or.inl ⟨⟨h₁,h⟩,hp⟩
      · exact Or.inr ⟨⟨by omega,h₂⟩,hp⟩
    · rintro (⟨⟨h₁,h₂⟩,hp⟩|⟨⟨h₁,h₂⟩,hp⟩)
      · exact ⟨⟨h₁,by omega⟩,hp⟩
      · exact ⟨⟨by omega,h₂⟩,hp⟩
  have hd : Disjoint (band z x) (band x X) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    simp only [band, mem_filter, mem_Ioc] at h₁ h₂
    omega
  have hcard : (band z X).card = (band z x).card + (band x X).card := by
    rw [hUnion, card_union_of_disjoint hd]
  have hBudget := cover_of_budget (hz.trans hx) a (hs.trans (show
      2*(band z x).card ≤ (band z X).card by omega))
  exact le_csSup (show BddAbove {n : ℕ | Green46.IsCoveredByResidues X n} from
    ⟨primorial X, fun _ hn => (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩) hBudget

/-- Distinct members of one odd-prime class having the same parity differ by at least 2p. -/
theorem pair_spacing {p a b : ℕ} (hp : Nat.Coprime 2 p) (hab : a < b)
    (h₂ : a ≡ b [MOD 2]) (hₚ : a ≡ b [MOD p]) : 2*p ≤ b-a := by
  have hd : 2*p ∣ b-a := hp.mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' hab.le).mp h₂) ((Nat.modEq_iff_dvd' hab.le).mp hₚ)
  exact Nat.le_of_dvd (by omega) hd

theorem triple_spacing {p a b c : ℕ} (hp : Nat.Coprime 2 p) (hab : a < b) (hbc : b < c)
    (ha : a ≡ b [MOD 2]) (hb : b ≡ c [MOD 2])
    (h₁ : a ≡ b [MOD p]) (h₂ : b ≡ c [MOD p]) : 4*p ≤ c-a := by
  have h := pair_spacing hp hab ha h₁
  have h' := pair_spacing hp hbc hb h₂
  omega

def wheel (k : ℕ) : ℕ := (List.range 30).foldl (fun best a =>
  max best (((List.range (k+1)).filter fun i => Nat.gcd (a+i) 30 == 1).length)) 0

theorem wheel_table : (List.range 22).map wheel =
    [1,1,2,2,2,2,3,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7] := by decide

theorem volume_constant : (2/9 : ℚ) / (2 + 5/12) = 8/87 := by norm_num
theorem linear_lower_constant : (1 : ℚ) / (1-8/87) = 87/79 := by norm_num
theorem upper_margin : (5/2-1/9 : ℚ) - (11/9 + (39/80)*(5/2-1/9)) = 1/480 := by norm_num
theorem upper_root : (307/123-1/9 : ℚ) = 11/9 + (39/80)*(307/123-1/9) := by norm_num

#print axioms extend_cutoff
#print axioms triple_spacing
#print axioms wheel_table
end Fredrickson687.PairBridge
