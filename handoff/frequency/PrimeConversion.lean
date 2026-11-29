import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import OAI.Combinatorics.Progressions.Polynomial.ScoredCyclicPolynomialPatch

/-! OpenAI’s cyclic niltest conversion at one prime and Fin N, integrated by Thomas Fredrickson with Codex. -/
namespace Erdos142Direct
open OAI.Erdos3 Real Set MvPolynomial
open scoped BigOperators NNReal

def PrimeConversion : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+2 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∃ A : ℕ, 2 ≤ A ∧ ∀ (N : ℕ) (hN : N.Prime),
    letI : NeZero N := ⟨hN.ne_zero⟩
    ∀ (q : ℝ) (T : ℕ → ℝ) (u : Fin N → ℝ), 0 ≤ q →
      OAI.Erdos3.PositiveCyclicNiltest.{0} (k-2) N q (fun i => T i.val) → exp (-q) ≤ 𝔼 i, u i*T i.val →
      let y := (q+2)^A
      ∃ (d : ℕ) (g : ℕ → ℝ), d ≤ ⌊y⌋₊ ∧ patch d (y-d) g ∧ (∀ j, g j ∈ Icc 0 1) ∧ exp (-y) ≤ 𝔼 i, u i*g i.val

theorem convertPrime : PrimeConversion := by
  intro k hk patch
  obtain ⟨A,hA,convert⟩ := exists_scored_cyclic_patch.{0} (k-2)
  refine ⟨A,hA,?_⟩
  intro N hN q T u hq hT hscore y
  letI : NeZero N := ⟨hN.ne_zero⟩
  have hval (i : Fin N) : (i.val : ZMod N).val = i.val := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨d,Q,hcost,hs⟩ := convert (fun i => T i.val) u (fun i : Fin N => (i.val : ZMod N))
    hq hT (by simpa only [hval] using hscore)
  refine ⟨d,fun j => Q.value (fun _ => (j:ℝ)),Nat.le_floor ?_,
    ⟨Q.weight,Q.form.center,Q.kernel.value,Q.kernel.lip,Q.weight_mono,
     fun i => ⟨Q.weight_pos i,Q.weight_le i⟩,Q.form.degree,fun z => ⟨Q.kernel.nonneg z,Q.kernel.le_one z⟩,
     Q.kernel.support,Q.kernel.lipschitz,?_,fun _ => rfl⟩,fun _ => Q.value_mem_Icc _,by simpa only [hval] using hs⟩
  · change (d:ℝ) ≤ (q+2)^A
    linarith [log_nonneg (by linarith [Q.kernel.lip.coe_nonneg] : 1 ≤ 2+(Q.kernel.lip:ℝ))]
  · have hl : log (2+(Q.kernel.lip:ℝ)) ≤ y-d := by dsimp only [y]; linarith
    have h := exp_le_exp.mpr hl
    rw [exp_log (by positivity)] at h
    simpa only [add_comm 2 (Q.kernel.lip:ℝ)] using h
end Erdos142Direct
