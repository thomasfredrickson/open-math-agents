import RationalLifting
import CutoffWindowLifting

/-!
# Remaining one-coordinate lifting above the cutoff window

Thomas Fredrickson (@thomasfredrickson) with Codex. Uses the rank-zero and
lowest-layer results and OpenAI's Progressions reset, as credited in the imports.
-/
namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

/-- The conditions below concern the actual length and data of the given box.
The residue-class and lowest-layer exclusions come from RationalLifting. -/
def BeyondCutoffLifting (s : ℕ) (τ : ℝ) (E P : ℕ) : Prop :=
  ∀ (p a Λ : ℝ) (d₀ : ℕ), 2 ≤ p → Real.exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
    RelativePatchAbsoluteRule s 1 p a Λ d₀ →
    let U := (p+2)^E
    let T := (1-τ)^(s+1)*Λ
    ∀ (N : ℕ), Real.exp U ≤ (N : ℝ) →
    ∀ (f : (Fin 1 → ℤ) → ℝ), (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (D e h : ℕ) (A : PolynomialPatch (Fin 1) s (D+e)), 0 < D →
        (∀ i : Fin D, A.weight (i.castAdd e) = h) → (∀ j : Fin e, h < A.weight (j.natAdd D)) →
        (∀ L : A.LowestLayerModel (D := D) (E := e) h, ¬ ControlledLowestLayer N p L) →
        ¬ HasPeriodicValueApproximation N p A →
        U + U/(4*((P:ℝ)*(((D+e:ℕ):ℝ)+1)^(2*s*s))) < Real.log N →
        (𝔼 x ∈ integerBox (fun _ : Fin 1 => N), f x) < a+2*Real.exp (p-U) →
        relativePatchBoxScore (fun _ : Fin 1 => N) f T A < Real.exp (-U) →
        relativePatchComplexity A ≤ p → Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A →
        RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f T (d₀+s*(D+e)) U

/-- At each sufficiently large exponent, the uncontrolled-layer rule is
equivalent to its restriction to genuinely large boxes of low global mean
whose original patch has insufficient score at the output target. -/
theorem uncontrolled_iff_beyond_cutoff (s : ℕ) :
    ∃ P K : ℕ, 0 < P ∧ 2 ≤ K ∧ ∀ {E : ℕ} {τ : ℝ}, K ≤ E → 0 ≤ τ → τ ≤ 1/2 →
      (UncontrolledLayerLifting s τ E ↔ BeyondCutoffLifting s τ E P) := by
  obtain ⟨P,K,hP,hK,window⟩ := cutoff_window_lifting s
  refine ⟨P,K,hP,hK,?_⟩
  intro E τ hE hτ hhalf
  constructor
  · intro H p a Λ d₀ hp ha haΛ hΛ habs U T N hN f hf hfree D e h A hD hpre hsuf hL hv _ _ _ hcomp hs
    exact H p a Λ d₀ hp ha haΛ hΛ habs N hN f hf hfree D e h A hD hpre hsuf hL hv hcomp hs
  · intro H p a Λ d₀ hp ha haΛ hΛ habs N hN f hf hfree D e h A hD hpre hsuf hL hv hcomp hs
    let U := (p+2)^E
    let T := (1-τ)^(s+1)*Λ
    let Q := (P:ℝ)*(((D+e:ℕ):ℝ)+1)^(2*s*s)
    have hTU : T ≤ Λ := by
      have hh := pow_le_one₀ (by linarith : 0 ≤ 1-τ) (by linarith : 1-τ ≤ 1) (n := s+1)
      simpa only [T,one_mul] using mul_le_mul_of_nonneg_right hh (((Real.exp_pos _).le.trans ha).trans haΛ)
    have hpU : p ≤ U := by
      have Hpow : (p+2)^1 ≤ (p+2)^E := pow_le_pow_right₀ (by linarith) (by omega)
      rw [pow_one] at Hpow
      exact (show p ≤ p+2 by linarith).trans Hpow
    by_cases hw : Real.log N ≤ U + U/(4*Q)
    · exact ((window hE hp ((Real.exp_pos _).le.trans ha) habs hN hw f hf hfree A hcomp hs).target_mono hTU).mono
        (by omega) le_rfl
    by_cases hm : a+2*Real.exp (p-U) ≤ 𝔼 x ∈ integerBox (fun _ : Fin 1 => N), f x
    · exact ((mean_surplus_lifting hp ((Real.exp_pos _).le.trans ha) hpU habs hN f hf hfree hm).target_mono hTU).mono
        (by omega) le_rfl
    by_cases hid : Real.exp (-U) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f T A
    · have hds : 1 ≤ s := (A.weight_pos ⟨0,by omega⟩).trans (A.weight_le _)
      refine ⟨1,by decide,ResidueBoxSlice.identity _,D+e,A,?_,?_,hcomp.trans hpU,?_⟩
      · intro _
        change Real.exp (-U)*(N:ℝ) ≤ N
        have hu := Real.exp_le_one_iff.mpr (show -U ≤ 0 by linarith)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg N)
      · have hh := Nat.mul_le_mul_right (D+e) hds
        omega
      · rw [relativePatchSliceScore_identity]
        have hi : (fun a b : Fin 1 => Classical.propDecidable (a=b)) = instDecidableEqFin 1 :=
          Subsingleton.elim _ _
        rw [hi]
        exact hid
    exact H p a Λ d₀ hp ha haΛ hΛ habs N hN f hf hfree D e h A hD hpre hsuf hL hv
      (lt_of_not_ge hw) (lt_of_not_ge hm) (lt_of_not_ge hid) hcomp hs

/-- The same degree-dependent P and K work for every discount. -/
theorem exists_positive_lifting_iff_beyond_cutoff (s : ℕ) :
    ∃ P K : ℕ, 0 < P ∧ 2 ≤ K ∧ ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1/2 →
      ((∃ E : ℕ, 2 ≤ E ∧ OneCoordinatePositiveLifting s τ E) ↔
        ∃ E : ℕ, K ≤ E ∧ BeyondCutoffLifting s τ E P) := by
  obtain ⟨P,K,hP,hK,H⟩ := uncontrolled_iff_beyond_cutoff s
  refine ⟨P,K,hP,hK,?_⟩
  intro τ hτ hhalf
  rw [exists_positive_lifting_iff_uncontrolled hτ hhalf]
  constructor
  · rintro ⟨E,hE,hu⟩
    let E' := max E K
    refine ⟨E',le_max_right _ _,(H (le_max_right E K) hτ hhalf).mp ?_⟩
    intro p a Λ d₀ hp ha haΛ hΛ habs N hN f hf hfree D e h A hD hpre hsuf hL hv hcomp hs
    have hcost : (p+2)^E ≤ (p+2)^E' := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
    exact (hu p a Λ d₀ hp ha haΛ hΛ habs N ((Real.exp_le_exp.mpr hcost).trans hN)
      f hf hfree D e h A hD hpre hsuf hL hv hcomp hs).mono le_rfl hcost
  · rintro ⟨E,hE,hu⟩
    exact ⟨E,hK.trans hE,(H hE hτ hhalf).mpr hu⟩

end Erdos142Lifting
