import PrimeRadixBound
import ResidueAverages
import PatchSourceBridge
/-!
# The remaining one-dimensional prime seed

Thomas Fredrickson (@thomasfredrickson) with Codex. This interface combines the
fixed-density, radix interpolation, and residue-average results with the checked
R3.H2 patch-source bridge.
-/
namespace Erdos142PrimeSeed
open OAI.Erdos3
open scoped BigOperators Classical

def PatchAt (k : ℕ) (N : Fin 1 → ℕ) [∀ i, NeZero (N i)]
    (f : ((i : Fin 1) → ZMod (N i)) → ℝ) (α ξ b : ℝ) : Prop :=
  ∃ d : ℕ, ∃ A : PolynomialPatch (Fin 1) (k-2) d,
    (d:ℝ)+Real.log (2+(A.kernel.lip:ℝ)) ≤ b ∧
    Real.exp (-b) ≤ 𝔼 x, (f x-(1+ξ)*α)*A.value (fun i => ((x i).val:ℝ))

theorem PatchAt.mono {k : ℕ} {N : Fin 1 → ℕ} [∀ i, NeZero (N i)] {f}
    {α ξ ξ' b b' : ℝ} (h : PatchAt k N f α ξ b) (hα : 0 ≤ α) (hξ : ξ' ≤ ξ) (hb : b ≤ b') :
    PatchAt k N f α ξ' b' := by
  obtain ⟨d,A,hcost,hscore⟩ := h
  refine ⟨d,A,hcost.trans hb,(Real.exp_le_exp.mpr (neg_le_neg hb)).trans (hscore.trans ?_)⟩
  apply Finset.expect_le_expect
  intro x _
  apply mul_le_mul_of_nonneg_right _ (A.value_mem_Icc _).1
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) hα) _

/-- No periodic set attains the average which would already produce a patch. -/
def FlatResidueAverages (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f : ((i : Fin 1) → ZMod (N i)) → ℝ)
    (α ξ b : ℝ) : Prop :=
  ∀ d q : ℕ, 8 ≤ q → (d:ℝ)+Real.log (2+(q:ℝ)) ≤ b → ∀ R : Finset (ZMod (q^d)),
    (𝔼 x, if ((x 0).val : ZMod (q^d)) ∈ R then f x-(1+ξ)*α else 0) < Real.exp (-b)*(8:ℝ)^d

def ResidualSeed (k : ℕ) (T : ℝ) : Prop :=
  ∃ C : ℕ, 6 ≤ C ∧ Combinatorics.ArithmeticProgression.densityTheoremBound k (1/2) ≤ C ∧
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1/2 ∧
    ∀ (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] [NeZero (∏ i, N i)],
      (∀ i, (N i).Prime) → Function.Injective N →
      ∀ (f : ((i : Fin 1) → ZMod (N i)) → ℝ) {α p : ℝ},
        0 < α → 2 ≤ p → Real.log (1/α) ≤ p → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        (𝔼 x, f x) = α → IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
        let b := (p+2)^C
        (∀ i, Real.exp b ≤ N i) → T < p →
        N 0 < Combinatorics.ArithmeticProgression.densityTheoremBound k (Real.exp (-p)) →
        Real.exp (b^2/512) < (N 0:ℝ) → FlatResidueAverages N f α ξ b → PatchAt k N f α ξ b

theorem prime_seed_iff_residual {k : ℕ} (hk : 3 ≤ k) (T : ℝ) :
    PrimeBoxPatch (Fin 1) k ↔ ResidualSeed k T := by
  constructor
  · rintro ⟨C,hC,ξ,hξ,h⟩
    let M := Combinatorics.ArithmeticProgression.densityTheoremBound k (1/2)
    let D := max (max C 6) M
    refine ⟨D,by dsimp [D]; omega,le_max_right _ _,min ξ (1/2),lt_min hξ (by norm_num),min_le_right _ _,?_⟩
    intro N _ _ hprime hinj f α p hα hp hl hf hm hfree b hN _ _ _ _
    have he : (p+2)^C ≤ b := pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega)
    exact PatchAt.mono (k := k) (N := N) (f := f) (α := α) (ξ := ξ)
      (h N hprime hinj f hα hp hl (fun i => (Real.exp_le_exp.mpr he).trans (hN i)) hf hm hfree)
      hα.le (min_le_left _ _) he
  rintro ⟨C,hC,hM,ξ,hξ,hhalf,h⟩
  apply (prime_seed_iff_sparse_range hk T).mpr
  refine ⟨C,by omega,ξ,hξ,?_⟩
  intro N _ _ hprime hinj f α p hα hp hl hN hf hm hfree hregion
  let b := (p+2)^C
  change PatchAt k N f α ξ b
  by_cases hflat : FlatResidueAverages N f α ξ b
  · by_cases hlarge : Real.exp (b^2/512) < (N 0:ℝ)
    · exact h N hprime hinj f hα hp hl hf hm hfree hN hregion.1 hregion.2 hlarge hflat
    have hs : (64:ℝ) ≤ b := calc
      _ = 4^3 := by norm_num
      _ ≤ (p+2)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    have hcut : Combinatorics.ArithmeticProgression.densityTheoremBound k (1/2) ≤ N 0 := by
      have hc : (C:ℝ) ≤ (2:ℝ)^C := by exact_mod_cast Nat.lt_two_pow_self.le
      have hb := hc.trans (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ p+2) C)
      exact hM.trans (by exact_mod_cast hb.trans ((by linarith [Real.add_one_le_exp b] :
        b ≤ Real.exp b).trans (hN 0)))
    exact PatchAt.mono (ξ := 1/2) (b := b)
      (prime_patch_at_radix_scale hk N f hα hp hl hm hfree hcut hs
        (pow_le_pow_right₀ (by linarith) (by omega)) (le_of_not_gt hlarge)) hα.le hhalf le_rfl
  · unfold FlatResidueAverages at hflat
    push Not at hflat
    obtain ⟨d,q,hq,hcost,R,hgain⟩ := hflat
    obtain ⟨A,hA,hsc⟩ := prime_patch_of_residue_average hk hq N f R hcost hgain
    exact ⟨d,A,hA,hsc⟩

/-- The residual counting estimate can be substituted directly at the checked R3.H2 patch-source endpoint. -/
theorem source_of_residual_and_lifting (T : ℝ)
    (residual : ∀ s : ℕ, 2 ≤ s → ResidualSeed (s+2) T)
    (lifting : ∀ s : ℕ, 2 ≤ s → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ E : ℕ, 2 ≤ E ∧ Erdos142Lifting.OneCoordinatePositiveLifting s τ E) :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.H1 := by
  apply Erdos142PatchInterface.source_of_prime_seed_and_positive_rank
  intro s hs
  exact ⟨(prime_seed_iff_residual (by omega) T).mpr (residual s hs),lifting s hs⟩

end Erdos142PrimeSeed
