import Erdos142SparseDescent
import CheckedTerminal
/-!
# One-dimensional terminal estimates for the prime seed

Thomas Fredrickson (@thomasfredrickson) with Codex. The target and its patch
parameters are from OpenAI Progressions, commit 3344da59991ed94f9ba711217b29c1d760badfa6.
The dense block and fixed-density estimates come from Gabriel Dahia's formalization.
-/
namespace Erdos142PrimeSeed
open OAI.Erdos3
open scoped BigOperators Classical

/-- The positive support in the ordinary interval of canonical representatives. -/
noncomputable def supportSet (N : Fin 1 → ℕ) [∀ i, NeZero (N i)]
    (f : ((i : Fin 1) → ZMod (N i)) → ℝ) : Finset ℕ :=
  (Finset.univ.filter fun x => f x ≠ 0).image fun x => (x 0).val

theorem supportSet_subset (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f) :
    supportSet N f ⊆ Finset.range (N 0) := by
  rintro n hn
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_range.mpr (x 0).val_lt

theorem mass_le_support_card (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f)
    (hf : ∀ x, f x ≤ 1) :
    (𝔼 x, f x) * N 0 ≤ ((supportSet N f).card : ℝ) := by
  classical
  have hinj : Function.Injective (fun x : (i : Fin 1) → ZMod (N i) => (x 0).val) := by
    intro x y h
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ZMod.val_injective _ h
  have hc : Fintype.card ((i : Fin 1) → ZMod (N i)) = N 0 := by
    rw [Fintype.card_pi]
    simp
  rw [supportSet, Finset.card_image_of_injective _ hinj, Finset.expect_eq_sum_div_card,
    Finset.card_univ, hc, div_mul_cancel₀ _ (by exact_mod_cast (NeZero.ne (N 0)))]
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h
  · exact hf x
  · simpa using (not_ne_iff.mp h).le

theorem supportSet_free (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f) {k : ℕ}
    (hfree : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k) :
    APFree (supportSet N f : Set ℕ) k := by
  rintro ⟨a,d,hd,hall⟩
  have hd' : (fun _ : Fin 1 => (d : ℤ)) ≠ 0 := by
    intro h
    have he := congrFun h 0
    simp at he
    omega
  obtain ⟨i,hi⟩ := hfree (fun _ => (a:ℤ)) (fun _ => (d:ℤ)) hd'
  apply hi
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (hall i.val i.isLt)
  refine ⟨u,(Finset.mem_filter.mp hu).2,?_⟩
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change ((u 0).val : ℤ) = a + (i.val:ℤ) * d
  exact_mod_cast he

/-- One terminal interval length for each real log-density parameter. -/
def OneScaleTerminal (k : ℕ) : Prop :=
  ∃ B : ℕ, ∀ p : ℝ, 2 ≤ p → ∃ M : ℕ, 1 ≤ M ∧
    (M : ℝ) ≤ Real.exp ((p+2)^B) ∧
    ∀ A : Finset ℕ, A ⊆ Finset.range M → APFree (A : Set ℕ) k →
      (A.card : ℝ) < Real.exp (-p) / 2 * M

private theorem no_large_support {N M k : ℕ} {δ : ℝ} (hM : 1 ≤ M)
    (hδ : 0 < δ) (hsize : 2*M/δ ≤ N)
    (terminal : ∀ A : Finset ℕ, A ⊆ Finset.range M → APFree (A : Set ℕ) k →
      (A.card : ℝ) < δ/2*M)
    (A : Finset ℕ) (hA : A ⊆ Finset.range N) (hfree : APFree (A : Set ℕ) k)
    (hmass : δ*N ≤ A.card) : False := by
  obtain ⟨q,_,hblock⟩ := DensityHalesJewett.exists_dense_digitBlock hM hδ hsize A hA hmass
  let S := A ∩ Finset.Ico (q*M) ((q+1)*M)
  let T := S.image (fun n => n-q*M)
  have hinterval {x} (hx : x ∈ S) := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
  have hcard : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have h₁ := (hinterval hx).1
    have h₂ := (hinterval hy).1
    change x-q*M = y-q*M at he
    omega
  have hT : T ⊆ Finset.range M := by
    rintro n hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    have h := hinterval hx
    rw [Nat.add_mul,one_mul] at h
    exact Finset.mem_range.mpr (by omega)
  have hTF : APFree (T : Set ℕ) k := by
    rintro ⟨a,d,hd,hall⟩
    apply hfree
    refine ⟨q*M+a,d,hd,?_⟩
    intro i hi
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hall i hi)
    have h := (hinterval hx).1
    have he' : q*M+a+i*d=x := by omega
    exact he' ▸ (Finset.mem_inter.mp hx).1
  have ht := terminal T hT hTF
  rw [hcard] at ht
  exact (not_lt_of_ge hblock) ht

theorem prime_seed_of_one_scale {k : ℕ} (terminal : OneScaleTerminal k) :
    PrimeBoxPatch (Fin 1) k := by
  obtain ⟨B,ht⟩ := terminal
  let C := B+2
  refine ⟨C,by dsimp [C]; omega,1,zero_lt_one,?_⟩
  intro N _ _ _ _ f α p hα hp hlog hN hf hmean hfree
  obtain ⟨M,hM,hMmax,hbound⟩ := ht p hp
  have hαmin : Real.exp (-p) ≤ α := by
    rw [one_div,Real.log_inv] at hlog
    exact (Real.exp_le_exp.mpr (by linarith : -p ≤ Real.log α)).trans_eq (Real.exp_log hα)
  have hpow : 1 ≤ (p+2)^B := one_le_pow₀ (by linarith)
  have hbudget : 1+(p+2)^B+p ≤ (p+2)^C := by
    dsimp [C]
    rw [pow_succ,pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sq_nonneg (p+2)),
      mul_nonneg (sub_nonneg.mpr hpow) (by nlinarith [sq_nonneg p] : 0 ≤ (p+2)^2-1)]
  have hsize : 2*(M:ℝ)/Real.exp (-p) ≤ N 0 := calc
    _ ≤ Real.exp 1 * Real.exp ((p+2)^B) * Real.exp p := by
      rw [Real.exp_neg,div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [Real.add_one_le_exp (1:ℝ)])
        hMmax (Nat.cast_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (1+(p+2)^B+p) := by rw [Real.exp_add,Real.exp_add]
    _ ≤ _ := (Real.exp_le_exp.mpr hbudget).trans (hN 0)
  apply False.elim
  apply no_large_support hM (Real.exp_pos _) hsize hbound (supportSet N f)
    (supportSet_subset N f) (supportSet_free N f hfree)
  exact (mul_le_mul_of_nonneg_right hαmin (Nat.cast_nonneg _)).trans
    (hmean ▸ mass_le_support_card N f (fun x => (hf x).2))

/-- At this cutoff the support already contains the forbidden progression. -/
theorem below_density_cutoff {k : ℕ} (hk : 3 ≤ k)
    (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ x, f x ≤ 1) (hm : δ ≤ 𝔼 x, f x)
    (hfree : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k) :
    N 0 < Combinatorics.ArithmeticProgression.densityTheoremBound k δ := by
  by_contra! h
  obtain ⟨P,hP⟩ := Combinatorics.ArithmeticProgression.exists_of_density_nat k hk δ hδ
    (N 0) h (supportSet N f) (supportSet_subset N f)
    ((mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans (mass_le_support_card N f hf))
  exact supportSet_free N f hfree ⟨P.start,P.diff,Nat.pos_of_ne_zero P.diff_ne_zero,
    fun i hi => hP ⟨i,hi⟩⟩

/-- A restricted seed with exactly the cost and score of the target. -/
def SeedOn (k : ℕ) (eligible : ℝ → ℕ → Prop) : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∃ ξ : ℝ, 0 < ξ ∧
  ∀ (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] [NeZero (∏ i, N i)],
    (∀ i, (N i).Prime) → Function.Injective N →
    ∀ (f : ((i : Fin 1) → ZMod (N i)) → ℝ) {α p : ℝ},
    0 < α → 2 ≤ p → Real.log (1/α) ≤ p →
    (∀ i, Real.exp ((p+2)^C) ≤ N i) →
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (𝔼 x, f x) = α →
    IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
    eligible p (N 0) →
    ∃ d : ℕ, ∃ A : PolynomialPatch (Fin 1) (k-2) d,
      (d:ℝ)+Real.log (2+(A.kernel.lip:ℝ)) ≤ (p+2)^C ∧
      Real.exp (-((p+2)^C)) ≤ 𝔼 x, (f x-(1+ξ)*α)*A.value (fun i => ((x i).val:ℝ))

theorem prime_seed_iff_sparse_range {k : ℕ} (hk : 3 ≤ k) (T : ℝ) :
    PrimeBoxPatch (Fin 1) k ↔ SeedOn k (fun p n => T < p ∧
      n < Combinatorics.ArithmeticProgression.densityTheoremBound k (Real.exp (-p))) := by
  constructor
  · rintro ⟨C,hC,ξ,hξ,h⟩
    exact ⟨C,hC,ξ,hξ,fun N _ _ hp hi f _ _ hα h₂ hl hn hf hm hfree _ =>
      h N hp hi f hα h₂ hl hn hf hm hfree⟩
  rintro ⟨C,hC,ξ,hξ,h⟩
  let M := Combinatorics.ArithmeticProgression.densityTheoremBound k (Real.exp (-T))
  let D := max C M
  refine ⟨D,hC.trans (le_max_left _ _),ξ,hξ,?_⟩
  intro N _ _ hprime hinj f α p hα hp hlog hN hf hm hfree
  have hlo : Real.exp (-p) ≤ α := by
    rw [one_div,Real.log_inv] at hlog
    exact (Real.exp_le_exp.mpr (by linarith : -p ≤ Real.log α)).trans_eq (Real.exp_log hα)
  have hD : (p+2)^C ≤ (p+2)^D := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have hlarge : T < p := by
    by_contra! hsmall
    have hb := below_density_cutoff hk N f (Real.exp (-T)) (Real.exp_pos _) (fun x => (hf x).2)
      (((Real.exp_le_exp.mpr (neg_le_neg hsmall)).trans hlo).trans_eq hm.symm) hfree
    have hMn : (M:ℝ) ≤ (2:ℝ)^D := by
      exact_mod_cast (show M ≤ 2^D from (le_max_right C M).trans Nat.lt_two_pow_self.le)
    have hN' : (M:ℝ) ≤ N 0 := hMn.trans ((pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ p+2) D).trans
      ((by linarith [Real.add_one_le_exp ((p+2)^D)] : (p+2)^D ≤ Real.exp ((p+2)^D)).trans (hN 0)))
    exact (Nat.not_le_of_lt hb) (by exact_mod_cast hN')
  obtain ⟨d,A,hcost,hscore⟩ := h N hprime hinj f hα hp hlog
    (fun i => (Real.exp_le_exp.mpr hD).trans (hN i)) hf hm hfree
    ⟨hlarge,below_density_cutoff hk N f _ (Real.exp_pos _) (fun x => (hf x).2)
      (hlo.trans_eq hm.symm) hfree⟩
  exact ⟨d,A,hcost.trans hD,(Real.exp_le_exp.mpr (neg_le_neg hD)).trans hscore⟩

end Erdos142PrimeSeed
