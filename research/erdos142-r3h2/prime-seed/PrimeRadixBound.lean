import RadixPatch
/-!
# The exact prime seed in a finite range of moduli

Thomas Fredrickson (@thomasfredrickson) with Codex. The fixed-density input is
Gabriel Dahia's finite Szemerédi theorem. The target is the one-coordinate
specialization of OpenAI's absolute CRT polynomial patch.
-/
namespace Erdos142PrimeSeed
open OAI.Erdos3
open scoped BigOperators Classical

private def axisEquiv (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] :
    ((i : Fin 1) → ZMod (N i)) ≃ Fin (N 0) :=
  (Equiv.piUnique _).trans (ZMod.finEquiv (N 0)).symm.toEquiv

private theorem axisEquiv_val (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (x) :
    (axisEquiv N x).val = (x 0).val := by
  change ((ZMod.finEquiv (N 0)).symm (x 0)).val = _
  have he (m : ℕ) [NeZero m] (u : ZMod m) : ((ZMod.finEquiv m).symm u).val = u.val := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => rfl
  exact he _ _

/-- Fixed-density exclusion for the support provides a lower bound for the
positive part of the signed score, uniformly in the weights. -/
theorem positive_mass {k : ℕ} (hk : 3 ≤ k) (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f)
    {α : ℝ} (hα : 0 ≤ α) (hm : (𝔼 x, f x) = α)
    (hfree : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k)
    (hn : Combinatorics.ArithmeticProgression.densityTheoremBound k (1/2) ≤ N 0) :
    α/4 ≤ 𝔼 x, max 0 (f x - (1+1/2)*α) := by
  classical
  let g := fun x => if f x ≠ 0 then (1:ℝ) else 0
  have hgs : Function.support g = Function.support f := by
    ext x
    simp [g,Function.support]
  have hgm : (𝔼 x, g x) < 1/2 := by
    by_contra! hh
    exact (below_density_cutoff hk N g (1/2) (by norm_num)
      (fun x => by dsimp [g]; split_ifs <;> norm_num) hh (hgs ▸ hfree)).not_ge hn
  have hpt (x) : f x - ((1+1/2)*α)*g x ≤ max 0 (f x - (1+1/2)*α) := by
    by_cases h : f x = 0
    · simp [h,g]
    · simp [g,h]
  apply le_trans _ (Finset.expect_le_expect (fun x _ => hpt x))
  rw [Finset.expect_sub_distrib,← Finset.mul_expect,hm]
  nlinarith [mul_le_mul_of_nonneg_left hgm.le hα]

/-- The interpolation budget may be supplied independently of the density exponent. -/
theorem prime_patch_at_radix_scale {k : ℕ} (hk : 3 ≤ k)
    (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f : ((i : Fin 1) → ZMod (N i)) → ℝ)
    {α p b : ℝ} (hα : 0 < α) (_hp : 2 ≤ p) (hlog : Real.log (1/α) ≤ p)
    (hm : (𝔼 x, f x) = α)
    (hfree : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k)
    (hsize : Combinatorics.ArithmeticProgression.densityTheoremBound k (1/2) ≤ N 0)
    (h64 : 64 ≤ b) (hpow : (p+2)^2 ≤ b) (hlo : (N 0:ℝ) ≤ Real.exp (b^2/512)) :
    ∃ d : ℕ, ∃ A : PolynomialPatch (Fin 1) (k-2) d,
      (d:ℝ)+Real.log (2+(A.kernel.lip:ℝ)) ≤ b ∧
      Real.exp (-b) ≤ 𝔼 x, (f x-(1+1/2)*α)*A.value (fun i => ((x i).val:ℝ)) := by
  have hpα : Real.exp (-p) ≤ α := by
    rw [one_div,Real.log_inv] at hlog
    exact (Real.exp_le_exp.mpr (by linarith : -p ≤ Real.log α)).trans_eq (Real.exp_log hα)
  let d := ⌊b/8⌋₊
  let q := 2^d
  have hdlo : b/16 ≤ (d:ℝ) := by
    have hd := Nat.lt_floor_add_one (b/8)
    dsimp [d]
    linarith
  have hdhi : (d:ℝ) ≤ b/8 := Nat.floor_le (by linarith)
  have hd3 : 3 ≤ d := by
    exact_mod_cast (by linarith : (3:ℝ) ≤ d)
  have hq : 8 ≤ q := (by simpa [q] using Nat.pow_le_pow_right (by decide : 0 < 2) hd3)
  have hqr : Real.exp ((d:ℝ)*Real.log 2) = (q:ℝ) := by
    simp [q,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have hqd : Real.exp ((d:ℝ)^2*Real.log 2) = ((q^d:ℕ):ℝ) := by
    rw [show (d:ℝ)^2*Real.log 2 = d*(d*Real.log 2) by ring,Real.exp_nat_mul,hqr]
    push_cast
    rfl
  have hms : N 0 ≤ q^d := by
    have hsq := mul_self_le_mul_self (by linarith : 0 ≤ b/16) hdlo
    have hz := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
      (sq_nonneg (d:ℝ))
    have hcmp : b^2/512 ≤ (d:ℝ)^2*Real.log 2 := by nlinarith
    exact_mod_cast hlo.trans ((Real.exp_le_exp.mpr hcmp).trans_eq hqd)
  let e := axisEquiv N
  let w := fun n : Fin (N 0) => f (e.symm n) - (1+1/2)*α
  have hpos := positive_mass hk N f hα.le hm hfree hsize
  have hmass : α/4 ≤ 𝔼 n, max 0 (w n) := hpos.trans_eq
    (Fintype.expect_equiv e _ _ (fun x => by simp [w]))
  obtain ⟨A,hL,hA⟩ := exists_radix_patch (by omega : 1 ≤ k-2) hq hms w (by positivity : 0 < α/4) hmass
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hlip : Real.log (2+(A.kernel.lip:ℝ)) ≤ 1 + (d:ℝ) := by
    rw [hL]
    calc
      _ ≤ Real.log (2*(q:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + d*Real.log 2 := by rw [Real.log_mul (by norm_num) (by positivity),← hqr,Real.log_exp]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α:=ℝ) d)]
  have hlog8 : Real.log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hnum : p + Real.log 4 + d*Real.log 8 ≤ b := by
    nlinarith [mul_le_mul_of_nonneg_left hlog8 (Nat.cast_nonneg (α:=ℝ) d),sq_nonneg p]
  have hscore : Real.exp (-b) ≤ (α/4)/(8:ℝ)^d := calc
    _ ≤ Real.exp (-p-Real.log 4-d*Real.log 8) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-p)/4)/(8:ℝ)^d := by
      rw [Real.exp_sub,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
    _ ≤ _ := by gcongr
  refine ⟨d,A,by linarith,hscore.trans (hA.trans_eq ?_)⟩
  apply Fintype.expect_equiv e.symm
  intro n
  congr 2
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact_mod_cast ((congrArg Fin.val (e.apply_symm_apply n)).symm.trans (axisEquiv_val N (e.symm n)))

/-- The exponent is uniform in the modulus, the function, and the density.
If b=(p+2)^C, all seed conclusions hold for exp(b) ≤ N ≤ exp(b²/512). -/
theorem prime_seed_moderate_moduli (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℕ, 6 ≤ C ∧
    ∀ (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f : ((i : Fin 1) → ZMod (N i)) → ℝ)
      {α p : ℝ}, 0 < α → 2 ≤ p → Real.log (1/α) ≤ p →
      (𝔼 x, f x) = α → IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) k →
      let b := (p+2)^C
      Real.exp b ≤ N 0 → (N 0:ℝ) ≤ Real.exp (b^2/512) →
      ∃ d : ℕ, ∃ A : PolynomialPatch (Fin 1) (k-2) d,
        (d:ℝ)+Real.log (2+(A.kernel.lip:ℝ)) ≤ b ∧
        Real.exp (-b) ≤ 𝔼 x, (f x-(1+1/2)*α)*A.value (fun i => ((x i).val:ℝ)) := by
  let M := Combinatorics.ArithmeticProgression.densityTheoremBound k (1/2)
  let C := max 6 M
  refine ⟨C,le_max_left _ _,?_⟩
  intro N _ f α p hα hp hlog hm hfree b hn hlo
  have hpow : (p+2)^2 ≤ b := pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hMn : (M:ℝ) ≤ (2:ℝ)^C := by
    exact_mod_cast (show M ≤ 2^C from (le_max_right 6 M).trans Nat.lt_two_pow_self.le)
  have hsize : M ≤ N 0 := by
    have hmb := hMn.trans (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ p+2) C)
    exact_mod_cast hmb.trans ((by linarith [Real.add_one_le_exp b] : b ≤ Real.exp b).trans hn)
  have h64 : 64 ≤ b := calc
    (64:ℝ) = 4^3 := by norm_num
    _ ≤ (p+2)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  exact prime_patch_at_radix_scale hk N f hα hp hlog hm hfree hsize h64 hpow hlo

end Erdos142PrimeSeed
