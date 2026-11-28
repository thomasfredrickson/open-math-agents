import PrimeTerminal
import CheckedThreeTerm
/-!
# Three-term progressions in heavy prime-box representatives

The quantitative counting input is Kelley–Meka, as formalized in plby/lean-proofs
(8822f7dd, building on LeanAPAP and AddCombi), ported for R3.H1 by Thomas
Fredrickson and reused in @ppleskov's R2 summability proof. This one-coordinate
interface is by Thomas Fredrickson (@thomasfredrickson) with Codex.
-/
namespace Erdos142PrimeSeed
open OAI.Erdos3
open scoped BigOperators Classical

/-- One-based representatives on which the weight reaches half its mean. -/
noncomputable def heavySet (N : Fin 1 → ℕ) [∀ i, NeZero (N i)]
    (f : ((i : Fin 1) → ZMod (N i)) → ℝ) (α : ℝ) : Finset ℕ :=
  (supportSet N (fun x => if α/2 ≤ f x then 1 else 0)).map
    ⟨Nat.succ,Nat.succ_injective⟩

theorem heavy_triple_count :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : Fin 1 → ℕ) [∀ i, NeZero (N i)]
      (f : ((i : Fin 1) → ZMod (N i)) → ℝ) {α p : ℝ}, 0 < α → 2 ≤ p →
      Real.log (1/α) ≤ p → (∀ x, f x ≤ 1) → (𝔼 x, f x) = α →
      let b := (p+2)^C
      Real.exp (2*b) ≤ N 0 →
      Real.exp (-b)*(N 0:ℝ)^2 ≤ (ay.dL (heavySet N f α):ℝ) ∧
      N 0 < ay.dL (heavySet N f α) := by
  obtain ⟨K,hK,hlocal⟩ := ay.uH.sT
  obtain ⟨L,n₀,hL,hcount⟩ := ay.i2 ⟨_,ay.bu.lb hK hlocal⟩
  obtain ⟨D,hD⟩ := exists_nat_ge (L*(3:ℝ)^12)
  let C := max D n₀ + 12
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro N _ f α p hα hp hl hf hm b hn
  let A := heavySet N f α
  let g := fun x => if α/2 ≤ f x then (1:ℝ) else 0
  have hsizeA : α/2*(N 0:ℝ) ≤ A.card := by
    change _ ≤ (((supportSet N g).map _).card:ℝ)
    rw [Finset.card_map]
    apply le_trans _ (mass_le_support_card N g (fun x => by simp [g]; split_ifs <;> norm_num))
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have hpt (x) : f x-α/2 ≤ g x := by
      dsimp [g]
      split_ifs with h
      · linarith [hf x]
      · linarith
    have h := Finset.expect_le_expect (s := Finset.univ) (fun x _ => hpt x)
    rw [Finset.expect_sub_distrib,Fintype.expect_const,hm] at h
    linarith
  have hNpos : (0:ℝ) < N 0 := by exact_mod_cast NeZero.pos _
  have hcpos : (0:ℝ) < A.card := (mul_pos (by positivity) hNpos).trans_le hsizeA
  have hsub : A ⊆ Finset.Icc 1 (N 0) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ht
    have h := Finset.mem_range.mp (supportSet_subset N g hx)
    exact Finset.mem_Icc.mpr ⟨by simp,by simpa using h⟩
  let ℓ := ⌈2*(p+1)⌉₊
  have hℓ : 2*(p+1) ≤ (ℓ:ℝ) := Nat.le_ceil _
  have hℓ' : (ℓ:ℝ) ≤ 3*(p+2) := by
    have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*(p+1))
    dsimp [ℓ]; linarith
  have hlog : Real.log ((N 0:ℝ)/A.card) ≤ ℓ*Real.log 2 := calc
    _ ≤ Real.log (2/α) := by
      apply Real.log_le_log (div_pos hNpos hcpos)
      apply (div_le_div_iff₀ hcpos hα).mpr
      linarith
    _ = Real.log 2 + Real.log (1/α) := by simp [Real.log_div, hα.ne',sub_eq_add_neg]
    _ ≤ _ := by
      have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      nlinarith [mul_le_mul_of_nonneg_left
        (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2) (Nat.cast_nonneg (α:=ℝ) ℓ)]
  have hbase : (2:ℝ) ≤ p+2 := by linarith
  have hpow (t : ℕ) : (t:ℝ) ≤ (p+2)^t :=
    (show (t:ℝ) ≤ (2:ℝ)^t by exact_mod_cast Nat.lt_two_pow_self.le).trans
      (pow_le_pow_left₀ (by norm_num) hbase _)
  have hge : 1 ≤ p+2 := by linarith
  have hb : 1 ≤ b := one_le_pow₀ hge
  have hn₀ : n₀ ≤ N 0 := by
    have h₁ := (hpow n₀).trans (pow_le_pow_right₀ hge (show n₀ ≤ C by dsimp [C]; omega))
    exact_mod_cast h₁.trans ((by linarith [Real.add_one_le_exp (2*b)] : b ≤ Real.exp (2*b)).trans hn)
  have hL' : L*(ℓ:ℝ)^12 ≤ b := calc
    _ ≤ L*(3*(p+2))^12 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hℓ' _) hL.le
    _ = (L*3^12)*(p+2)^12 := by rw [mul_pow]; ring
    _ ≤ (p+2)^(max D n₀)*(p+2)^12 := mul_le_mul_of_nonneg_right
      ((hD.trans (hpow D)).trans (pow_le_pow_right₀ hge (le_max_left _ _))) (by positivity)
    _ = b := (pow_add _ _ _).symm
  have htrip := hcount (N 0) hn₀ A hsub (Finset.card_pos.mp (by exact_mod_cast hcpos))
    ℓ (by exact_mod_cast (by linarith : (1:ℝ) ≤ ℓ)) hlog
  have hfinal := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hL'))
    (sq_nonneg (N 0:ℝ))).trans (by simpa only [neg_mul] using htrip)
  refine ⟨hfinal,?_⟩
  have hgt : Real.exp b < (N 0:ℝ) := (Real.exp_lt_exp.mpr (by linarith : b < 2*b)).trans_le hn
  have hmul : 1 < Real.exp (-b)*(N 0:ℝ) := by
    rw [Real.exp_neg,← div_eq_inv_mul]
    exact (one_lt_div (Real.exp_pos b)).mpr hgt
  have hgt' := mul_lt_mul_of_pos_right hmul hNpos
  exact_mod_cast (show (N 0:ℝ) < ay.dL A by nlinarith only [hgt',hfinal])

private theorem heavy_three_free (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f) {α : ℝ}
    (hα : 0 < α)
    (hfree : IntegerVectorAPFree (residueBoxIntegerPoint N '' Function.support f) 3) :
    ThreeAPFree (heavySet N f α : Set ℕ) := by
  have hmem (n : ℕ) (hn : n ∈ heavySet N f α) :
      (fun _ : Fin 1 => (n:ℤ)-1) ∈ residueBoxIntegerPoint N '' Function.support f := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    have h := (Finset.mem_filter.mp hx).2
    have hx' : α/2 ≤ f x := by
      by_contra H
      simp [H] at h
    refine ⟨x,ne_of_gt (by linarith),?_⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change ((x 0).val:ℤ) = ((x 0).val.succ:ℤ)-1
    push_cast
    ring
  intro a ha b hb c hc he
  by_contra hab
  have hd : (fun _ : Fin 1 => (b:ℤ)-a) ≠ 0 := by
    intro h
    have h₀ := congrFun h 0
    change (b:ℤ)-a=0 at h₀
    omega
  obtain ⟨i,hi⟩ := hfree (fun _ => (a:ℤ)-1) (fun _ => (b:ℤ)-a) hd
  apply hi
  fin_cases i
  · simpa using hmem a ha
  · convert hmem b hb using 2
    change (a:ℤ)-1+1*((b:ℤ)-a)=(b:ℤ)-1
    ring
  · convert hmem c hc using 2
    change (a:ℤ)-1 + 2*((b:ℤ)-a) = (c:ℤ)-1
    omega

/-- The unweighted three-term counting theorem discharges the entire seed at k=3. -/
theorem prime_seed_three : PrimeBoxPatch (Fin 1) 3 := by
  obtain ⟨C,hC,hcount⟩ := heavy_triple_count
  refine ⟨C+1,by omega,1,zero_lt_one,?_⟩
  intro N _ _ _ _ f α p hα hp hl hn hf hm hfree
  have hbud : 2*(p+2)^C ≤ (p+2)^(C+1) := by
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ p+2) C) (by linarith : 0 ≤ p)]
  have h := (hcount N f hα hp hl (fun x => (hf x).2) hm ((Real.exp_le_exp.mpr hbud).trans (hn 0))).2
  rw [ay.uR (heavy_three_free N f hα hfree)] at h
  have hcard : (heavySet N f α).card ≤ N 0 := by
    rw [heavySet,Finset.card_map]
    simpa using Finset.card_le_card (supportSet_subset N _)
  exact False.elim (h.not_ge hcard)

end Erdos142PrimeSeed
