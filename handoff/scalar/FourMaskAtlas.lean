import Mathlib

/- Published progression mathematics by OpenAI. Lean 4.33.1 port and R3.H2.R1
pointwise chart assembly by Thomas Fredrickson with Codex. -/

section
namespace OAI

section

namespace Erdos3

theorem le_power_budget {p : ℝ} (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) :
    p ≤ (p + 2) ^ a := by
  have hbase : (1 : ℝ) ≤ p + 2 := by linarith
  calc
    p ≤ p + 2 := by linarith
    _ ≤ (p + 2) ^ a := by simpa only [pow_one] using pow_le_pow_right₀ hbase ha

theorem shifted_power_budget_le {p : ℝ} (hp : 0 ≤ p) (a b : ℕ) :
    ((p + 2) ^ a + 2) ^ b ≤ (p + 2) ^ ((a + 2) * b) := by
  have hbase : (1 : ℝ) ≤ p + 2 := by linarith
  have hpow : (1 : ℝ) ≤ (p + 2) ^ a := one_le_pow₀ hbase
  have hsq : (4 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
  have hstep : (p + 2) ^ a + 2 ≤ (p + 2) ^ (a + 2) := by
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (p + 2) ^ a)]
  calc
    _ ≤ ((p + 2) ^ (a + 2)) ^ b := pow_le_pow_left₀ (by positivity) hstep b
    _ = _ := (pow_mul _ _ _).symm

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def RationalHeightLE (q : ℚ) (H : ℕ) : Prop :=
  q.num.natAbs ≤ H ∧ q.den ≤ H

theorem RationalHeightLE.mono {q : ℚ} {H K : ℕ}
    (hq : RationalHeightLE q H) (hHK : H ≤ K) : RationalHeightLE q K :=
  ⟨hq.1.trans hHK, hq.2.trans hHK⟩

theorem rational_fraction_entries_le (a b : ℤ) (hb : b ≠ 0) :
    ((a : ℚ) / b).num.natAbs ≤ a.natAbs ∧
      ((a : ℚ) / b).den ≤ b.natAbs := by
  obtain ⟨c, ha, hd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a hb
  have hc : c ≠ 0 := by
    intro h
    exact hb (by simpa [h] using hd)
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  constructor
  · calc
      _ ≤ c.natAbs * ((a : ℚ) / b).num.natAbs := Nat.le_mul_of_pos_left _ hcpos
      _ = a.natAbs := by simpa only [Int.natAbs_mul] using congrArg Int.natAbs ha.symm
  · calc
      _ ≤ c.natAbs * ((a : ℚ) / b).den := Nat.le_mul_of_pos_left _ hcpos
      _ = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hd.symm

theorem rationalHeightLE_fraction (a b : ℤ) (hb : b ≠ 0)
    {H : ℕ} (haH : a.natAbs ≤ H) (hbH : b.natAbs ≤ H) :
    RationalHeightLE ((a : ℚ) / b) H :=
  ⟨(rational_fraction_entries_le a b hb).1.trans haH,
    (rational_fraction_entries_le a b hb).2.trans hbH⟩

section Array

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def arrayDenominator (q : ι → ℚ) : ℕ := ∏ i, (q i).den

def clearedArray (q : ι → ℚ) (i : ι) : ℤ :=
  (q i).num * (∏ j ∈ Finset.univ.erase i, (q j).den : ℕ)

omit [DecidableEq ι] in
theorem arrayDenominator_pos (q : ι → ℚ) : 0 < arrayDenominator q :=
  Finset.prod_pos fun i _ => (q i).den_pos

omit [DecidableEq ι] in
theorem arrayDenominator_le (q : ι → ℚ) {H : ℕ}
    (hq : ∀ i, (q i).den ≤ H) :
    arrayDenominator q ≤ H ^ Fintype.card ι := by
  exact (Finset.prod_le_prod' fun i _ => hq i).trans_eq (by simp)

theorem arrayDenominator_eq (q : ι → ℚ) (i : ι) :
    arrayDenominator q = (q i).den * ∏ j ∈ Finset.univ.erase i, (q j).den := by
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem clearedArray_cast (q : ι → ℚ) (i : ι) :
    (clearedArray q i : ℚ) = (arrayDenominator q : ℚ) * q i := by
  rw [arrayDenominator_eq q i]
  have hq := Rat.num_div_den (q i)
  have hd : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  dsimp only [clearedArray]
  push_cast
  conv_rhs => rhs; rw [← hq]
  field_simp

theorem clearedArray_natAbs_le (q : ι → ℚ) {H : ℕ}
    (hq : ∀ i, RationalHeightLE (q i) H) (i : ι) :
    (clearedArray q i).natAbs ≤ H ^ Fintype.card ι := by
  have hprod : (∏ j ∈ Finset.univ.erase i, (q j).den) ≤
      H ^ (Finset.univ.erase i).card := by
    exact (Finset.prod_le_prod' fun j _ => (hq j).2).trans_eq (by simp)
  have hcard : (Finset.univ.erase i).card + 1 = Fintype.card ι := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ i)
  calc
    (clearedArray q i).natAbs =
        (q i).num.natAbs * ∏ j ∈ Finset.univ.erase i, (q j).den := by
      simp only [clearedArray, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ H * H ^ (Finset.univ.erase i).card := Nat.mul_le_mul (hq i).1 hprod
    _ = H ^ Fintype.card ι := by rw [← hcard, pow_succ, mul_comm]

theorem exists_bounded_integer_array (q : ι → ℚ) {H : ℕ}
    (hq : ∀ i, RationalHeightLE (q i) H) :
    ∃ D : ℕ, 0 < D ∧ D ≤ H ^ Fintype.card ι ∧
      ∃ a : ι → ℤ, (∀ i, (a i : ℚ) = (D : ℚ) * q i) ∧
        ∀ i, (a i).natAbs ≤ H ^ Fintype.card ι :=
  ⟨arrayDenominator q, arrayDenominator_pos q,
    arrayDenominator_le q (fun i => (hq i).2), clearedArray q,
    clearedArray_cast q, clearedArray_natAbs_le q hq⟩

end Array

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integer_det_natAbs_le (A : Matrix ι ι ℤ) {H : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ H) :
    A.det.natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  have h := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := (H : ℤ))
    (fun i j => show |A i j| ≤ (H : ℤ) from by
      simpa only [← Int.natCast_natAbs] using (show
        ((A i j).natAbs : ℤ) ≤ (H : ℤ) from by exact_mod_cast hA i j))
  change |A.det| ≤ (Fintype.card ι).factorial • (H : ℤ) ^ Fintype.card ι at h
  rw [← Int.natCast_natAbs, nsmul_eq_mul] at h
  exact_mod_cast h

theorem integer_cramer_natAbs_le (A : Matrix ι ι ℤ) (b : ι → ℤ) {H : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H) (i : ι) :
    (A.cramer b i).natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  rw [Matrix.cramer_apply]
  apply integer_det_natAbs_le
  intro j k
  rw [Matrix.updateCol_apply]
  split
  · exact hb j
  · exact hA j k

def rationalCramerSolution (A : Matrix ι ι ℚ) (b : ι → ℚ) : ι → ℚ :=
  A.det⁻¹ • A.cramer b

theorem rationalCramerSolution_solves (A : Matrix ι ι ℚ) (b : ι → ℚ)
    (hA : A.det ≠ 0) : A *ᵥ rationalCramerSolution A b = b := by
  rw [rationalCramerSolution, Matrix.mulVec_smul, Matrix.mulVec_cramer,
    smul_smul, inv_mul_cancel₀ hA, one_smul]

theorem rationalCramerSolution_unique (A : Matrix ι ι ℚ) (b x : ι → ℚ)
    (hA : A.det ≠ 0) (hx : A *ᵥ x = b) : x = rationalCramerSolution A b := by
  apply Matrix.mulVec_injective_of_isUnit (A.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hA))
  exact hx.trans (rationalCramerSolution_solves A b hA).symm

theorem integerCramerSolution_apply (A : Matrix ι ι ℤ) (b : ι → ℤ) (i : ι) :
    rationalCramerSolution (A.map (Int.castRingHom ℚ)) (fun j => (b j : ℚ)) i =
      (A.cramer b i : ℚ) / (A.det : ℚ) := by
  have hdet : (A.map (Int.castRingHom ℚ)).det = (A.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det A).symm
  have hnum : (A.map (Int.castRingHom ℚ)).cramer (fun j => (b j : ℚ)) i =
      (A.cramer b i : ℚ) := by
    rw [Matrix.cramer_apply, Matrix.cramer_apply]
    have h := ((Int.castRingHom ℚ).map_det (A.updateCol i b)).symm
    change ((A.updateCol i b).map (Int.castRingHom ℚ)).det = _ at h
    rw [Matrix.map_updateCol] at h
    exact h
  simp only [rationalCramerSolution, Pi.smul_apply, smul_eq_mul, hdet, hnum,
    div_eq_mul_inv, mul_comm]

theorem integerCramerSolution_height (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (hdet : A.det ≠ 0) {H : ℕ} (hA : ∀ i j, (A i j).natAbs ≤ H)
    (hb : ∀ i, (b i).natAbs ≤ H) (i : ι) :
    RationalHeightLE
      (rationalCramerSolution (A.map (Int.castRingHom ℚ)) (fun j => (b j : ℚ)) i)
      ((Fintype.card ι).factorial * H ^ Fintype.card ι) := by
  rw [integerCramerSolution_apply]
  exact rationalHeightLE_fraction _ _ hdet (integer_cramer_natAbs_le A b hA hb i)
    (integer_det_natAbs_le A hA)

theorem exists_bounded_integer_system_solution (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (hdet : A.det ≠ 0) {H : ℕ} (hA : ∀ i j, (A i j).natAbs ≤ H)
    (hb : ∀ i, (b i).natAbs ≤ H) :
    ∃ x : ι → ℚ, (A.map (Int.castRingHom ℚ)) *ᵥ x = (fun i => (b i : ℚ)) ∧
      ∀ i, RationalHeightLE (x i)
        ((Fintype.card ι).factorial * H ^ Fintype.card ι) := by
  refine ⟨rationalCramerSolution _ _, rationalCramerSolution_solves _ _ ?_,
    integerCramerSolution_height A b hdet hA hb⟩
  have h : (A.map (Int.castRingHom ℚ)).det = (A.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det A).symm
  rw [h]
  exact_mod_cast hdet

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

def rationalSolveHeight (r H : ℕ) : ℕ :=
  r.factorial * (H ^ (r * r + r)) ^ r

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_bounded_rational_system_solution (A : Matrix ι ι ℚ) (b : ι → ℚ)
    (hdet : A.det ≠ 0) {H : ℕ} (hA : ∀ i j, RationalHeightLE (A i j) H)
    (hb : ∀ i, RationalHeightLE (b i) H) :
    ∃ x : ι → ℚ, A *ᵥ x = b ∧
      ∀ i, RationalHeightLE (x i) (rationalSolveHeight (Fintype.card ι) H) := by
  let q : (ι × ι) ⊕ ι → ℚ := Sum.elim (fun p => A p.1 p.2) b
  have hq : ∀ u, RationalHeightLE (q u) H := by
    intro u
    cases u with
    | inl p => exact hA p.1 p.2
    | inr i => exact hb i
  obtain ⟨D, hDpos, _, a, ha, hbound⟩ := exists_bounded_integer_array q hq
  let Z : Matrix ι ι ℤ := fun i j => a (.inl (i, j))
  let c : ι → ℤ := fun i => a (.inr i)
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hZ : Z.map (Int.castRingHom ℚ) = (D : ℚ) • A := by
    ext i j
    exact ha (.inl (i, j))
  have hc : (fun i => (c i : ℚ)) = (D : ℚ) • b := by
    funext i
    exact ha (.inr i)
  have hZdet : Z.det ≠ 0 := by
    have hcast : (Z.det : ℚ) = (D : ℚ) ^ Fintype.card ι * A.det := by
      calc
        (Z.det : ℚ) = (Z.map (Int.castRingHom ℚ)).det :=
          (Int.castRingHom ℚ).map_det Z
        _ = _ := by rw [hZ, Matrix.det_smul]
    have hn := mul_ne_zero (pow_ne_zero (Fintype.card ι) hD) hdet
    rw [← hcast] at hn
    exact_mod_cast hn
  have hZA : ∀ i j, (Z i j).natAbs ≤ H ^ (Fintype.card ι * Fintype.card ι +
      Fintype.card ι) := by
    intro i j
    simpa only [Fintype.card_sum, Fintype.card_prod] using hbound (.inl (i, j))
  have hcA : ∀ i, (c i).natAbs ≤ H ^ (Fintype.card ι * Fintype.card ι +
      Fintype.card ι) := by
    intro i
    simpa only [Fintype.card_sum, Fintype.card_prod] using hbound (.inr i)
  obtain ⟨x, hx, hxH⟩ := exists_bounded_integer_system_solution Z c hZdet hZA hcA
  refine ⟨x, ?_, hxH⟩
  rw [hZ, hc, Matrix.smul_mulVec] at hx
  funext i
  have hi := congrFun hx i
  change (D : ℚ) * (A *ᵥ x) i = (D : ℚ) * b i at hi
  exact mul_left_cancel₀ hD hi

theorem rationalCramerSolution_height (A : Matrix ι ι ℚ) (b : ι → ℚ)
    (hdet : A.det ≠ 0) {H : ℕ} (hA : ∀ i j, RationalHeightLE (A i j) H)
    (hb : ∀ i, RationalHeightLE (b i) H) (i : ι) :
    RationalHeightLE (rationalCramerSolution A b i)
      (rationalSolveHeight (Fintype.card ι) H) := by
  obtain ⟨x, hx, hheight⟩ := exists_bounded_rational_system_solution A b hdet hA hb
  rw [← rationalCramerSolution_unique A b x hdet hx]
  exact hheight i

theorem rationalHeightLE_zero {H : ℕ} (hH : 1 ≤ H) : RationalHeightLE 0 H := by
  exact ⟨by simp, by simpa using hH⟩

theorem rationalHeightLE_one {H : ℕ} (hH : 1 ≤ H) : RationalHeightLE 1 H := by
  exact ⟨by simpa using hH, by simpa using hH⟩

theorem exists_bounded_rational_right_inverse (A : Matrix ι ι ℚ) (hdet : A.det ≠ 0)
    {H : ℕ} (hH : 1 ≤ H) (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ B : Matrix ι ι ℚ, A * B = 1 ∧
      ∀ i j, RationalHeightLE (B i j) (rationalSolveHeight (Fintype.card ι) H) := by
  let B : Matrix ι ι ℚ := fun i j => rationalCramerSolution A (Pi.single j 1) i
  refine ⟨B, ?_, ?_⟩
  · ext i j
    have h := congrFun (rationalCramerSolution_solves A (Pi.single j 1) hdet) i
    change (A *ᵥ rationalCramerSolution A (Pi.single j 1)) i = (1 : Matrix ι ι ℚ) i j
    simpa only [Pi.single_apply, Matrix.one_apply, eq_comm] using h
  · intro i j
    apply rationalCramerSolution_height A (Pi.single j 1) hdet hA
    intro k
    by_cases hkj : k = j
    · simpa [Pi.single_apply, hkj] using rationalHeightLE_one hH
    · simpa [Pi.single_apply, hkj, Ne.symm hkj] using rationalHeightLE_zero hH

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

theorem RationalHeightLE.mul {q r : ℚ} {H K : ℕ}
    (hq : RationalHeightLE q H) (hr : RationalHeightLE r K) :
    RationalHeightLE (q * r) (H * K) := by
  have hd : (q.den : ℤ) * r.den ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast q.den_ne_zero) (by exact_mod_cast r.den_ne_zero)
  have heq : q * r = ((q.num * r.num : ℤ) : ℚ) / ((q.den : ℤ) * r.den : ℤ) := by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  rw [heq]
  apply rationalHeightLE_fraction _ _ hd
  · simpa only [Int.natAbs_mul] using Nat.mul_le_mul hq.1 hr.1
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Nat.mul_le_mul hq.2 hr.2

theorem rationalHeightLE_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℚ) {H : ℕ} (hq : ∀ i, RationalHeightLE (q i) H) :
    RationalHeightLE (∑ i, q i) ((Fintype.card ι + 1) * H ^ Fintype.card ι) := by
  obtain ⟨D, hDpos, hD, a, ha, hbound⟩ := exists_bounded_integer_array q hq
  have hsum : ((∑ i, a i : ℤ) : ℚ) = (D : ℚ) * ∑ i, q i := by
    push_cast
    simp_rw [ha]
    rw [Finset.mul_sum]
  have heq : (∑ i, q i) = ((∑ i, a i : ℤ) : ℚ) / (D : ℤ) := by
    apply (eq_div_iff (by exact_mod_cast hDpos.ne')).mpr
    simpa only [Int.cast_natCast, mul_comm] using hsum.symm
  rw [heq]
  apply rationalHeightLE_fraction _ _ (by exact_mod_cast hDpos.ne')
  · calc
      _ ≤ ∑ i, (a i).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _ : ι, H ^ Fintype.card ι := Finset.sum_le_sum fun i _ => hbound i
      _ = Fintype.card ι * H ^ Fintype.card ι := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · simp only [Int.natAbs_natCast]
    exact hD.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in

theorem exists_nonsingular_columns (A : Matrix ι κ ℚ)
    (hA : Function.Surjective A.mulVec) :
    ∃ c : ι → κ, Function.Injective c ∧ (A.submatrix id c).det ≠ 0 := by
  classical
  have hspan : Submodule.span ℚ (Set.range A.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact hA
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range A.col)
  rw [hspan, finrank_top, Module.finrank_pi] at hex
  obtain ⟨v, hv, _, hli⟩ := hex
  choose f hf using hv
  let e := Fintype.equivFin ι
  let c : ι → κ := fun i => f (e i)
  have hcol : (A.submatrix id c).col = fun i => v (e i) := by
    funext i
    exact hf (e i)
  have hcols : LinearIndependent ℚ (A.submatrix id c).col := by
    rw [hcol]
    exact hli.comp e e.injective
  refine ⟨c, ?_, ?_⟩
  · intro i j hij
    apply hcols.injective
    change A.col (c i) = A.col (c j)
    rw [hij]
  · exact (isUnit_iff_ne_zero.mp
      ((A.submatrix id c).isUnit_iff_isUnit_det.mp
        (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)))

def extendRows (c : ι → κ) (B : Matrix ι ι ℚ) : Matrix κ ι ℚ :=
  fun k j => ∑ i, if c i = k then B i j else 0

omit [Fintype κ] in
theorem extendRows_apply (c : ι → κ) (hc : Function.Injective c)
    (B : Matrix ι ι ℚ) (i j : ι) : extendRows c B (c i) j = B i j := by
  simp only [extendRows, hc.eq_iff]
  simp

omit [DecidableEq ι] [Fintype κ] in
theorem extendRows_apply_of_not_mem (c : ι → κ) (B : Matrix ι ι ℚ)
    (k : κ) (hk : k ∉ Set.range c) (j : ι) : extendRows c B k j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (fun h => hk ⟨i, h⟩)

omit [DecidableEq ι] in
theorem mul_extendRows (A : Matrix ι κ ℚ) (c : ι → κ) (B : Matrix ι ι ℚ) :
    A * extendRows c B = A.submatrix id c * B := by
  ext r j
  change (∑ k, A r k * ∑ i, if c i = k then B i j else 0) =
    ∑ i, A r (c i) * B i j
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite, mul_zero]
  simp

theorem rationalSolveHeight_pos (r : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    0 < rationalSolveHeight r H := by
  have hHpos : 0 < H := Nat.zero_lt_one.trans_le hH
  unfold rationalSolveHeight
  positivity

theorem exists_bounded_rational_section (A : Matrix ι κ ℚ)
    (hsurj : Function.Surjective A.mulVec) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ S : Matrix κ ι ℚ, A * S = 1 ∧
      ∀ i j, RationalHeightLE (S i j) (rationalSolveHeight (Fintype.card ι) H) := by
  obtain ⟨c, hc, hdet⟩ := exists_nonsingular_columns A hsurj
  obtain ⟨B, hB, hBH⟩ := exists_bounded_rational_right_inverse (A.submatrix id c) hdet
    hH (fun i j => hA i (c j))
  refine ⟨extendRows c B, ?_, ?_⟩
  · rw [mul_extendRows, hB]
  · intro k j
    by_cases hk : k ∈ Set.range c
    · obtain ⟨i, rfl⟩ := hk
      rw [extendRows_apply c hc]
      exact hBH i j
    · rw [extendRows_apply_of_not_mem c B k hk]
      exact rationalHeightLE_zero (rationalSolveHeight_pos _ hH)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rational_sum_cost_le_exp (m H : ℕ) {p : ℝ} (hp : 0 ≤ p) (a c : ℕ)
    (hH : (H : ℝ) ≤ Real.exp ((p + 2) ^ a)) (hm : (m : ℝ) ≤ (p + 2) ^ c) :
    (((m + 1) * H ^ m : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (a + c + 1)) := by
  have hpower := pow_le_pow_left₀ (Nat.cast_nonneg H) hH m
  rw [← Real.exp_nat_mul] at hpower
  have hone : 1 + (p + 2) ^ a ≤ (p + 2) ^ (a + 1) := by
    have ha : (1 : ℝ) ≤ (p + 2) ^ a := one_le_pow₀ (by linarith)
    calc
      _ ≤ 2 * (p + 2) ^ a := by linarith
      _ ≤ (p + 2) * (p + 2) ^ a :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  push_cast
  calc
    _ ≤ Real.exp m * Real.exp ((m : ℝ) * (p + 2) ^ a) :=
      mul_le_mul (Real.add_one_le_exp m) hpower (by positivity) (by positivity)
    _ = Real.exp ((m : ℝ) * (1 + (p + 2) ^ a)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((p + 2) ^ c * (p + 2) ^ (a + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul hm hone (by positivity) (by positivity))
    _ = _ := by rw [← pow_add]; congr 2; omega

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem mulVec_surjective_of_independent_rows (A : Matrix ι κ ℚ)
    (hA : LinearIndependent ℚ A.row) : Function.Surjective A.mulVec := by
  change Function.Surjective A.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change A.rank = Module.finrank ℚ (ι → ℚ)
  rw [hA.rank_matrix, Module.finrank_pi]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem factorial_le_exp_sq (r : ℕ) :
    (r.factorial : ℝ) ≤ Real.exp ((r : ℝ) ^ 2) := by
  calc
    (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    _ ≤ (Real.exp r) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp r)) r
    _ = Real.exp ((r : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem rationalSolveHeight_le_exp (r H : ℕ) {p : ℝ} (hH : (H : ℝ) ≤ Real.exp p) :
    (rationalSolveHeight r H : ℝ) ≤
      Real.exp ((r : ℝ) ^ 2 + p * ((r : ℝ) ^ 3 + (r : ℝ) ^ 2)) := by
  have hpower : (((H : ℝ) ^ (r * r + r)) ^ r) ≤
      Real.exp (p * ((r : ℝ) ^ 3 + (r : ℝ) ^ 2)) := by
    calc
      _ ≤ ((Real.exp p) ^ (r * r + r)) ^ r := by gcongr
      _ = _ := by rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  unfold rationalSolveHeight
  push_cast
  calc
    _ ≤ Real.exp ((r : ℝ) ^ 2) *
        Real.exp (p * ((r : ℝ) ^ 3 + (r : ℝ) ^ 2)) :=
      mul_le_mul (factorial_le_exp_sq r) hpower (by positivity) (by positivity)
    _ = _ := (Real.exp_add _ _).symm

theorem rationalSolveHeight_le_budget (r H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hr : (r : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (rationalSolveHeight r H : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  apply (rationalSolveHeight_le_exp r H hH).trans
  apply Real.exp_le_exp.mpr
  calc
    (r : ℝ) ^ 2 + p * ((r : ℝ) ^ 3 + (r : ℝ) ^ 2) ≤
        p ^ 2 + p * (p ^ 3 + p ^ 2) := by gcongr
    _ ≤ (p + 2) ^ 5 := by
      have h : 0 ≤ p ^ 5 + 9 * p ^ 4 + 39 * p ^ 3 + 79 * p ^ 2 + 80 * p + 32 := by
        positivity
      nlinarith

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped ENNReal

variable {G : Type*} [Group G] [PseudoEMetricSpace G]

noncomputable def rightCosetEDist (Γ : Subgroup G) (x y : G) : ℝ≥0∞ :=
  ⨅ γ : Γ, edist x (y * γ)

theorem rightCosetEDist_le (Γ : Subgroup G) (x y : G) :
    rightCosetEDist Γ x y ≤ edist x y := by
  unfold rightCosetEDist
  exact iInf_le_of_le (1 : Γ) (by simp)

@[simp] theorem rightCosetEDist_self (Γ : Subgroup G) (x : G) : rightCosetEDist Γ x x = 0 :=
  le_antisymm ((rightCosetEDist_le Γ x x).trans_eq (edist_self x)) bot_le

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem rightCosetEDist_comm (Γ : Subgroup G) (x y : G) :
    rightCosetEDist Γ x y = rightCosetEDist Γ y x := by
  have h : ∀ a b : G, rightCosetEDist Γ a b ≤ rightCosetEDist Γ b a := by
    intro a b
    apply le_iInf
    intro γ
    apply (iInf_le (fun δ : Γ => edist a (b * δ)) γ⁻¹).trans_eq
    rw [← edist_mul_right a (b * (γ⁻¹ : Γ)) (γ : G)]
    simp only [Subgroup.coe_inv, inv_mul_cancel_right, edist_comm]
  exact le_antisymm (h x y) (h y x)

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem rightCosetEDist_mul_right (Γ : Subgroup G) (x y : G) (δ : Γ) :
    rightCosetEDist Γ x (y * δ) = rightCosetEDist Γ x y := by
  apply le_antisymm
  · apply le_iInf
    intro γ
    apply (iInf_le (fun a : Γ => edist x (y * δ * a)) (δ⁻¹ * γ)).trans_eq
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left]
  · apply le_iInf
    intro γ
    apply (iInf_le (fun a : Γ => edist x (y * a)) (δ * γ)).trans_eq
    simp only [Subgroup.coe_mul, mul_assoc]

theorem rightCosetEDist_mul_left (Γ : Subgroup G) (x y : G) (δ : Γ) :
    rightCosetEDist Γ (x * δ) y = rightCosetEDist Γ x y := by
  rw [rightCosetEDist_comm, rightCosetEDist_mul_right, rightCosetEDist_comm]

theorem rightCosetEDist_triangle (Γ : Subgroup G) (x y z : G) :
    rightCosetEDist Γ x z ≤ rightCosetEDist Γ x y + rightCosetEDist Γ y z := by
  apply ENNReal.le_iInf_add_iInf
  intro a b
  apply (iInf_le (fun γ : Γ => edist x (z * γ)) (b * a)).trans
  calc
    edist x (z * ↑(b * a)) ≤ edist x (y * a) + edist (y * a) (z * ↑(b * a)) :=
      edist_triangle _ _ _
    _ = edist x (y * a) + edist y (z * b) := by
      simp only [Subgroup.coe_mul, ← mul_assoc, edist_mul_right]

theorem rightCosetEDist_rel (Γ : Subgroup G) {x x' y y' : G}
    (hx : QuotientGroup.leftRel Γ x x') (hy : QuotientGroup.leftRel Γ y y') :
    rightCosetEDist Γ x y = rightCosetEDist Γ x' y' := by
  let a : Γ := ⟨x⁻¹ * x', QuotientGroup.leftRel_apply.mp hx⟩
  let b : Γ := ⟨y⁻¹ * y', QuotientGroup.leftRel_apply.mp hy⟩
  have ha : x * a = x' := by simp only [a, mul_inv_cancel_left]
  have hb : y * b = y' := by simp only [b, mul_inv_cancel_left]
  rw [← ha, ← hb, rightCosetEDist_mul_left, rightCosetEDist_mul_right]

noncomputable def quotientRightEDist (Γ : Subgroup G) : (G ⧸ Γ) → (G ⧸ Γ) → ℝ≥0∞ :=
  Quotient.lift₂ (rightCosetEDist Γ) (fun _ _ _ _ hx hy => rightCosetEDist_rel Γ hx hy)

@[simp] theorem quotientRightEDist_self (Γ : Subgroup G) (x : G ⧸ Γ) :
    quotientRightEDist Γ x x = 0 :=
  Quotient.inductionOn x (rightCosetEDist_self Γ)

theorem quotientRightEDist_comm (Γ : Subgroup G) (x y : G ⧸ Γ) :
    quotientRightEDist Γ x y = quotientRightEDist Γ y x :=
  Quotient.inductionOn₂ x y (rightCosetEDist_comm Γ)

theorem quotientRightEDist_triangle (Γ : Subgroup G) (x y z : G ⧸ Γ) :
    quotientRightEDist Γ x z ≤ quotientRightEDist Γ x y + quotientRightEDist Γ y z :=
  Quotient.inductionOn₃ x y z (rightCosetEDist_triangle Γ)

theorem quotientRightEDist_mk_le (Γ : Subgroup G) (x y : G) :
    quotientRightEDist Γ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ edist x y :=
  rightCosetEDist_le Γ x y

omit [PseudoEMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] in
theorem quotient_mk_mul_mem (Γ : Subgroup G) (x : G) (γ : Γ) :
    (QuotientGroup.mk (x * γ) : G ⧸ Γ) = QuotientGroup.mk x := by
  apply Eq.symm
  apply QuotientGroup.eq.mpr
  simpa only [inv_mul_cancel_left] using γ.property

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Set
open scoped ENNReal Topology

variable {G : Type*} [Group G] [PseudoEMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

theorem quotientRightEDist_image_eball (Γ : Subgroup G) (x : G) (r : ℝ≥0∞) :
    (QuotientGroup.mk : G → G ⧸ Γ) '' Metric.eball x r =
      {y | quotientRightEDist Γ (QuotientGroup.mk x) y < r} := by
  ext y
  induction y using Quotient.inductionOn with
  | h y =>
    constructor
    · rintro ⟨w, hw, hwq⟩
      change (QuotientGroup.mk w : G ⧸ Γ) = QuotientGroup.mk y at hwq
      change quotientRightEDist Γ (QuotientGroup.mk x) (QuotientGroup.mk y) < r
      rw [← hwq]
      apply (quotientRightEDist_mk_le Γ x w).trans_lt
      simpa only [Metric.mem_eball, edist_comm] using hw
    · intro hy
      change (⨅ γ : Γ, edist x (y * γ)) < r at hy
      obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hy
      refine ⟨y * γ, ?_, quotient_mk_mul_mem Γ y γ⟩
      simpa only [Metric.mem_eball, edist_comm] using hγ

variable [IsTopologicalGroup G]

theorem quotientRightEDist_nhds_basis (Γ : Subgroup G) (x : G ⧸ Γ) :
    (𝓝 x).HasBasis (fun r : ℝ≥0∞ => 0 < r) (fun r => {y | quotientRightEDist Γ x y < r}) := by
  induction x using Quotient.inductionOn with
  | h x =>
    rw [QuotientGroup.nhds_eq]
    simpa only [quotientRightEDist_image_eball] using
      (Metric.nhds_basis_eball (x := x)).map (QuotientGroup.mk : G → G ⧸ Γ)

noncomputable abbrev rightCosetPseudoEMetricSpace (Γ : Subgroup G) : PseudoEMetricSpace (G ⧸ Γ) :=
  PseudoEMetricSpace.ofEDistOfTopology (quotientRightEDist Γ)
    (quotientRightEDist_self Γ) (quotientRightEDist_comm Γ) (quotientRightEDist_triangle Γ)
    (quotientRightEDist_nhds_basis Γ)

noncomputable abbrev rightCosetEMetricSpace (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) :
    EMetricSpace (G ⧸ Γ) := by
  letI := rightCosetPseudoEMetricSpace Γ
  letI := hΓ
  exact EMetricSpace.ofT0PseudoEMetricSpace (G ⧸ Γ)

end Erdos3

namespace Erdos3

open Set

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [IsTopologicalGroup G]

noncomputable abbrev rightCosetMetricSpace (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) :
    MetricSpace (G ⧸ Γ) := by
  letI := rightCosetEMetricSpace Γ hΓ
  apply EMetricSpace.toMetricSpace
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact ne_top_of_le_ne_top (edist_ne_top x y) (quotientRightEDist_mk_le Γ x y)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal ENNReal

variable {G H : Type*} [Group G] [Group H]

def cosetMap (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H) (hφ : Γ ≤ Λ.comap φ) :
    (G ⧸ Γ) → (H ⧸ Λ) :=
  Quotient.map φ (fun {a b} h => by
    apply QuotientGroup.leftRel_apply.mpr
    have hm := hφ (QuotientGroup.leftRel_apply.mp h)
    simpa only [Subgroup.mem_comap, map_mul, map_inv] using hm)

variable [PseudoEMetricSpace G] [PseudoEMetricSpace H]

theorem rightCosetEDist_map_le (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H)
    (hφ : Γ ≤ Λ.comap φ) {C : ℝ≥0} (hLip : LipschitzWith C φ) (x y : G) :
    rightCosetEDist Λ (φ x) (φ y) ≤ C * rightCosetEDist Γ x y := by
  unfold rightCosetEDist
  rw [ENNReal.mul_iInf (by simp)]
  apply le_iInf
  intro γ
  let δ : Λ := ⟨φ γ, hφ γ.property⟩
  calc
    (⨅ a : Λ, edist (φ x) (φ y * a)) ≤ edist (φ x) (φ y * δ) := iInf_le _ δ
    _ = edist (φ x) (φ (y * γ)) := by simp only [δ, map_mul]
    _ ≤ C * edist x (y * γ) := hLip x (y * γ)

variable [IsIsometricSMul Gᵐᵒᵖ G] [IsIsometricSMul Hᵐᵒᵖ H]

theorem quotientRightEDist_map_le (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H)
    (hφ : Γ ≤ Λ.comap φ) {C : ℝ≥0} (hLip : LipschitzWith C φ) (x y : G ⧸ Γ) :
    quotientRightEDist Λ (cosetMap Γ Λ φ hφ x) (cosetMap Γ Λ φ hφ y) ≤
      C * quotientRightEDist Γ x y :=
  Quotient.inductionOn₂ x y (rightCosetEDist_map_le Γ Λ φ hφ hLip)

end Erdos3

namespace Erdos3

open scoped NNReal

variable {G H : Type*} [Group G] [Group H] [MetricSpace G] [MetricSpace H]
  [IsIsometricSMul Gᵐᵒᵖ G] [IsIsometricSMul Hᵐᵒᵖ H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem lipschitz_cosetMap (Γ : Subgroup G) (Λ : Subgroup H)
    (hΓ : IsClosed (Γ : Set G)) (hΛ : IsClosed (Λ : Set H))
    (φ : G →* H) (hφ : Γ ≤ Λ.comap φ) {C : ℝ≥0} (hLip : LipschitzWith C φ) :
    letI := rightCosetMetricSpace Γ hΓ
    letI := rightCosetMetricSpace Λ hΛ
    LipschitzWith C (cosetMap Γ Λ φ hφ) := by
  let := rightCosetMetricSpace Γ hΓ
  let := rightCosetMetricSpace Λ hΛ
  intro x y
  exact quotientRightEDist_map_le Γ Λ φ hφ hLip x y

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Set

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
  [IsTopologicalGroup G]

theorem rightCosetMetricSpace_image_ball (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G))
    (g : G) (r : ℝ) :
    letI := rightCosetMetricSpace Γ hΓ
    (QuotientGroup.mk : G → G ⧸ Γ) '' Metric.ball g r =
      Metric.ball (QuotientGroup.mk g) r := by
  let := rightCosetMetricSpace Γ hΓ
  have h := quotientRightEDist_image_eball Γ g (ENNReal.ofReal r)
  change (QuotientGroup.mk : G → G ⧸ Γ) '' Metric.eball g (ENNReal.ofReal r) =
    {y | edist (QuotientGroup.mk g : G ⧸ Γ) y < ENNReal.ofReal r} at h
  have h' : (QuotientGroup.mk : G → G ⧸ Γ) '' Metric.eball g (ENNReal.ofReal r) =
      Metric.eball (QuotientGroup.mk g) (ENNReal.ofReal r) := h.trans (by
    ext y
    simp only [mem_ofPred_eq, Metric.mem_eball, edist_comm])
  simpa only [Metric.eball_ofReal] using h'

theorem rightCosetMetricSpace_exists_lift (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G))
    (g : G) (r : ℝ) :
    letI := rightCosetMetricSpace Γ hΓ
    ∀ x : G ⧸ Γ, dist x (QuotientGroup.mk g) < r →
      ∃ h : G, dist h g < r ∧ (QuotientGroup.mk h : G ⧸ Γ) = x := by
  let := rightCosetMetricSpace Γ hΓ
  intro x hx
  have hx' : x ∈ Metric.ball (QuotientGroup.mk g : G ⧸ Γ) r := hx
  rw [← rightCosetMetricSpace_image_ball Γ hΓ g r] at hx'
  exact hx'

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open PowerSeries

/- Adapted from Mathlib/RingTheory/PowerSeries/Substitution.lean at d13f23b723b8,
   eq_substInvOfIsUnit_of_subst_eq_X and subst_eq_X_of_subst_eq_X (Apache-2.0). -/
private theorem rightInverse (P : PowerSeries ℚ) (hP : P.constantCoeff = 0)
    (hP' : IsUnit (P.coeff 1)) {Q : PowerSeries ℚ} (hQ : HasSubst Q) (hPQ : P.subst Q = X) :
    Q.subst P = X := by
  have eqInv : Q = P.substInvOfIsUnit hP' := calc
    _ = PowerSeries.subst Q X := (subst_X hQ).symm
    _ = _ := by
      rw [← P.subst_substInvOfIsUnit_left hP hP',
        subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hP) hQ _, hPQ, X_subst _]
  rw [eqInv, P.subst_substInvOfIsUnit_left hP hP']

theorem formalSeries_eq_of_derivative_eq {f g : PowerSeries ℚ}
    (hd : derivative ℚ f = derivative ℚ g) (hc : constantCoeff f = constantCoeff g) :
    f = g := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
  | succ n =>
    have h := congrArg (coeff n) hd
    simp only [coeff_derivative] at h
    exact mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) h

theorem formal_log_derivative_mul : derivative ℚ (log ℚ) * (1 + X) = (1 : PowerSeries ℚ) := by
  rw [deriv_log, mul_add, mul_one]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_add, coeff_succ_mul_X, coeff_mk, coeff_one, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ite_false, pow_succ]
    simp

theorem formal_log_derivative_subst {f : PowerSeries ℚ} (hf : HasSubst f) :
    (derivative ℚ (log ℚ)).subst f * (1 + f) = 1 := by
  have h := congrArg (substAlgHom hf) formal_log_derivative_mul
  simpa only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] using h

theorem formal_log_exp : (log ℚ).subst (exp ℚ - 1) = (X : PowerSeries ℚ) := by
  apply formalSeries_eq_of_derivative_eq
  · rw [derivative_subst HasSubst.exp_sub_one, derivative_X]
    have hd : derivative ℚ (exp ℚ - 1) = exp ℚ := by simp [derivative_exp]
    rw [hd]
    have hadd : (1 : PowerSeries ℚ) + (exp ℚ - 1) = exp ℚ := by abel
    simpa only [hadd] using
      formal_log_derivative_subst (f := exp ℚ - 1) HasSubst.exp_sub_one
  · have h := constantCoeff_logOf (f := exp ℚ) constantCoeff_exp
    simpa only [logOf_eq, constantCoeff_X] using h

theorem formal_exp_sub_one_log : (exp ℚ - 1).subst (log ℚ) = (X : PowerSeries ℚ) := by
  apply rightInverse (log ℚ) constantCoeff_log
    (by rw [coeff_one_log]; exact isUnit_one) HasSubst.exp_sub_one
  exact formal_log_exp

theorem formal_exp_log : (exp ℚ).subst (log ℚ) = (1 + X : PowerSeries ℚ) := by
  have h := formal_exp_sub_one_log
  rw [subst_sub HasSubst.log] at h
  have hone : (1 : PowerSeries ℚ).subst (log ℚ) = 1 := by
    rw [← coe_substAlgHom HasSubst.log, map_one]
  rw [hone] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

def truncatedSeriesCon (A : Type*) [Ring A] (s : ℕ) : RingCon (PowerSeries A) where
  r f g := ∀ n, n ≤ s → PowerSeries.coeff n f = PowerSeries.coeff n g
  iseqv := ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm,
    fun h₁ h₂ n hn => (h₁ n hn).trans (h₂ n hn)⟩
  add' hf hg n hn := by rw [map_add, map_add, hf n hn, hg n hn]
  mul' hf hg n hn := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [hf ij.1 (by omega), hg ij.2 (by omega)]

abbrev TruncatedSeries (A : Type*) [Ring A] (s : ℕ) := (truncatedSeriesCon A s).Quotient

noncomputable def truncatedSeriesMk (s : ℕ) : PowerSeries A →ₐ[ℚ] TruncatedSeries A s :=
  (truncatedSeriesCon A s).mkₐ ℚ

theorem truncatedSeriesMk_surjective (s : ℕ) :
    Function.Surjective (truncatedSeriesMk (A := A) s) :=
  (truncatedSeriesCon A s).mkₐ_surjective

theorem truncatedSeriesMk_eq_iff (s : ℕ) (f g : PowerSeries A) :
    truncatedSeriesMk s f = truncatedSeriesMk s g ↔
      ∀ n, n ≤ s → PowerSeries.coeff n f = PowerSeries.coeff n g :=
  (truncatedSeriesCon A s).eq

noncomputable def truncatedSeriesCoeff (s n : ℕ) (hn : n ≤ s) :
    TruncatedSeries A s →ₗ[ℚ] A where
  toFun := Quotient.lift (PowerSeries.coeff n) (fun _ _ h => h n hn)
  map_add' p q := by
    obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
    obtain ⟨g, rfl⟩ := truncatedSeriesMk_surjective s q
    exact map_add (PowerSeries.coeff n) f g
  map_smul' r p := by
    obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
    exact PowerSeries.coeff_smul n f r

@[simp] theorem truncatedSeriesCoeff_mk (s n : ℕ) (hn : n ≤ s) (f : PowerSeries A) :
    truncatedSeriesCoeff s n hn (truncatedSeriesMk s f) = PowerSeries.coeff n f := rfl

theorem truncatedSeries_ext {s : ℕ} {p q : TruncatedSeries A s}
    (h : ∀ n (hn : n ≤ s), truncatedSeriesCoeff s n hn p = truncatedSeriesCoeff s n hn q) :
    p = q := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  obtain ⟨g, rfl⟩ := truncatedSeriesMk_surjective s q
  exact (truncatedSeriesMk_eq_iff s f g).mpr h

noncomputable def seriesConstantCoeff : PowerSeries A →ₐ[ℚ] A :=
  { PowerSeries.constantCoeff with
    commutes' r := by
      change PowerSeries.constantCoeff (PowerSeries.C (algebraMap ℚ A r)) = _
      exact PowerSeries.constantCoeff_C _ }

noncomputable def truncatedSeriesConstantCoeff (s : ℕ) : TruncatedSeries A s →ₐ[ℚ] A :=
  (truncatedSeriesCon A s).liftₐ seriesConstantCoeff (by
    intro f g h
    change PowerSeries.constantCoeff f = PowerSeries.constantCoeff g
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h 0 (Nat.zero_le s))

noncomputable def truncatedSeriesMap (s : ℕ) (φ : A →ₐ[ℚ] B) :
    TruncatedSeries A s →ₐ[ℚ] TruncatedSeries B s :=
  (truncatedSeriesCon A s).liftₐ ((truncatedSeriesMk s).comp (PowerSeries.mapAlgHom φ)) (by
    intro f g h
    apply (truncatedSeriesMk_eq_iff s _ _).mpr
    intro n hn
    change φ (PowerSeries.coeff n f) = φ (PowerSeries.coeff n g)
    rw [h n hn])

@[simp] theorem truncatedSeriesMap_mk (s : ℕ) (φ : A →ₐ[ℚ] B) (f : PowerSeries A) :
    truncatedSeriesMap s φ (truncatedSeriesMk s f) =
      truncatedSeriesMk s (PowerSeries.mapAlgHom φ f) := rfl

@[simp] theorem truncatedSeriesCoeff_map (s n : ℕ) (hn : n ≤ s) (φ : A →ₐ[ℚ] B)
    (p : TruncatedSeries A s) :
    truncatedSeriesCoeff s n hn (truncatedSeriesMap s φ p) =
      φ (truncatedSeriesCoeff s n hn p) := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  simp [PowerSeries.mapAlgHom_apply]

@[simp] theorem truncatedSeriesConstantCoeff_map (s : ℕ) (φ : A →ₐ[ℚ] B)
    (p : TruncatedSeries A s) :
    truncatedSeriesConstantCoeff s (truncatedSeriesMap s φ p) =
      φ (truncatedSeriesConstantCoeff s p) := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  change PowerSeries.constantCoeff (PowerSeries.map φ.toRingHom f) = _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]
  rfl

noncomputable def truncatedSeriesPositive (s : ℕ) : NonUnitalSubalgebra ℚ (TruncatedSeries A s) where
  carrier := {p | truncatedSeriesConstantCoeff s p = 0}
  zero_mem' := map_zero _
  add_mem' hp hq := by
    change truncatedSeriesConstantCoeff s _ = 0 at hp hq ⊢
    rw [map_add, hp, hq, zero_add]
  smul_mem' r p hp := by
    change truncatedSeriesConstantCoeff s _ = 0 at hp ⊢
    rw [map_smul, hp, smul_zero]
  mul_mem' hp hq := by
    change truncatedSeriesConstantCoeff s _ = 0 at hp hq ⊢
    rw [map_mul, hp, hq, zero_mul]

@[simp] theorem mem_truncatedSeriesPositive {s : ℕ} {p : TruncatedSeries A s} :
    p ∈ truncatedSeriesPositive s ↔ truncatedSeriesConstantCoeff s p = 0 := Iff.rfl

theorem truncatedSeriesPositive_pow {s : ℕ} {p : TruncatedSeries A s}
    (hp : p ∈ truncatedSeriesPositive s) : p ^ (s + 1) = 0 := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  change PowerSeries.constantCoeff f = 0 at hp
  rw [← map_pow, ← map_zero (truncatedSeriesMk s)]
  apply (truncatedSeriesMk_eq_iff s _ _).mpr
  intro n hn
  rw [map_zero]
  apply PowerSeries.coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast (Nat.lt_succ_of_le hn))
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (s + 1) hp)

theorem truncatedSeriesPositive_nilpotent {s : ℕ} {p : TruncatedSeries A s}
    (hp : p ∈ truncatedSeriesPositive s) : IsNilpotent p :=
  ⟨s + 1, truncatedSeriesPositive_pow hp⟩

theorem truncatedSeriesMap_positive (s : ℕ) (φ : A →ₐ[ℚ] B)
    {p : TruncatedSeries A s} (hp : p ∈ truncatedSeriesPositive s) :
    truncatedSeriesMap s φ p ∈ truncatedSeriesPositive s := by
  rw [mem_truncatedSeriesPositive, truncatedSeriesConstantCoeff_map,
    mem_truncatedSeriesPositive.mp hp, map_zero]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3
open TensorProduct
variable {A : Type*} [Ring A] [Algebra ℚ A]

noncomputable def tensorContract (S T : A →ₗ[ℚ] A) : A ⊗[ℚ] A →ₗ[ℚ] A :=
  (LinearMap.mul' ℚ A).comp (TensorProduct.map S T)

@[simp] theorem tensorContract_tmul (S T : A →ₗ[ℚ] A) (a b : A) :
    tensorContract S T (a ⊗ₜ[ℚ] b) = S a * T b := by
  simp [tensorContract]

theorem tensorContract_mul_left (S T : A →ₗ[ℚ] A)
    (hS : ∀ a b, S (a * b) = S b * S a) (t : A ⊗[ℚ] A) (a : A) :
    tensorContract S T (t * (a ⊗ₜ[ℚ] 1)) = S a * tensorContract S T t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
  | add p q hp hq => simp only [add_mul, map_add, hp, hq, mul_add]

theorem tensorContract_id_mul_right (S : A →ₗ[ℚ] A) (t : A ⊗[ℚ] A) (a : A) :
    tensorContract S LinearMap.id (t * (1 ⊗ₜ[ℚ] a)) =
      tensorContract S LinearMap.id t * a := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]

theorem tensorContract_derivation_mul_right (S T : A →ₗ[ℚ] A)
    (hT : ∀ a b, T (a * b) = T a * b + a * T b) (t : A ⊗[ℚ] A) (a : A) :
    tensorContract S T (t * (1 ⊗ₜ[ℚ] a)) =
      tensorContract S T t * a + tensorContract S LinearMap.id t * T a := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, hT, mul_add, mul_assoc]
  | add p q hp hq =>
    simp only [add_mul, map_add, hp, hq]
    abel

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

abbrev WordPolynomial (X : Type*) := MonoidAlgebra ℚ (FreeSemigroup X)

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

def rightBracket (x : L) : Module.End ℚ L where
  toFun z := ⁅z, x⁆
  map_add' z w := add_lie z w x
  map_smul' c z := smul_lie c z x

@[simp] theorem rightBracket_apply (x z : L) : rightBracket x z = ⁅z, x⁆ := rfl

def rightBracketList (f : X → L) : List X → Module.End ℚ L
  | [] => 1
  | x :: xs => rightBracketList f xs * rightBracket (f x)

@[simp] theorem rightBracketList_nil (f : X → L) : rightBracketList f [] = 1 := rfl
@[simp] theorem rightBracketList_cons (f : X → L) (x : X) (xs : List X) :
    rightBracketList f (x :: xs) = rightBracketList f xs * rightBracket (f x) := rfl

theorem rightBracketList_append (f : X → L) (xs ys : List X) :
    rightBracketList f (xs ++ ys) = rightBracketList f ys * rightBracketList f xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, rightBracketList_cons, ih, mul_assoc]

def rightBracketWord (f : X → L) (w : FreeSemigroup X) : Module.End ℚ L :=
  rightBracketList f (w.head :: w.tail)

theorem rightBracketWord_mul (f : X → L) (u v : FreeSemigroup X) :
    rightBracketWord f (u * v) = rightBracketWord f v * rightBracketWord f u := by
  change rightBracketList f ((u.head :: u.tail) ++ (v.head :: v.tail)) = _
  exact rightBracketList_append f _ _

def dynkinWord (f : X → L) (w : FreeSemigroup X) : L :=
  rightBracketList f w.tail (f w.head)

theorem dynkinWord_mul (f : X → L) (u v : FreeSemigroup X) :
    dynkinWord f (u * v) = rightBracketWord f v (dynkinWord f u) := by
  simp only [dynkinWord, FreeSemigroup.tail_mul, FreeSemigroup.head_mul,
    rightBracketList_append, Module.End.mul_apply, rightBracketWord]

noncomputable def wordLinearMap {M : Type*} [AddCommGroup M] [Module ℚ M]
    (v : FreeSemigroup X → M) : WordPolynomial X →ₗ[ℚ] M :=
  (Finsupp.linearCombination ℚ v).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp] theorem wordLinearMap_single {M : Type*} [AddCommGroup M] [Module ℚ M]
    (v : FreeSemigroup X → M) (w : FreeSemigroup X) (r : ℚ) :
    wordLinearMap v (MonoidAlgebra.single w r) = r • v w := by
  simp [wordLinearMap]

noncomputable def dynkinMap (f : X → L) : WordPolynomial X →ₗ[ℚ] L :=
  wordLinearMap (dynkinWord f)

noncomputable def rightAction (f : X → L) : WordPolynomial X →ₗ[ℚ] Module.End ℚ L :=
  wordLinearMap (rightBracketWord f)

@[simp] theorem dynkinMap_single (f : X → L) (w : FreeSemigroup X) (r : ℚ) :
    dynkinMap f (MonoidAlgebra.single w r) = r • dynkinWord f w := wordLinearMap_single _ _ _

@[simp] theorem rightAction_single (f : X → L) (w : FreeSemigroup X) (r : ℚ) :
    rightAction f (MonoidAlgebra.single w r) = r • rightBracketWord f w :=
  wordLinearMap_single _ _ _

theorem rightAction_mul (f : X → L) (p q : WordPolynomial X) :
    rightAction f (p * q) = rightAction f q * rightAction f p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp [add_mul, h₁, h₂, mul_add]
  | single u r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q₁ q₂ h₁ h₂ => simp [mul_add, h₁, h₂, add_mul]
    | single v t =>
      simp only [MonoidAlgebra.single_mul_single, rightAction_single, rightBracketWord_mul]
      rw [smul_mul_smul, mul_comm r t]

theorem dynkinMap_mul (f : X → L) (p q : WordPolynomial X) :
    dynkinMap f (p * q) = rightAction f q (dynkinMap f p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single u r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q₁ q₂ h₁ h₂ => simp [mul_add, h₁, h₂]
    | single v t =>
      simp only [MonoidAlgebra.single_mul_single, dynkinMap_single, rightAction_single,
        dynkinWord_mul, LinearMap.smul_apply, map_smul, smul_smul]

end Erdos3

end

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

def lieTreeEval (f : X → L) : FreeMagma X → L
  | .of x => f x
  | .mul u v => ⁅lieTreeEval f u, lieTreeEval f v⁆

noncomputable def commutatorTree : FreeMagma X → WordPolynomial X
  | .of x => MonoidAlgebra.single (FreeSemigroup.of x) 1
  | .mul u v => commutatorTree u * commutatorTree v - commutatorTree v * commutatorTree u

theorem rightBracket_lie (u v : L) :
    rightBracket ⁅u, v⁆ = rightBracket v * rightBracket u - rightBracket u * rightBracket v := by
  ext z
  change ⁅z, ⁅u, v⁆⁆ = ⁅⁅z, u⁆, v⁆ - ⁅⁅z, v⁆, u⁆
  rw [leibniz_lie, ← lie_skew u ⁅z, v⁆, sub_eq_add_neg]

theorem rightAction_commutatorTree (f : X → L) (t : FreeMagma X) :
    rightAction f (commutatorTree t) = rightBracket (lieTreeEval f t) := by
  induction t using FreeMagma.rec with
  | of x =>
    simp [commutatorTree, lieTreeEval, rightBracketWord, FreeSemigroup.of]
  | mul u v hu hv =>
    simp only [commutatorTree, map_sub, rightAction_mul, hu, hv, lieTreeEval, rightBracket_lie]

theorem dynkinMap_commutatorTree (f : X → L) (t : FreeMagma X) :
    dynkinMap f (commutatorTree t) = (t.length : ℚ) • lieTreeEval f t := by
  induction t using FreeMagma.rec with
  | of x => simp [commutatorTree, lieTreeEval, dynkinWord, FreeSemigroup.of]
  | mul u v hu hv =>
    simp only [commutatorTree, map_sub, dynkinMap_mul, rightAction_commutatorTree,
      hu, hv, rightBracket_apply, smul_lie, FreeMagma.length, Nat.cast_add,
      lieTreeEval, add_smul]
    rw [← lie_skew (lieTreeEval f v) (lieTreeEval f u), smul_neg, sub_neg_eq_add]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

def WordHomogeneous (n : ℕ) (p : WordPolynomial X) : Prop :=
  ∀ w, p.coeff w ≠ 0 → w.length = n

theorem WordHomogeneous.sub {n : ℕ} {p q : WordPolynomial X}
    (hp : WordHomogeneous n p) (hq : WordHomogeneous n q) : WordHomogeneous n (p - q) := by
  intro w hw
  by_cases h : p.coeff w = 0
  · apply hq w
    intro he
    apply hw
    change p.coeff w - q.coeff w = 0
    rw [h, he, sub_zero]
  · exact hp w h

theorem WordHomogeneous.mul {n m : ℕ} {p q : WordPolynomial X}
    (hp : WordHomogeneous n p) (hq : WordHomogeneous m q) : WordHomogeneous (n + m) (p * q) := by
  classical
  intro w hw
  by_contra hlen
  apply hw
  rw [MonoidAlgebra.coeff_mul]
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  have hu' := hp u (Finsupp.mem_support_iff.mp hu)
  have hv' := hq v (Finsupp.mem_support_iff.mp hv)
  have hne : u * v ≠ w := by
    intro he
    apply hlen
    rw [← he, FreeSemigroup.length_mul, hu', hv']
  simp only [hne, ite_false]

theorem commutatorTree_homogeneous (t : FreeMagma X) :
    WordHomogeneous t.length (commutatorTree t) := by
  induction t using FreeMagma.rec with
  | of x =>
    intro w hw
    have he : FreeSemigroup.of x = w := by
      classical
      by_contra hn
      apply hw
      simp [commutatorTree, hn]
    rw [← he]
    rfl
  | mul u v hu hv =>
    apply (hu.mul hv).sub
    simpa only [Nat.add_comm v.length u.length] using hv.mul hu

noncomputable def dynkinProjection (f : X → L) : WordPolynomial X →ₗ[ℚ] L :=
  wordLinearMap (fun w => (w.length : ℚ)⁻¹ • dynkinWord f w)

theorem dynkinProjection_homogeneous (f : X → L) {n : ℕ} {p : WordPolynomial X}
    (hp : WordHomogeneous n p) : dynkinProjection f p = (n : ℚ)⁻¹ • dynkinMap f p := by
  classical
  change p.coeff.sum (fun w r => r • ((w.length : ℚ)⁻¹ • dynkinWord f w)) =
    (n : ℚ)⁻¹ • p.coeff.sum (fun w r => r • dynkinWord f w)
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [hp w (Finsupp.mem_support_iff.mp hw), smul_comm]

theorem dynkinProjection_commutatorTree (f : X → L) (t : FreeMagma X) :
    dynkinProjection f (commutatorTree t) = lieTreeEval f t := by
  rw [dynkinProjection_homogeneous f (commutatorTree_homogeneous t),
    dynkinMap_commutatorTree, inv_smul_smul₀]
  exact_mod_cast (Nat.ne_zero_of_lt t.length_pos)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {X : Type*}

noncomputable instance wordPolynomialLieRing : LieRing (WordPolynomial X) where
  bracket p q := p * q - q * p
  add_lie p q r := by change (p + q) * r - r * (p + q) = _; simp [add_mul, mul_add]; abel
  lie_add p q r := by change p * (q + r) - (q + r) * p = _; simp [add_mul, mul_add]; abel
  lie_self p := by change p * p - p * p = 0; exact sub_self _
  leibniz_lie p q r := by
    change p * (q * r - r * q) - (q * r - r * q) * p =
      (p * q - q * p) * r - r * (p * q - q * p) +
        (q * (p * r - r * p) - (p * r - r * p) * q)
    noncomm_ring

noncomputable instance wordPolynomialLieAlgebra : LieAlgebra ℚ (WordPolynomial X) where
  lie_smul c p q := by
    change p * (c • q) - (c • q) * p = c • (p * q - q * p)
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

noncomputable def freeLieWordExpansion : FreeLieAlgebra ℚ X →ₗ⁅ℚ⁆ WordPolynomial X :=
  FreeLieAlgebra.lift ℚ (fun x => MonoidAlgebra.single (FreeSemigroup.of x) 1)

@[simp] theorem freeLieWordExpansion_of (x : X) :
    freeLieWordExpansion (FreeLieAlgebra.of ℚ x) = MonoidAlgebra.single (FreeSemigroup.of x) 1 :=
  FreeLieAlgebra.lift_of_apply _ _

theorem freeLieWordExpansion_tree (t : FreeMagma X) :
    freeLieWordExpansion (lieTreeEval (FreeLieAlgebra.of ℚ) t) = commutatorTree t := by
  induction t using FreeMagma.rec with
  | of x => exact freeLieWordExpansion_of x
  | mul u v hu hv =>
    change freeLieWordExpansion ⁅lieTreeEval (FreeLieAlgebra.of ℚ) u,
      lieTreeEval (FreeLieAlgebra.of ℚ) v⁆ = _
    rw [LieHom.map_lie, hu, hv]
    rfl

theorem freeLie_mk_single_tree (t : FreeMagma X) :
    (FreeLieAlgebra.mk ℚ (MonoidAlgebra.single t 1) : FreeLieAlgebra ℚ X) =
      lieTreeEval (FreeLieAlgebra.of ℚ) t := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul u v hu hv =>
    have hs := MonoidAlgebra.single_mul_single u v (1 : ℚ) 1
    simp only [one_mul] at hs
    change FreeLieAlgebra.mk ℚ (MonoidAlgebra.single (u * v) 1) = _
    rw [← hs, map_mul]
    change ⁅(FreeLieAlgebra.mk ℚ (MonoidAlgebra.single u 1) : FreeLieAlgebra ℚ X),
      (FreeLieAlgebra.mk ℚ (MonoidAlgebra.single v 1) : FreeLieAlgebra ℚ X)⁆ = _
    rw [hu, hv]
    rfl

theorem freeLie_linear_induction (P : FreeLieAlgebra ℚ X → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (r : ℚ) x, P x → P (r • x))
    (ht : ∀ t : FreeMagma X, P (lieTreeEval (FreeLieAlgebra.of ℚ) t))
    (x : FreeLieAlgebra ℚ X) : P x := by
  refine Quot.inductionOn x ?_
  intro q
  change P (FreeLieAlgebra.mk ℚ q)
  induction q using MonoidAlgebra.induction_linear with
  | zero =>
    change P (0 : FreeLieAlgebra ℚ X)
    exact hz
  | add p q hp hq =>
    change P ((FreeLieAlgebra.mk ℚ p : FreeLieAlgebra ℚ X) +
      (FreeLieAlgebra.mk ℚ q : FreeLieAlgebra ℚ X))
    exact ha _ _ hp hq
  | single t r =>
    have he : MonoidAlgebra.single t r = r • MonoidAlgebra.single t (1 : ℚ) := by simp
    rw [he, map_smul, freeLie_mk_single_tree]
    exact hs r _ (ht t)

theorem dynkinProjection_freeLieWordExpansion (x : FreeLieAlgebra ℚ X) :
    dynkinProjection (FreeLieAlgebra.of ℚ) (freeLieWordExpansion x) = x := by
  apply freeLie_linear_induction (fun x =>
    dynkinProjection (FreeLieAlgebra.of ℚ) (freeLieWordExpansion x) = x)
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro r x hx
    simp only [map_smul, hx]
  · intro t
    rw [freeLieWordExpansion_tree, dynkinProjection_commutatorTree]

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}
local instance r1AssociativeLieRing1 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

noncomputable def wordPolynomialEmbedding : WordPolynomial X →ₙₐ[ℚ] FreeAlgebra ℚ X :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toAlgHom.toNonUnitalAlgHom).comp
    (MonoidAlgebra.mapDomainNonUnitalAlgHom ℚ ℚ FreeSemigroup.toFreeMonoid)

theorem wordPolynomialEmbedding_injective : Function.Injective (wordPolynomialEmbedding (X := X)) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.injective.comp
    (MonoidAlgebra.mapDomain_injective FreeSemigroup.toFreeMonoid_injective)

@[simp] theorem wordPolynomialEmbedding_generator (x : X) :
    wordPolynomialEmbedding (MonoidAlgebra.single (FreeSemigroup.of x) 1) = FreeAlgebra.ι ℚ x := by
  let e : FreeAlgebra ℚ X ≃ₐ[ℚ] MonoidAlgebra ℚ (FreeMonoid X) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid
  change e.symm (MonoidAlgebra.mapDomain FreeSemigroup.toFreeMonoid
    (MonoidAlgebra.single (FreeSemigroup.of x) 1)) = _
  rw [MonoidAlgebra.mapDomain_single, FreeSemigroup.toFreeMonoid_of]
  apply e.injective
  rw [e.apply_symm_apply]
  change MonoidAlgebra.single (FreeMonoid.of x) 1 =
    FreeAlgebra.lift ℚ (fun x => MonoidAlgebra.of ℚ (FreeMonoid X) (FreeMonoid.of x))
      (FreeAlgebra.ι ℚ x)
  rw [FreeAlgebra.lift_ι_apply]
  rfl

noncomputable def wordPolynomialEmbeddingLie : WordPolynomial X →ₗ⁅ℚ⁆ FreeAlgebra ℚ X where
  toFun := wordPolynomialEmbedding
  map_add' := map_add wordPolynomialEmbedding
  map_smul' := map_smul wordPolynomialEmbedding
  map_lie' {p q} := by
    change wordPolynomialEmbedding (p * q - q * p) =
      wordPolynomialEmbedding p * wordPolynomialEmbedding q -
        wordPolynomialEmbedding q * wordPolynomialEmbedding p
    rw [map_sub, map_mul, map_mul]

noncomputable def freeLieAssociativeExpansion : FreeLieAlgebra ℚ X →ₗ⁅ℚ⁆ FreeAlgebra ℚ X :=
  FreeLieAlgebra.lift ℚ (FreeAlgebra.ι ℚ)

theorem wordPolynomialEmbedding_comp_freeLie :
    wordPolynomialEmbeddingLie.comp freeLieWordExpansion =
      (freeLieAssociativeExpansion : FreeLieAlgebra ℚ X →ₗ⁅ℚ⁆ FreeAlgebra ℚ X) := by
  apply FreeLieAlgebra.hom_ext
  intro x
  change wordPolynomialEmbedding (freeLieWordExpansion (FreeLieAlgebra.of ℚ x)) =
    freeLieAssociativeExpansion (FreeLieAlgebra.of ℚ x)
  rw [freeLieWordExpansion_of, wordPolynomialEmbedding_generator]
  exact (FreeLieAlgebra.lift_of_apply _ _).symm

end Erdos3

end

section

namespace Erdos3
variable {X : Type*}

noncomputable def freeWord : FreeMonoid X →* FreeAlgebra ℚ X :=
  FreeMonoid.lift (FreeAlgebra.ι ℚ)

@[simp] theorem freeWord_of (x : X) : freeWord (FreeMonoid.of x) = FreeAlgebra.ι ℚ x :=
  FreeMonoid.lift_eval_of _ _

theorem freeWord_coeff (w : FreeMonoid X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeWord w) = MonoidAlgebra.single w 1 := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom.toMonoidHom.comp freeWord =
      MonoidAlgebra.of ℚ (FreeMonoid X) := by
    apply FreeMonoid.hom_eq
    intro x
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  exact DFunLike.congr_fun h w

theorem freeWord_single_symm (w : FreeMonoid X) (r : ℚ) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single w r) = r • freeWord w := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  simp only [AlgEquiv.apply_symm_apply, map_smul, freeWord_coeff]
  simp

noncomputable def freeWordLinearMap {M : Type*} [AddCommGroup M] [Module ℚ M]
    (v : FreeMonoid X → M) : FreeAlgebra ℚ X →ₗ[ℚ] M :=
  (Finsupp.linearCombination ℚ v).comp
    ((MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap.comp
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap)

@[simp] theorem freeWordLinearMap_word {M : Type*} [AddCommGroup M] [Module ℚ M]
    (v : FreeMonoid X → M) (w : FreeMonoid X) : freeWordLinearMap v (freeWord w) = v w := by
  simp [freeWordLinearMap, freeWord_coeff]

theorem freeAlgebra_linear_induction (P : FreeAlgebra ℚ X → Prop)
    (hz : P 0) (ha : ∀ p q, P p → P q → P (p + q))
    (hs : ∀ (r : ℚ) p, P p → P (r • p)) (hw : ∀ w, P (freeWord w))
    (p : FreeAlgebra ℚ X) : P p := by
  obtain ⟨q, rfl⟩ := FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.surjective p
  induction q using MonoidAlgebra.induction_linear with
  | zero => simpa only [map_zero] using hz
  | add p q hp hq => simpa only [map_add] using ha _ _ hp hq
  | single w r => rw [freeWord_single_symm]; exact hs r _ (hw w)

theorem freeMonoid_induction_right (P : FreeMonoid X → Prop) (h1 : P 1)
    (hstep : ∀ w x, P w → P (w * FreeMonoid.of x)) (w : FreeMonoid X) : P w := by
  have h : ∀ xs : List X, P (FreeMonoid.ofList xs) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => exact h1
    | append_singleton xs x ih =>
      rw [FreeMonoid.ofList_append, FreeMonoid.ofList_singleton]
      exact hstep _ _ ih
  exact h w.toList

noncomputable def freeDegree : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  freeWordLinearMap (fun w => (w.length : ℚ) • freeWord w)

@[simp] theorem freeDegree_word (w : FreeMonoid X) :
    freeDegree (freeWord w) = (w.length : ℚ) • freeWord w := freeWordLinearMap_word _ _

@[simp] theorem freeDegree_one : freeDegree (1 : FreeAlgebra ℚ X) = 0 := by
  have h := freeDegree_word (1 : FreeMonoid X)
  simpa using h

@[simp] theorem freeDegree_generator (x : X) : freeDegree (FreeAlgebra.ι ℚ x) = FreeAlgebra.ι ℚ x := by
  have h := freeDegree_word (FreeMonoid.of x)
  simpa using h

theorem freeDegree_mul (p q : FreeAlgebra ℚ X) :
    freeDegree (p * q) = freeDegree p * q + p * freeDegree q := by
  apply freeAlgebra_linear_induction (fun p =>
    freeDegree (p * q) = freeDegree p * q + p * freeDegree q)
  · simp
  · intro p₁ p₂ h₁ h₂
    simp only [add_mul, map_add, h₁, h₂]
    abel
  · intro r p hp
    simp only [smul_mul_assoc, map_smul, hp, smul_add]
  · intro u
    apply freeAlgebra_linear_induction (fun q =>
      freeDegree (freeWord u * q) = freeDegree (freeWord u) * q + freeWord u * freeDegree q)
    · simp
    · intro q₁ q₂ h₁ h₂
      simp only [mul_add, map_add, h₁, h₂]
      abel
    · intro r q hq
      simp only [mul_smul_comm, map_smul, hq, smul_add]
    · intro v
      rw [← map_mul, freeDegree_word, FreeMonoid.length_mul, Nat.cast_add, add_smul,
        map_mul, freeDegree_word, freeDegree_word, smul_mul_assoc, mul_smul_comm]

end Erdos3

end

section

namespace Erdos3

variable {X L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem map_lieTreeEval (φ : L →ₗ⁅ℚ⁆ M) (f : X → L) (t : FreeMagma X) :
    φ (lieTreeEval f t) = lieTreeEval (fun x => φ (f x)) t := by
  induction t using FreeMagma.rec with
  | of x => rfl
  | mul u v hu hv => simp only [lieTreeEval, LieHom.map_lie, hu, hv]

theorem lift_lieTreeEval (f : X → L) (t : FreeMagma X) :
    FreeLieAlgebra.lift ℚ f (lieTreeEval (FreeLieAlgebra.of ℚ) t) = lieTreeEval f t := by
  rw [map_lieTreeEval]
  simp only [FreeLieAlgebra.lift_of_apply]

theorem dynkinProjection_lift (f : X → L) (x : FreeLieAlgebra ℚ X) :
    dynkinProjection f (freeLieWordExpansion x) = FreeLieAlgebra.lift ℚ f x := by
  apply freeLie_linear_induction (fun x =>
    dynkinProjection f (freeLieWordExpansion x) = FreeLieAlgebra.lift ℚ f x)
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro r x hx
    simp only [map_smul, hx]
  · intro t
    rw [freeLieWordExpansion_tree, dynkinProjection_commutatorTree, lift_lieTreeEval]

theorem rightBracketList_mem_lowerCentralSeries (f : X → L) (xs : List X)
    {n : ℕ} {z : L} (hz : z ∈ LieModule.lowerCentralSeries ℚ L L n) :
    rightBracketList f xs z ∈ LieModule.lowerCentralSeries ℚ L L (n + xs.length) := by
  induction xs generalizing n z with
  | nil => simpa only [rightBracketList_nil, Module.End.one_apply, List.length_nil, Nat.add_zero] using hz
  | cons x xs ih =>
    have hleft : ⁅f x, z⁆ ∈ LieModule.lowerCentralSeries ℚ L L (n + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hz
    have hright : ⁅z, f x⁆ ∈ LieModule.lowerCentralSeries ℚ L L (n + 1) := by
      rw [← lie_skew z (f x)]
      exact (LieModule.lowerCentralSeries ℚ L L (n + 1)).neg_mem hleft
    have h := ih hright
    simpa only [rightBracketList_cons, Module.End.mul_apply, rightBracket_apply,
      List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length] using h

theorem dynkinWord_mem_lowerCentralSeries (f : X → L) (w : FreeSemigroup X) :
    dynkinWord f w ∈ LieModule.lowerCentralSeries ℚ L L w.tail.length := by
  have h : f w.head ∈ LieModule.lowerCentralSeries ℚ L L 0 := by
    rw [LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.mem_top _
  simpa only [dynkinWord, Nat.zero_add] using rightBracketList_mem_lowerCentralSeries f w.tail h

theorem dynkinWord_eq_zero_of_length_gt (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {w : FreeSemigroup X}
    (hw : s < w.length) : dynkinWord f w = 0 := by
  have hle : s ≤ w.tail.length := by change s < w.tail.length + 1 at hw; omega
  have h := LieModule.antitone_lowerCentralSeries ℚ L L hle
    (dynkinWord_mem_lowerCentralSeries f w)
  simpa only [hnil, LieSubmodule.mem_bot] using h

theorem dynkinProjection_eq_zero_of_low_coeff_zero (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p : WordPolynomial X}
    (hp : ∀ w, w.length ≤ s → p.coeff w = 0) : dynkinProjection f p = 0 := by
  classical
  change p.coeff.sum (fun w r => r • ((w.length : ℚ)⁻¹ • dynkinWord f w)) = 0
  apply Finset.sum_eq_zero
  intro w hw
  have hgt : s < w.length := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hw) (hp w (Nat.le_of_not_gt hn))
  dsimp only
  rw [dynkinWord_eq_zero_of_length_gt f hnil hgt, smul_zero, smul_zero]

theorem dynkinProjection_eq_of_low_coeff_eq (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p q : WordPolynomial X}
    (hpq : ∀ w, w.length ≤ s → p.coeff w = q.coeff w) :
    dynkinProjection f p = dynkinProjection f q := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply dynkinProjection_eq_zero_of_low_coeff_zero f hnil
  intro w hw
  change p.coeff w - q.coeff w = 0
  rw [hpq w hw, sub_self]

theorem lie_lift_eq_of_low_word_coeff_eq (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p q : FreeLieAlgebra ℚ X}
    (hpq : ∀ w, w.length ≤ s →
      (freeLieWordExpansion p).coeff w = (freeLieWordExpansion q).coeff w) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q := by
  rw [← dynkinProjection_lift f p, ← dynkinProjection_lift f q]
  exact dynkinProjection_eq_of_low_coeff_eq f hnil hpq

end Erdos3

end

section

namespace Erdos3
open TensorProduct
variable {X : Type*}

noncomputable def freeCoproduct : FreeAlgebra ℚ X →ₐ[ℚ]
    FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X :=
  FreeAlgebra.lift ℚ (fun x => FreeAlgebra.ι ℚ x ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ x)

@[simp] theorem freeCoproduct_generator (x : X) :
    freeCoproduct (FreeAlgebra.ι ℚ x) =
      FreeAlgebra.ι ℚ x ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] FreeAlgebra.ι ℚ x :=
  FreeAlgebra.lift_ι_apply _ _

noncomputable def freeAugmentation : FreeAlgebra ℚ X →ₐ[ℚ] ℚ :=
  FreeAlgebra.lift ℚ (fun _ => 0)

@[simp] theorem freeAugmentation_generator (x : X) : freeAugmentation (FreeAlgebra.ι ℚ x) = 0 :=
  FreeAlgebra.lift_ι_apply _ _

noncomputable def freeAntipodeOp : FreeAlgebra ℚ X →ₐ[ℚ] (FreeAlgebra ℚ X)ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ (fun x => MulOpposite.op (-FreeAlgebra.ι ℚ x))

noncomputable def freeAntipode : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap.comp freeAntipodeOp.toLinearMap

@[simp] theorem freeAntipode_generator (x : X) : freeAntipode (FreeAlgebra.ι ℚ x) = -FreeAlgebra.ι ℚ x := by
  change MulOpposite.unop (freeAntipodeOp (FreeAlgebra.ι ℚ x)) = _
  rw [freeAntipodeOp, FreeAlgebra.lift_ι_apply]
  rfl

@[simp] theorem freeAntipode_one : freeAntipode (1 : FreeAlgebra ℚ X) = 1 := by
  change MulOpposite.unop (freeAntipodeOp 1) = 1
  rw [map_one, MulOpposite.unop_one]

theorem freeAntipode_mul (p q : FreeAlgebra ℚ X) :
    freeAntipode (p * q) = freeAntipode q * freeAntipode p := by
  change MulOpposite.unop (freeAntipodeOp (p * q)) = _
  rw [map_mul, MulOpposite.unop_mul]
  rfl

def FreePrimitive (p : FreeAlgebra ℚ X) : Prop :=
  freeCoproduct p = p ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] p

theorem freePrimitive_generator (x : X) : FreePrimitive (FreeAlgebra.ι ℚ x) :=
  freeCoproduct_generator x

theorem FreePrimitive.commutator {p q : FreeAlgebra ℚ X}
    (hp : FreePrimitive p) (hq : FreePrimitive q) : FreePrimitive (p * q - q * p) := by
  unfold FreePrimitive at hp hq ⊢
  simp only [map_sub, map_mul, hp, hq, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sub_tmul, tmul_sub]
  abel

end Erdos3

end

section

namespace Erdos3
variable {X : Type*}

noncomputable def freeScaleSeries : FreeAlgebra ℚ X →ₐ[ℚ] PowerSeries (FreeAlgebra ℚ X) :=
  FreeAlgebra.lift ℚ (fun x => PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x))

@[simp] theorem freeScaleSeries_generator (x : X) :
    freeScaleSeries (FreeAlgebra.ι ℚ x) = PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x) :=
  FreeAlgebra.lift_ι_apply _ _

theorem freeScaleSeries_word (w : FreeMonoid X) :
    freeScaleSeries (freeWord w) = PowerSeries.monomial w.length (freeWord w) := by
  induction w using freeMonoid_induction_right with
  | h1 => simp
  | hstep w x hw =>
    rw [map_mul, map_mul, freeWord_of, hw, freeScaleSeries_generator,
      PowerSeries.monomial_mul_monomial]
    simp only [FreeMonoid.length_mul, FreeMonoid.length_of]

noncomputable def freeHomogeneousPart (n : ℕ) : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  ((PowerSeries.coeff n).restrictScalars ℚ).comp freeScaleSeries.toLinearMap

theorem freeHomogeneousPart_apply (n : ℕ) (p : FreeAlgebra ℚ X) :
    freeHomogeneousPart n p = PowerSeries.coeff n (freeScaleSeries p) := rfl

@[simp] theorem freeHomogeneousPart_word (n : ℕ) (w : FreeMonoid X) :
    freeHomogeneousPart n (freeWord w) = if n = w.length then freeWord w else 0 := by
  rw [freeHomogeneousPart_apply, freeScaleSeries_word, PowerSeries.coeff_monomial]

noncomputable def freeTruncation (s : ℕ) : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  ∑ n ∈ Finset.range (s + 1), freeHomogeneousPart n

theorem freeTruncation_apply (s : ℕ) (p : FreeAlgebra ℚ X) :
    freeTruncation s p = ∑ n ∈ Finset.range (s + 1), freeHomogeneousPart n p := by
  simp [freeTruncation]

@[simp] theorem freeTruncation_word (s : ℕ) (w : FreeMonoid X) :
    freeTruncation s (freeWord w) = if w.length ≤ s then freeWord w else 0 := by
  rw [freeTruncation_apply]
  simp only [freeHomogeneousPart_word]
  simp [Finset.sum_ite_eq']

theorem freeTruncation_idempotent (s : ℕ) (p : FreeAlgebra ℚ X) :
    freeTruncation s (freeTruncation s p) = freeTruncation s p := by
  apply freeAlgebra_linear_induction (fun p =>
    freeTruncation s (freeTruncation s p) = freeTruncation s p)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro r p hp
    simp only [map_smul, hp]
  · intro w
    rw [freeTruncation_word]
    split_ifs with hw <;> simp [hw]

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

noncomputable def wordTruncation (s : ℕ) : WordPolynomial X →ₗ[ℚ] WordPolynomial X :=
  wordLinearMap (fun w => if w.length ≤ s then MonoidAlgebra.single w 1 else 0)

@[simp] theorem wordTruncation_single (s : ℕ) (w : FreeSemigroup X) (r : ℚ) :
    wordTruncation s (MonoidAlgebra.single w r) =
      if w.length ≤ s then MonoidAlgebra.single w r else 0 := by
  simp only [wordTruncation, wordLinearMap_single]
  split_ifs <;> simp

theorem wordTruncation_coeff (s : ℕ) (p : WordPolynomial X) (w : FreeSemigroup X) :
    (wordTruncation s p).coeff w = if w.length ≤ s then p.coeff w else 0 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | single u r =>
    rw [wordTruncation_single]
    by_cases he : u = w
    · subst u
      split_ifs <;> simp
    · split_ifs <;> simp [he]

theorem wordTruncation_eq_iff (s : ℕ) (p q : WordPolynomial X) :
    wordTruncation s p = wordTruncation s q ↔
      ∀ w, w.length ≤ s → p.coeff w = q.coeff w := by
  constructor
  · intro h w hw
    have he := congrArg (fun p : WordPolynomial X => p.coeff w) h
    simpa only [wordTruncation_coeff, hw, ite_true] using he
  · intro h
    ext w
    simp only [wordTruncation_coeff]
    split_ifs with hw
    · exact h w hw
    · rfl

section Lie
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem dynkinProjection_wordTruncation (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (p : WordPolynomial X) :
    dynkinProjection f (wordTruncation s p) = dynkinProjection f p := by
  apply dynkinProjection_eq_of_low_coeff_eq f hnil
  intro w hw
  simp only [wordTruncation_coeff, hw, ite_true]

theorem lie_lift_eq_of_wordTruncation_eq (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p q : FreeLieAlgebra ℚ X}
    (h : wordTruncation s (freeLieWordExpansion p) = wordTruncation s (freeLieWordExpansion q)) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q :=
  lie_lift_eq_of_low_word_coeff_eq f hnil ((wordTruncation_eq_iff _ _ _).mp h)

end Lie
end Erdos3

end

section

namespace Erdos3
open TensorProduct
variable {X : Type*}
local instance r1AssociativeLieRing2 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

noncomputable def freeAssociativeLieSubalgebra : LieSubalgebra ℚ (FreeAlgebra ℚ X) :=
  freeLieAssociativeExpansion.range

theorem freeAssociativeLieSubalgebra_generator (x : X) :
    FreeAlgebra.ι ℚ x ∈ freeAssociativeLieSubalgebra := by
  exact ⟨FreeLieAlgebra.of ℚ x, FreeLieAlgebra.lift_of_apply _ _⟩

noncomputable def freeAntipodeConvolution : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  (tensorContract freeAntipode LinearMap.id).comp freeCoproduct.toLinearMap

noncomputable def freeDynkinConvolution : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  (tensorContract freeAntipode freeDegree).comp freeCoproduct.toLinearMap

@[simp] theorem freeAntipodeConvolution_one :
    freeAntipodeConvolution (1 : FreeAlgebra ℚ X) = 1 := by
  simp [freeAntipodeConvolution, Algebra.TensorProduct.one_def]

@[simp] theorem freeDynkinConvolution_one :
    freeDynkinConvolution (1 : FreeAlgebra ℚ X) = 0 := by
  simp [freeDynkinConvolution, Algebra.TensorProduct.one_def]

theorem freeAntipodeConvolution_mul_generator (p : FreeAlgebra ℚ X) (x : X) :
    freeAntipodeConvolution (p * FreeAlgebra.ι ℚ x) =
      -FreeAlgebra.ι ℚ x * freeAntipodeConvolution p +
        freeAntipodeConvolution p * FreeAlgebra.ι ℚ x := by
  change tensorContract freeAntipode LinearMap.id (freeCoproduct (p * FreeAlgebra.ι ℚ x)) = _
  rw [map_mul, freeCoproduct_generator, mul_add, map_add,
    tensorContract_mul_left _ _ freeAntipode_mul, tensorContract_id_mul_right,
    freeAntipode_generator]
  rfl

theorem freeDynkinConvolution_mul_generator (p : FreeAlgebra ℚ X) (x : X) :
    freeDynkinConvolution (p * FreeAlgebra.ι ℚ x) =
      -FreeAlgebra.ι ℚ x * freeDynkinConvolution p +
        (freeDynkinConvolution p * FreeAlgebra.ι ℚ x +
          freeAntipodeConvolution p * FreeAlgebra.ι ℚ x) := by
  change tensorContract freeAntipode freeDegree (freeCoproduct (p * FreeAlgebra.ι ℚ x)) = _
  rw [map_mul, freeCoproduct_generator, mul_add, map_add,
    tensorContract_mul_left _ _ freeAntipode_mul,
    tensorContract_derivation_mul_right _ _ freeDegree_mul,
    freeAntipode_generator, freeDegree_generator]
  rfl

theorem freeAntipodeConvolution_eq_augmentation (p : FreeAlgebra ℚ X) :
    freeAntipodeConvolution p = freeAugmentation p • 1 := by
  apply freeAlgebra_linear_induction (fun p =>
    freeAntipodeConvolution p = freeAugmentation p • 1)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq, add_smul]
  · intro r p hp
    simp only [map_smul, hp, smul_smul, smul_eq_mul]
  · intro w
    induction w using freeMonoid_induction_right with
    | h1 => simp
    | hstep w x hw =>
      rw [map_mul, freeWord_of, freeAntipodeConvolution_mul_generator, hw]
      simp

theorem freeDynkinConvolution_mem (p : FreeAlgebra ℚ X) :
    freeDynkinConvolution p ∈ freeAssociativeLieSubalgebra := by
  apply freeAlgebra_linear_induction (fun p =>
    freeDynkinConvolution p ∈ freeAssociativeLieSubalgebra)
  · simpa only [map_zero] using freeAssociativeLieSubalgebra.zero_mem
  · intro p q hp hq
    simpa only [map_add] using freeAssociativeLieSubalgebra.add_mem hp hq
  · intro r p hp
    simpa only [map_smul] using freeAssociativeLieSubalgebra.smul_mem r hp
  · intro w
    induction w using freeMonoid_induction_right with
    | h1 => simp [freeAssociativeLieSubalgebra.zero_mem]
    | hstep w x hw =>
      rw [map_mul, freeWord_of, freeDynkinConvolution_mul_generator,
        freeAntipodeConvolution_eq_augmentation]
      have hbr := freeAssociativeLieSubalgebra.lie_mem hw
        (freeAssociativeLieSubalgebra_generator x)
      have hsm := freeAssociativeLieSubalgebra.smul_mem (freeAugmentation (freeWord w))
        (freeAssociativeLieSubalgebra_generator x)
      convert freeAssociativeLieSubalgebra.add_mem hbr hsm using 1
      change -FreeAlgebra.ι ℚ x * freeDynkinConvolution (freeWord w) +
          (freeDynkinConvolution (freeWord w) * FreeAlgebra.ι ℚ x +
            (freeAugmentation (freeWord w) • 1) * FreeAlgebra.ι ℚ x) =
        (freeDynkinConvolution (freeWord w) * FreeAlgebra.ι ℚ x -
          FreeAlgebra.ι ℚ x * freeDynkinConvolution (freeWord w)) +
            freeAugmentation (freeWord w) • FreeAlgebra.ι ℚ x
      rw [smul_mul_assoc, one_mul, neg_mul]
      abel

theorem FreePrimitive.dynkin_eq_degree {p : FreeAlgebra ℚ X} (hp : FreePrimitive p) :
    freeDynkinConvolution p = freeDegree p := by
  change tensorContract freeAntipode freeDegree (freeCoproduct p) = _
  rw [hp, map_add]
  simp

end Erdos3

end

section

namespace Erdos3
open TensorProduct
variable {X : Type*}
local instance r1AssociativeLieRing3 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

theorem freeAugmentation_antipode (p : FreeAlgebra ℚ X) :
    freeAugmentation (freeAntipode p) = freeAugmentation p := by
  apply freeAlgebra_linear_induction (fun p =>
    freeAugmentation (freeAntipode p) = freeAugmentation p)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro r p hp
    simp only [map_smul, hp]
  · intro w
    induction w using freeMonoid_induction_right with
    | h1 => simp
    | hstep w x _ => simp [freeAntipode_mul]

theorem FreePrimitive.augmentation_eq_zero {p : FreeAlgebra ℚ X} (hp : FreePrimitive p) :
    freeAugmentation p = 0 := by
  have hc : freeAntipode p + p = freeAugmentation p • 1 := by
    rw [← freeAntipodeConvolution_eq_augmentation]
    change _ = tensorContract freeAntipode LinearMap.id (freeCoproduct p)
    rw [hp, map_add]
    simp
  have h := congrArg freeAugmentation hc
  simp only [map_add, freeAugmentation_antipode, map_smul, map_one, smul_eq_mul, mul_one] at h
  linarith

noncomputable def freeDegreeInverse : FreeAlgebra ℚ X →ₗ[ℚ] FreeAlgebra ℚ X :=
  freeWordLinearMap (fun w => (w.length : ℚ)⁻¹ • freeWord w)

@[simp] theorem freeDegreeInverse_word (w : FreeMonoid X) :
    freeDegreeInverse (freeWord w) = (w.length : ℚ)⁻¹ • freeWord w :=
  freeWordLinearMap_word _ _

theorem freeAugmentation_word_of_ne_one {w : FreeMonoid X} (hw : w ≠ 1) :
    freeAugmentation (freeWord w) = 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact (hw rfl).elim
  | of_mul x w _ => simp

theorem freeDegreeInverse_degree (p : FreeAlgebra ℚ X) :
    freeDegreeInverse (freeDegree p) = p - freeAugmentation p • 1 := by
  apply freeAlgebra_linear_induction (fun p =>
    freeDegreeInverse (freeDegree p) = p - freeAugmentation p • 1)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq, add_smul]
    abel
  · intro r p hp
    simp only [map_smul, hp, smul_sub, smul_smul, smul_eq_mul]
  · intro w
    by_cases hw : w = 1
    · subst w
      simp
    · rw [freeDegree_word, map_smul, freeDegreeInverse_word, smul_smul,
        mul_inv_cancel₀ (show (w.length : ℚ) ≠ 0 by
          exact_mod_cast (FreeMonoid.length_eq_zero.not.mpr hw)), one_smul,
        freeAugmentation_word_of_ne_one hw, zero_smul, sub_zero]

theorem freeDegree_lieTree (t : FreeMagma X) :
    freeDegree (lieTreeEval (FreeAlgebra.ι ℚ) t) =
      (t.length : ℚ) • lieTreeEval (FreeAlgebra.ι ℚ) t := by
  induction t using FreeMagma.rec with
  | of x => simp [lieTreeEval]
  | mul u v hu hv =>
    change freeDegree (lieTreeEval (FreeAlgebra.ι ℚ) u * lieTreeEval (FreeAlgebra.ι ℚ) v -
        lieTreeEval (FreeAlgebra.ι ℚ) v * lieTreeEval (FreeAlgebra.ι ℚ) u) = _
    rw [map_sub, freeDegree_mul, freeDegree_mul, hu, hv]
    change _ = ((u.length + v.length : ℕ) : ℚ) •
      (lieTreeEval (FreeAlgebra.ι ℚ) u * lieTreeEval (FreeAlgebra.ι ℚ) v -
        lieTreeEval (FreeAlgebra.ι ℚ) v * lieTreeEval (FreeAlgebra.ι ℚ) u)
    simp only [Nat.cast_add, add_smul, smul_sub, smul_mul_assoc, mul_smul_comm]
    abel

theorem freePrimitive_lieTree (t : FreeMagma X) :
    FreePrimitive (lieTreeEval (FreeAlgebra.ι ℚ) t) := by
  induction t using FreeMagma.rec with
  | of x => exact freePrimitive_generator x
  | mul u v hu hv => exact hu.commutator hv

theorem freeDegreeInverse_lieTree (t : FreeMagma X) :
    freeDegreeInverse (lieTreeEval (FreeAlgebra.ι ℚ) t) =
      (t.length : ℚ)⁻¹ • lieTreeEval (FreeAlgebra.ι ℚ) t := by
  have h := freeDegreeInverse_degree (lieTreeEval (FreeAlgebra.ι ℚ) t)
  rw [freeDegree_lieTree, map_smul, (freePrimitive_lieTree t).augmentation_eq_zero,
    zero_smul, sub_zero] at h
  have hlen : (t.length : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt t.length_pos)
  have hs := congrArg (fun z : FreeAlgebra ℚ X => (t.length : ℚ)⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ hlen, one_smul] using hs

theorem freeDegreeInverse_mem {p : FreeAlgebra ℚ X} (hp : p ∈ freeAssociativeLieSubalgebra) :
    freeDegreeInverse p ∈ freeAssociativeLieSubalgebra := by
  obtain ⟨l, rfl⟩ := hp
  apply freeLie_linear_induction (fun l =>
    freeDegreeInverse (freeLieAssociativeExpansion l) ∈ freeAssociativeLieSubalgebra)
  · simpa only [map_zero] using freeAssociativeLieSubalgebra.zero_mem
  · intro l m hl hm
    simpa only [map_add] using freeAssociativeLieSubalgebra.add_mem hl hm
  · intro r l hl
    simpa only [map_smul] using freeAssociativeLieSubalgebra.smul_mem r hl
  · intro t
    change freeDegreeInverse (FreeLieAlgebra.lift ℚ (FreeAlgebra.ι ℚ)
      (lieTreeEval (FreeLieAlgebra.of ℚ) t)) ∈ _
    rw [lift_lieTreeEval, freeDegreeInverse_lieTree]
    apply freeAssociativeLieSubalgebra.smul_mem
    exact ⟨lieTreeEval (FreeLieAlgebra.of ℚ) t, lift_lieTreeEval _ _⟩

theorem FreePrimitive.mem {p : FreeAlgebra ℚ X} (hp : FreePrimitive p) :
    p ∈ freeAssociativeLieSubalgebra := by
  have hm := freeDegreeInverse_mem (freeDynkinConvolution_mem p)
  rw [hp.dynkin_eq_degree, freeDegreeInverse_degree, hp.augmentation_eq_zero,
    zero_smul, sub_zero] at hm
  exact hm

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {X : Type*}

noncomputable def lieWordSubalgebra : LieSubalgebra ℚ (WordPolynomial X) :=
  LieSubalgebra.lieSpan ℚ (WordPolynomial X)
    (Set.range (fun x : X => MonoidAlgebra.single (FreeSemigroup.of x) (1 : ℚ)))

theorem commutatorTree_mem_lieWordSubalgebra (t : FreeMagma X) :
    commutatorTree t ∈ lieWordSubalgebra := by
  induction t using FreeMagma.rec with
  | of x => exact LieSubalgebra.subset_lieSpan ⟨x, rfl⟩
  | mul u v hu hv => exact lieWordSubalgebra.lie_mem hu hv

theorem freeLieWordExpansion_range :
    (freeLieWordExpansion (X := X)).range = lieWordSubalgebra := by
  apply le_antisymm
  · intro p hp
    obtain ⟨x, rfl⟩ := (LieHom.mem_range _ _).mp hp
    apply freeLie_linear_induction (fun x => freeLieWordExpansion x ∈ lieWordSubalgebra)
    · simpa only [map_zero] using lieWordSubalgebra.zero_mem
    · intro x y hx hy
      rw [map_add]
      exact lieWordSubalgebra.add_mem hx hy
    · intro r x hx
      rw [map_smul]
      exact lieWordSubalgebra.smul_mem r hx
    · intro t
      rw [freeLieWordExpansion_tree]
      exact commutatorTree_mem_lieWordSubalgebra t
  · apply LieSubalgebra.lieSpan_le.mpr
    rintro p ⟨x, rfl⟩
    exact (LieHom.mem_range _ _).mpr ⟨FreeLieAlgebra.of ℚ x, freeLieWordExpansion_of x⟩

noncomputable def lieWordProjection : WordPolynomial X →ₗ[ℚ] WordPolynomial X :=
  freeLieWordExpansion.toLinearMap.comp (dynkinProjection (FreeLieAlgebra.of ℚ))

@[simp] theorem lieWordProjection_apply (p : WordPolynomial X) :
    lieWordProjection p = freeLieWordExpansion (dynkinProjection (FreeLieAlgebra.of ℚ) p) := rfl

theorem lieWordProjection_eq_self_iff (p : WordPolynomial X) :
    lieWordProjection p = p ↔ p ∈ lieWordSubalgebra := by
  rw [← freeLieWordExpansion_range]
  constructor
  · intro h
    exact (LieHom.mem_range _ _).mpr ⟨dynkinProjection (FreeLieAlgebra.of ℚ) p, h⟩
  · intro h
    obtain ⟨x, rfl⟩ := (LieHom.mem_range _ _).mp h
    simp only [lieWordProjection_apply, dynkinProjection_freeLieWordExpansion]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3
variable {X : Type*}
local instance r1AssociativeLieRing4 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

theorem wordPolynomialEmbedding_single (w : FreeSemigroup X) (r : ℚ) :
    wordPolynomialEmbedding (MonoidAlgebra.single w r) = r • freeWord w.toFreeMonoid := by
  change FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
    (MonoidAlgebra.mapDomain FreeSemigroup.toFreeMonoid (MonoidAlgebra.single w r)) = _
  rw [MonoidAlgebra.mapDomain_single, freeWord_single_symm]

theorem freeSemigroup_toFreeMonoid_length (w : FreeSemigroup X) :
    w.toFreeMonoid.length = w.length := by
  cases w
  rw [FreeSemigroup.toFreeMonoid_mk_eq_cons]
  rfl

theorem wordPolynomialEmbedding_truncation (s : ℕ) (p : WordPolynomial X) :
    wordPolynomialEmbedding (wordTruncation s p) = freeTruncation s (wordPolynomialEmbedding p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single w r =>
    rw [wordTruncation_single, wordPolynomialEmbedding_single, map_smul, freeTruncation_word,
      freeSemigroup_toFreeMonoid_length]
    split_ifs <;> simp [wordPolynomialEmbedding_single]

theorem wordPolynomialEmbedding_freeLieExpansion (p : FreeLieAlgebra ℚ X) :
    wordPolynomialEmbedding (freeLieWordExpansion p) = freeLieAssociativeExpansion p :=
  DFunLike.congr_fun wordPolynomialEmbedding_comp_freeLie p

theorem lie_lift_eq_of_freeTruncation_eq {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (f : X → L) {s : ℕ} (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    {p q : FreeLieAlgebra ℚ X}
    (h : freeTruncation s (freeLieAssociativeExpansion p) =
      freeTruncation s (freeLieAssociativeExpansion q)) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q := by
  apply lie_lift_eq_of_wordTruncation_eq f hnil
  apply wordPolynomialEmbedding_injective
  rw [wordPolynomialEmbedding_truncation, wordPolynomialEmbedding_truncation,
    wordPolynomialEmbedding_freeLieExpansion, wordPolynomialEmbedding_freeLieExpansion]
  exact h

theorem freeTruncation_eq_of_scaled_series_eq {s : ℕ} {p q : FreeAlgebra ℚ X}
    (h : truncatedSeriesMk s (freeScaleSeries p) = truncatedSeriesMk s (freeScaleSeries q)) :
    freeTruncation s p = freeTruncation s q := by
  rw [freeTruncation_apply, freeTruncation_apply]
  apply Finset.sum_congr rfl
  intro n hn
  exact (truncatedSeriesMk_eq_iff s _ _).mp h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

theorem lie_lift_eq_of_scaled_series_eq {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (f : X → L) {s : ℕ} (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    {p q : FreeLieAlgebra ℚ X}
    (h : truncatedSeriesMk s (freeScaleSeries (freeLieAssociativeExpansion p)) =
      truncatedSeriesMk s (freeScaleSeries (freeLieAssociativeExpansion q))) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q :=
  lie_lift_eq_of_freeTruncation_eq f hnil (freeTruncation_eq_of_scaled_series_eq h)

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

noncomputable def freeWordCoefficients : FreeAlgebra ℚ X →ₗ[ℚ] (FreeMonoid X →₀ ℚ) :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap.comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap

theorem freeWordCoefficients_word (w : FreeMonoid X) :
    freeWordCoefficients (freeWord w) = Finsupp.single w 1 := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeWord w)).coeff = _
  rw [freeWord_coeff]
  rfl

theorem freeWordCoefficients_truncation (s : ℕ) (p : FreeAlgebra ℚ X) (w : FreeMonoid X) :
    freeWordCoefficients (freeTruncation s p) w =
      if w.length ≤ s then freeWordCoefficients p w else 0 := by
  classical
  apply freeAlgebra_linear_induction (fun p =>
    freeWordCoefficients (freeTruncation s p) w =
      if w.length ≤ s then freeWordCoefficients p w else 0)
  · simp
  · intro p q hp hq
    simp only [map_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  · intro r p hp
    simp only [map_smul, Finsupp.smul_apply, hp]
    split_ifs <;> simp
  · intro v
    rw [freeTruncation_word]
    by_cases hv : v = w
    · subst v
      split_ifs <;> simp
    · split_ifs <;> simp [freeWordCoefficients_word, hv]

theorem freeWordCoefficients_embedding (p : WordPolynomial X) (w : FreeSemigroup X) :
    freeWordCoefficients (wordPolynomialEmbedding p) w.toFreeMonoid = p.coeff w := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
      (MonoidAlgebra.mapDomain FreeSemigroup.toFreeMonoid p))).coeff w.toFreeMonoid = _
  rw [AlgEquiv.apply_symm_apply]
  exact Finsupp.mapDomain_apply FreeSemigroup.toFreeMonoid_injective p.coeff w

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

theorem wordTruncation_homogeneous (s : ℕ) {n : ℕ} {p : WordPolynomial X}
    (hp : WordHomogeneous n p) :
    wordTruncation s p = if n ≤ s then p else 0 := by
  classical
  ext w
  rw [wordTruncation_coeff]
  by_cases hw : p.coeff w = 0
  · simp only [hw]
    split_ifs <;> simp [hw]
  · rw [hp w hw]
    split_ifs <;> rfl

theorem wordTruncation_freeLie_mem (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    wordTruncation s (freeLieWordExpansion p) ∈ lieWordSubalgebra := by
  apply freeLie_linear_induction (fun p =>
    wordTruncation s (freeLieWordExpansion p) ∈ lieWordSubalgebra)
  · simpa only [map_zero] using lieWordSubalgebra.zero_mem
  · intro p q hp hq
    rw [map_add, map_add]
    exact lieWordSubalgebra.add_mem hp hq
  · intro r p hp
    rw [map_smul, map_smul]
    exact lieWordSubalgebra.smul_mem r hp
  · intro t
    rw [freeLieWordExpansion_tree, wordTruncation_homogeneous s (commutatorTree_homogeneous t)]
    split_ifs
    · exact commutatorTree_mem_lieWordSubalgebra t
    · exact lieWordSubalgebra.zero_mem

noncomputable def freeLieTruncation (s : ℕ) : FreeLieAlgebra ℚ X →ₗ[ℚ] FreeLieAlgebra ℚ X :=
  (dynkinProjection (FreeLieAlgebra.of ℚ)).comp
    ((wordTruncation s).comp freeLieWordExpansion.toLinearMap)

theorem freeLieTruncation_expansion (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    freeLieWordExpansion (freeLieTruncation s p) = wordTruncation s (freeLieWordExpansion p) :=
  (lieWordProjection_eq_self_iff _).mpr (wordTruncation_freeLie_mem s p)

theorem freeLieTruncation_associativeExpansion (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    freeLieAssociativeExpansion (freeLieTruncation s p) =
      freeTruncation s (freeLieAssociativeExpansion p) := by
  rw [← wordPolynomialEmbedding_freeLieExpansion, freeLieTruncation_expansion,
    wordPolynomialEmbedding_truncation, wordPolynomialEmbedding_freeLieExpansion]

theorem freeLieTruncation_support_length (s : ℕ) (p : FreeLieAlgebra ℚ X)
    {w : FreeSemigroup X} (hw : w ∈ (freeLieWordExpansion (freeLieTruncation s p)).coeff.support) :
    w.length ≤ s := by
  have h := Finsupp.mem_support_iff.mp hw
  rw [freeLieTruncation_expansion, wordTruncation_coeff] at h
  by_contra hlen
  exact h (if_neg hlen)

theorem lift_freeLieTruncation {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (f : X → L) {s : ℕ} (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (p : FreeLieAlgebra ℚ X) :
    FreeLieAlgebra.lift ℚ f (freeLieTruncation s p) = FreeLieAlgebra.lift ℚ f p := by
  rw [← dynkinProjection_lift, freeLieTruncation_expansion,
    dynkinProjection_wordTruncation f hnil, dynkinProjection_lift]

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

noncomputable def freeWordSplits (w : FreeMonoid X) : Finset (FreeMonoid X × FreeMonoid X) := by
  classical
  exact (Finset.range (w.length + 1)).image (fun n =>
    (FreeMonoid.ofList (w.toList.take n), FreeMonoid.ofList (w.toList.drop n)))

theorem mem_freeWordSplits (w u v : FreeMonoid X) :
    (u, v) ∈ freeWordSplits w ↔ u * v = w := by
  classical
  unfold freeWordSplits
  constructor
  · intro h
    obtain ⟨n, _, hnv⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnv
    change FreeMonoid.ofList (w.toList.take n ++ w.toList.drop n) = w
    rw [List.take_append_drop]
    rfl
  · intro h
    subst w
    apply Finset.mem_image.mpr
    refine ⟨u.length, Finset.mem_range.mpr ?_, ?_⟩
    · rw [FreeMonoid.length_mul]
      omega
    · change (FreeMonoid.ofList ((u.toList ++ v.toList).take u.toList.length),
        FreeMonoid.ofList ((u.toList ++ v.toList).drop u.toList.length)) = (u, v)
      simp only [List.take_left, List.drop_left]
      rfl

theorem freeWordSplits_card_le (w : FreeMonoid X) : (freeWordSplits w).card ≤ w.length + 1 := by
  classical
  unfold freeWordSplits
  exact (Finset.card_image_le).trans_eq (Finset.card_range _)

theorem freeWordCoefficients_mul (p q : FreeAlgebra ℚ X) (w : FreeMonoid X) :
    freeWordCoefficients (p * q) w =
      ∑ uv ∈ freeWordSplits w, freeWordCoefficients p uv.1 * freeWordCoefficients q uv.2 := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p * q)).coeff w = _
  rw [map_mul]
  exact MonoidAlgebra.coeff_mul_antidiag _ _ _ _ (fun {uv} => mem_freeWordSplits w uv.1 uv.2)

end Erdos3

end

section

namespace Erdos3

variable {X : Type*}

def FreeCoefficientBound (s D M : ℕ) (p : FreeAlgebra ℚ X) : Prop :=
  ∀ w, w.length ≤ s → ∃ a : ℤ,
    (a : ℚ) = (D : ℚ) * freeWordCoefficients p w ∧ a.natAbs ≤ M

namespace FreeCoefficientBound

variable {s D E M N : ℕ} {p q : FreeAlgebra ℚ X}

theorem mono (hp : FreeCoefficientBound s D M p) (hMN : M ≤ N) :
    FreeCoefficientBound s D N p := by
  intro w hw
  obtain ⟨a, ha, hb⟩ := hp w hw
  exact ⟨a, ha, hb.trans hMN⟩

theorem zero (s D M : ℕ) : FreeCoefficientBound (X := X) s D M 0 := by
  intro w _
  refine ⟨0, ?_, Nat.zero_le _⟩
  simp

theorem word (s : ℕ) (w : FreeMonoid X) : FreeCoefficientBound s 1 1 (freeWord w) := by
  classical
  intro v _
  by_cases hv : w = v
  · refine ⟨1, ?_, by simp⟩
    simp [freeWordCoefficients_word, hv]
  · refine ⟨0, ?_, by simp⟩
    simp [freeWordCoefficients_word, hv]

theorem one (s : ℕ) : FreeCoefficientBound (X := X) s 1 1 1 := by
  simpa only [map_one] using word s (1 : FreeMonoid X)

theorem neg (hp : FreeCoefficientBound s D M p) : FreeCoefficientBound s D M (-p) := by
  intro w hw
  obtain ⟨a, ha, hb⟩ := hp w hw
  refine ⟨-a, ?_, by simpa using hb⟩
  simp only [Int.cast_neg, map_neg, Finsupp.neg_apply, mul_neg, ha]

theorem add_same (hp : FreeCoefficientBound s D M p) (hq : FreeCoefficientBound s D N q) :
    FreeCoefficientBound s D (M + N) (p + q) := by
  intro w hw
  obtain ⟨a, ha, hb⟩ := hp w hw
  obtain ⟨b, he, hf⟩ := hq w hw
  refine ⟨a + b, ?_, (Int.natAbs_add_le _ _).trans (Nat.add_le_add hb hf)⟩
  simp only [Int.cast_add, map_add, Finsupp.add_apply, mul_add, ha, he]

theorem enlarge_denominator (hp : FreeCoefficientBound s D M p) (E : ℕ) :
    FreeCoefficientBound s (E * D) (E * M) p := by
  intro w hw
  obtain ⟨a, ha, hb⟩ := hp w hw
  refine ⟨(E : ℤ) * a, ?_, ?_⟩
  · push_cast
    rw [ha, mul_assoc]
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Nat.mul_le_mul_left E hb

theorem smul {r : ℚ} {a : ℤ} (hp : FreeCoefficientBound s D M p)
    (ha : (a : ℚ) = (E : ℚ) * r) (hbound : a.natAbs ≤ N) :
    FreeCoefficientBound s (E * D) (N * M) (r • p) := by
  intro w hw
  obtain ⟨b, hb, hbM⟩ := hp w hw
  refine ⟨a * b, ?_, ?_⟩
  · simp only [Int.cast_mul, Nat.cast_mul, map_smul, Finsupp.smul_apply, smul_eq_mul, ha, hb]
    ring
  · simpa only [Int.natAbs_mul] using Nat.mul_le_mul hbound hbM

theorem mul (hp : FreeCoefficientBound s D M p) (hq : FreeCoefficientBound s E N q) :
    FreeCoefficientBound s (D * E) ((s + 1) * M * N) (p * q) := by
  classical
  intro w hw
  have hlen : ∀ uv ∈ freeWordSplits w, uv.1.length ≤ s ∧ uv.2.length ≤ s := by
    intro uv huv
    have hmul := (mem_freeWordSplits w uv.1 uv.2).mp huv
    have h := congrArg FreeMonoid.length hmul
    rw [FreeMonoid.length_mul] at h
    omega
  choose a ha haM using fun uv : freeWordSplits w => hp uv.val.1 (hlen uv uv.property).1
  choose b hb hbN using fun uv : freeWordSplits w => hq uv.val.2 (hlen uv uv.property).2
  refine ⟨∑ uv, a uv * b uv, ?_, ?_⟩
  · push_cast
    simp_rw [ha, hb]
    rw [freeWordCoefficients_mul, Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro uv _
    ring
  · calc
      _ ≤ ∑ uv, (a uv * b uv).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _uv : freeWordSplits w, M * N := by
        apply Finset.sum_le_sum
        intro uv _
        simpa only [Int.natAbs_mul] using Nat.mul_le_mul (haM uv) (hbN uv)
      _ = (freeWordSplits w).card * (M * N) := by simp
      _ ≤ (s + 1) * (M * N) := Nat.mul_le_mul_right _
        ((freeWordSplits_card_le w).trans (Nat.add_le_add_right hw 1))
      _ = _ := by ring

theorem pow (hp : FreeCoefficientBound s D M p) (n : ℕ) :
    FreeCoefficientBound s (D ^ n) (((s + 1) * M) ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using one s
  | succ n ih =>
    simpa only [pow_succ, mul_assoc, Nat.mul_left_comm] using ih.mul hp

theorem sum_finset {ι : Type*} (t : Finset ι) (f : ι → FreeAlgebra ℚ X)
    (hf : ∀ i ∈ t, FreeCoefficientBound s D M (f i)) :
    FreeCoefficientBound s D (t.card * M) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero s D 0
  | @insert i t hi ih =>
    have h := (hf i (Finset.mem_insert_self _ _)).add_same
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_mul, one_mul, Nat.add_comm] using h

theorem list_prod (f : List (FreeAlgebra ℚ X)) (hf : ∀ p ∈ f, FreeCoefficientBound s D M p) :
    FreeCoefficientBound s (D ^ f.length) (((s + 1) * M) ^ f.length) f.prod := by
  induction f with
  | nil => simpa using one s
  | cons p ps ih =>
    have h := (hf p List.mem_cons_self).mul (ih (fun q hq => hf q (List.mem_cons_of_mem p hq)))
    simpa only [List.prod_cons, List.length_cons, pow_succ', mul_assoc] using h

theorem rationalHeight (hp : FreeCoefficientBound s D M p) (hD : 0 < D)
    (w : FreeMonoid X) (hw : w.length ≤ s) :
    RationalHeightLE (freeWordCoefficients p w) (max D M) := by
  obtain ⟨a, ha, hb⟩ := hp w hw
  have heq : freeWordCoefficients p w = (a : ℚ) / (D : ℤ) := by
    apply (eq_div_iff (by exact_mod_cast hD.ne')).mpr
    simpa only [Int.cast_natCast, mul_comm] using ha.symm
  rw [heq]
  apply rationalHeightLE_fraction a (D : ℤ) (by exact_mod_cast hD.ne')
  · exact hb.trans (le_max_right _ _)
  · simpa only [Int.natAbs_natCast] using le_max_left D M

end FreeCoefficientBound

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open PowerSeries Finset

section Ring
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

noncomputable def nilpotentSeries (f : PowerSeries ℚ) (a : A) : A :=
  ∑ i ∈ range (nilpotencyClass a), coeff i f • a ^ i

theorem nilpotentSeries_eq_sum (f : PowerSeries ℚ) {a : A} {k : ℕ} (h : a ^ k = 0) :
    nilpotentSeries f a = ∑ i ∈ range k, coeff i f • a ^ i := by
  unfold nilpotentSeries
  have hle : nilpotencyClass a ≤ k := csInf_le' h
  apply sum_subset (range_mono hle)
  intro i hi hnot
  rw [pow_eq_zero_of_le (Nat.le_of_not_gt (by simpa using hnot))
    (pow_nilpotencyClass ⟨k, h⟩), smul_zero]

theorem nilpotentSeries_eq_finsum (f : PowerSeries ℚ) {a : A} (ha : IsNilpotent a) :
    nilpotentSeries f a = ∑ᶠ i : ℕ, coeff i f • a ^ i := by
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  have he : a ^ i = 0 := pow_eq_zero_of_le
    (Nat.le_of_not_gt (by simpa using hn)) (pow_nilpotencyClass ha)
  exact hi (by simp [he])

theorem map_nilpotentSeries (f : PowerSeries ℚ) {a : A} (ha : IsNilpotent a)
    (φ : A →ₐ[ℚ] B) : φ (nilpotentSeries f a) = nilpotentSeries f (φ a) := by
  obtain ⟨k, hk⟩ := ha
  have hk' : (φ a) ^ k = 0 := by rw [← map_pow, hk, map_zero]
  simp [nilpotentSeries_eq_sum f hk, nilpotentSeries_eq_sum f hk']

theorem nilpotentSeries_exp (a : A) :
    nilpotentSeries (PowerSeries.exp ℚ) a = IsNilpotent.exp a := by
  simp [nilpotentSeries, IsNilpotent.exp, coeff_exp, one_div]

end Ring

section CommRing
variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
theorem hasSubst_C_nilpotent {a : A} (ha : IsNilpotent a) :
    HasSubst (C a : PowerSeries A) := by
  change IsNilpotent (constantCoeff (C a))
  simpa only [constantCoeff_C] using ha

theorem subst_C_nilpotent_eq (f : PowerSeries ℚ) {a : A} (ha : IsNilpotent a) :
    f.subst (C a : PowerSeries A) = C (nilpotentSeries f a) := by
  ext n
  rw [coeff_subst' (hasSubst_C_nilpotent ha)]
  simp only [← map_pow, coeff_C]
  cases n with
  | zero => simp only [ite_true, nilpotentSeries_eq_finsum f ha]
  | succ n => simp

noncomputable def nilpotentSeriesHom {a : A} (ha : IsNilpotent a) :
    PowerSeries ℚ →ₐ[ℚ] A :=
  constantCoeff.toRatAlgHom.comp (substAlgHom (hasSubst_C_nilpotent ha))

theorem nilpotentSeriesHom_apply {a : A} (ha : IsNilpotent a) (f : PowerSeries ℚ) :
    nilpotentSeriesHom ha f = nilpotentSeries f a := by
  simp only [nilpotentSeriesHom, AlgHom.comp_apply, RingHom.toRatAlgHom_apply,
    coe_substAlgHom, subst_C_nilpotent_eq f ha, constantCoeff_C]

theorem nilpotentSeries_X {a : A} (ha : IsNilpotent a) :
    nilpotentSeries X a = a := by
  have h := subst_X (R := ℚ) (hasSubst_C_nilpotent ha)
  rw [subst_C_nilpotent_eq _ ha] at h
  exact C_injective h

theorem isNilpotent_nilpotentSeries {a : A} (ha : IsNilpotent a)
    {g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    IsNilpotent (nilpotentSeries g a) := by
  have h := (HasSubst.of_constantCoeff_zero' hg).comp (hasSubst_C_nilpotent ha)
  change IsNilpotent (nilpotentSeriesHom ha g) at h
  rwa [nilpotentSeriesHom_apply] at h

theorem nilpotentSeries_subst {a : A} (ha : IsNilpotent a)
    (f : PowerSeries ℚ) {g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    nilpotentSeries (f.subst g) a = nilpotentSeries f (nilpotentSeries g a) := by
  have h := subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hg)
    (hasSubst_C_nilpotent ha) f
  rw [subst_C_nilpotent_eq _ ha, subst_C_nilpotent_eq _ ha,
    subst_C_nilpotent_eq _ (isNilpotent_nilpotentSeries ha hg)] at h
  exact C_injective h

end CommRing
end Erdos3

end

section

namespace Erdos3

open PowerSeries

section Ring
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

noncomputable def nilpotentLog (a : A) : A := nilpotentSeries (log ℚ) a

theorem nilpotentLog_eq_sum {a : A} {k : ℕ} (h : a ^ k = 0) :
    nilpotentLog a = ∑ i ∈ Finset.range k, ((-1 : ℚ) ^ (i + 1) / i) • a ^ i := by
  rw [nilpotentLog, nilpotentSeries_eq_sum _ h]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hzero : i = 0
  · simp [hzero]
  · simp [coeff_log, hzero]

theorem nilpotentLog_zero : nilpotentLog (0 : A) = 0 := by
  simp [nilpotentLog_eq_sum (pow_one (0 : A))]

theorem map_nilpotentLog {a : A} (ha : IsNilpotent a) (φ : A →ₐ[ℚ] B) :
    φ (nilpotentLog a) = nilpotentLog (φ a) := map_nilpotentSeries _ ha φ

end Ring

section CommRing
variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem isNilpotent_nilpotentLog_comm {a : A} (ha : IsNilpotent a) :
    IsNilpotent (nilpotentLog a) := isNilpotent_nilpotentSeries ha constantCoeff_log

theorem exp_nilpotentLog_comm {a : A} (ha : IsNilpotent a) :
    IsNilpotent.exp (nilpotentLog a) = 1 + a := by
  have h := nilpotentSeries_subst ha (exp ℚ) (g := log ℚ) constantCoeff_log
  rw [formal_exp_log, ← nilpotentSeriesHom_apply ha, map_add, map_one,
    nilpotentSeriesHom_apply, nilpotentSeries_X ha, nilpotentSeries_exp] at h
  exact h.symm

theorem nilpotentLog_exp_sub_one_comm {a : A} (ha : IsNilpotent a) :
    nilpotentLog (IsNilpotent.exp a - 1) = a := by
  have h := nilpotentSeries_subst ha (log ℚ) (g := exp ℚ - 1)
    (by simp [constantCoeff_exp])
  rw [formal_log_exp, nilpotentSeries_X ha, ← nilpotentSeriesHom_apply ha,
    map_sub, map_one, nilpotentSeriesHom_apply, nilpotentSeries_exp] at h
  exact h.symm

end CommRing

section Ring
variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem exp_nilpotentLog {a : A} (ha : IsNilpotent a) :
    IsNilpotent.exp (nilpotentLog a) = 1 + a := by
  let S := Algebra.adjoin ℚ ({a} : Set A)
  let x : S := ⟨a, Algebra.self_mem_adjoin_singleton ℚ a⟩
  have hx : IsNilpotent x :=
    (IsNilpotent.map_iff (f := S.val) Subtype.val_injective).mp ha
  have h := congrArg S.val (exp_nilpotentLog_comm hx)
  rw [IsNilpotent.map_exp (isNilpotent_nilpotentLog_comm hx),
    map_nilpotentLog hx, map_add, map_one] at h
  exact h

theorem nilpotentLog_exp_sub_one {a : A} (ha : IsNilpotent a) :
    nilpotentLog (IsNilpotent.exp a - 1) = a := by
  let S := Algebra.adjoin ℚ ({a} : Set A)
  let x : S := ⟨a, Algebra.self_mem_adjoin_singleton ℚ a⟩
  have hx : IsNilpotent x :=
    (IsNilpotent.map_iff (f := S.val) Subtype.val_injective).mp ha
  have h := congrArg S.val (nilpotentLog_exp_sub_one_comm hx)
  rw [map_nilpotentLog (IsNilpotent.isNilpotent_exp_sub_one hx), map_sub, map_one,
    IsNilpotent.map_exp hx] at h
  exact h

theorem exp_injective_on_nilpotents {a b : A} (ha : IsNilpotent a)
    (hb : IsNilpotent b) (h : IsNilpotent.exp a = IsNilpotent.exp b) : a = b := by
  rw [← nilpotentLog_exp_sub_one ha, ← nilpotentLog_exp_sub_one hb, h]

end Ring
end Erdos3

end

section

namespace Erdos3

open PowerSeries Finset

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem nonUnitalSubalgebra_pow_mem (I : NonUnitalSubalgebra ℚ A) {a : A}
    (ha : a ∈ I) {n : ℕ} (hn : 0 < n) : a ^ n ∈ I := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  clear hn
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem ih ha

theorem nilpotentSeries_sub (f g : PowerSeries ℚ) (a : A) :
    nilpotentSeries (f - g) a = nilpotentSeries f a - nilpotentSeries g a := by
  simp [nilpotentSeries, sub_smul, sum_sub_distrib]

theorem nilpotentSeries_one {a : A} (ha : IsNilpotent a) :
    nilpotentSeries 1 a = 1 := by
  obtain ⟨k, hk⟩ := ha
  rw [nilpotentSeries_eq_sum _ (pow_eq_zero_of_le (Nat.le_succ k) hk)]
  simp [coeff_one]

theorem nilpotentSeries_mem (I : NonUnitalSubalgebra ℚ A) {a : A} (ha : a ∈ I)
    {f : PowerSeries ℚ} (hf : constantCoeff f = 0) : nilpotentSeries f a ∈ I := by
  apply I.sum_mem
  intro i hi
  by_cases hzero : i = 0
  · simp [hzero, coeff_zero_eq_constantCoeff, hf]
  · exact I.smul_mem _ (nonUnitalSubalgebra_pow_mem I ha (Nat.pos_of_ne_zero hzero))

theorem nilpotentLog_mem (I : NonUnitalSubalgebra ℚ A) {a : A} (ha : a ∈ I) :
    nilpotentLog a ∈ I := nilpotentSeries_mem I ha constantCoeff_log

theorem exp_sub_one_mem (I : NonUnitalSubalgebra ℚ A) {a : A}
    (ha : a ∈ I) (hna : IsNilpotent a) : IsNilpotent.exp a - 1 ∈ I := by
  rw [← nilpotentSeries_exp a, ← nilpotentSeries_one hna, ← nilpotentSeries_sub]
  exact nilpotentSeries_mem I ha (by simp [constantCoeff_exp])

theorem exp_mul_exp_sub_one_mem (I : NonUnitalSubalgebra ℚ A) {a b : A}
    (ha : a ∈ I) (hb : b ∈ I) (hna : IsNilpotent a) (hnb : IsNilpotent b) :
    IsNilpotent.exp a * IsNilpotent.exp b - 1 ∈ I := by
  have hpa := exp_sub_one_mem I ha hna
  have hpb := exp_sub_one_mem I hb hnb
  have hid : IsNilpotent.exp a * IsNilpotent.exp b - 1 =
      (IsNilpotent.exp a - 1) * (IsNilpotent.exp b - 1) +
        (IsNilpotent.exp a - 1) + (IsNilpotent.exp b - 1) := by noncomm_ring
  rw [hid]
  exact I.add_mem (I.add_mem (I.mul_mem hpa hpb) hpa) hpb

noncomputable def nilpotentBCH (a b : A) : A :=
  nilpotentLog (IsNilpotent.exp a * IsNilpotent.exp b - 1)

theorem nilpotentBCH_mem (I : NonUnitalSubalgebra ℚ A) {a b : A}
    (ha : a ∈ I) (hb : b ∈ I) (hna : IsNilpotent a) (hnb : IsNilpotent b) :
    nilpotentBCH a b ∈ I :=
  nilpotentLog_mem I (exp_mul_exp_sub_one_mem I ha hb hna hnb)

section NilAlgebra
variable (I : NonUnitalSubalgebra ℚ A) (hI : ∀ a ∈ I, IsNilpotent a)
include hI

theorem exp_nilpotentBCH {a b : A} (ha : a ∈ I) (hb : b ∈ I) :
    IsNilpotent.exp (nilpotentBCH a b) = IsNilpotent.exp a * IsNilpotent.exp b := by
  have hn := hI _ (exp_mul_exp_sub_one_mem I ha hb (hI _ ha) (hI _ hb))
  rw [nilpotentBCH, exp_nilpotentLog hn]
  abel

theorem nilpotentBCH_assoc {a b c : A} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    nilpotentBCH (nilpotentBCH a b) c = nilpotentBCH a (nilpotentBCH b c) := by
  have hab := nilpotentBCH_mem I ha hb (hI _ ha) (hI _ hb)
  have hbc := nilpotentBCH_mem I hb hc (hI _ hb) (hI _ hc)
  apply exp_injective_on_nilpotents
    (hI _ (nilpotentBCH_mem I hab hc (hI _ hab) (hI _ hc)))
    (hI _ (nilpotentBCH_mem I ha hbc (hI _ ha) (hI _ hbc)))
  rw [exp_nilpotentBCH I hI hab hc, exp_nilpotentBCH I hI ha hbc,
    exp_nilpotentBCH I hI ha hb, exp_nilpotentBCH I hI hb hc, mul_assoc]

end NilAlgebra

theorem nilpotentBCH_zero_left {a : A} (ha : IsNilpotent a) : nilpotentBCH 0 a = a := by
  simp only [nilpotentBCH, IsNilpotent.exp_zero, one_mul, nilpotentLog_exp_sub_one ha]

theorem nilpotentBCH_neg_left {a : A} (ha : IsNilpotent a) : nilpotentBCH (-a) a = 0 := by
  rw [nilpotentBCH, IsNilpotent.exp_neg_mul_exp_self ha, sub_self, nilpotentLog_zero]

theorem nilpotentBCH_eq_add_of_commute {a b : A} (ha : IsNilpotent a)
    (hb : IsNilpotent b) (hab : Commute a b) : nilpotentBCH a b = a + b := by
  rw [nilpotentBCH, ← IsNilpotent.exp_add_of_commute hab ha hb,
    nilpotentLog_exp_sub_one (hab.isNilpotent_add ha hb)]

end Erdos3

end

section

namespace Erdos3

open Finset

variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

noncomputable def finiteExp (k : ℕ) (a : A) : A :=
  ∑ i ∈ range k, (i.factorial : ℚ)⁻¹ • a ^ i

noncomputable def finiteLog (k : ℕ) (a : A) : A :=
  ∑ i ∈ range k, ((-1 : ℚ) ^ (i + 1) / i) • a ^ i

theorem map_finiteExp (φ : A →ₐ[ℚ] B) (k : ℕ) (a : A) :
    φ (finiteExp k a) = finiteExp k (φ a) := by simp [finiteExp]

theorem map_finiteLog (φ : A →ₐ[ℚ] B) (k : ℕ) (a : A) :
    φ (finiteLog k a) = finiteLog k (φ a) := by simp [finiteLog]

theorem finiteExp_eq_exp {a : A} {k : ℕ} (h : a ^ k = 0) :
    finiteExp k a = IsNilpotent.exp a := (IsNilpotent.exp_eq_sum h).symm

theorem finiteLog_eq_log {a : A} {k : ℕ} (h : a ^ k = 0) :
    finiteLog k a = nilpotentLog a := (nilpotentLog_eq_sum h).symm

noncomputable def bchPolynomial (k : ℕ) : FreeAlgebra ℚ (Fin 2) :=
  finiteLog k (finiteExp k (FreeAlgebra.ι ℚ 0) * finiteExp k (FreeAlgebra.ι ℚ 1) - 1)

noncomputable def bchPolynomialEval (a b : A) : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] A :=
  FreeAlgebra.lift ℚ ![a, b]

theorem bchPolynomialEval_formula (k : ℕ) (a b : A) :
    bchPolynomialEval a b (bchPolynomial k) =
      finiteLog k (finiteExp k a * finiteExp k b - 1) := by
  simp [bchPolynomial, bchPolynomialEval, map_finiteLog, map_finiteExp]

theorem bchPolynomialEval_eq (I : NonUnitalSubalgebra ℚ A) {k : ℕ}
    (hI : ∀ a ∈ I, a ^ k = 0) {a b : A} (ha : a ∈ I) (hb : b ∈ I) :
    bchPolynomialEval a b (bchPolynomial k) = nilpotentBCH a b := by
  have hna : IsNilpotent a := ⟨k, hI a ha⟩
  have hnb : IsNilpotent b := ⟨k, hI b hb⟩
  rw [bchPolynomialEval_formula, finiteExp_eq_exp (hI a ha), finiteExp_eq_exp (hI b hb),
    finiteLog_eq_log (hI _ (exp_mul_exp_sub_one_mem I ha hb hna hnb))]
  rfl

theorem map_nilpotentBCH (I : NonUnitalSubalgebra ℚ A)
    (hI : ∀ a ∈ I, IsNilpotent a) (φ : A →ₐ[ℚ] B) {a b : A}
    (ha : a ∈ I) (hb : b ∈ I) : φ (nilpotentBCH a b) = nilpotentBCH (φ a) (φ b) := by
  rw [nilpotentBCH, map_nilpotentLog (hI _
    (exp_mul_exp_sub_one_mem I ha hb (hI _ ha) (hI _ hb))), map_sub, map_mul, map_one,
    IsNilpotent.map_exp (hI _ ha), IsNilpotent.map_exp (hI _ hb), nilpotentBCH]

end Erdos3

end

section

namespace Erdos3
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

theorem nilpotentBCH_commuting_maps
    (I : NonUnitalSubalgebra ℚ A) (hI : ∀ a ∈ I, IsNilpotent a)
    (J : NonUnitalSubalgebra ℚ B) (hJ : ∀ b ∈ J, IsNilpotent b)
    (L R : A →ₐ[ℚ] B) (hL : ∀ a ∈ I, L a ∈ J) (hR : ∀ a ∈ I, R a ∈ J)
    (hcomm : ∀ a b, Commute (L a) (R b)) {a b : A} (ha : a ∈ I) (hb : b ∈ I) :
    nilpotentBCH (L a + R a) (L b + R b) = L (nilpotentBCH a b) + R (nilpotentBCH a b) := by
  have hc := nilpotentBCH_mem I ha hb (hI _ ha) (hI _ hb)
  have hca := J.add_mem (hL _ ha) (hR _ ha)
  have hcb := J.add_mem (hL _ hb) (hR _ hb)
  apply exp_injective_on_nilpotents
    (hJ _ (nilpotentBCH_mem J hca hcb (hJ _ hca) (hJ _ hcb)))
    (hJ _ (J.add_mem (hL _ hc) (hR _ hc)))
  rw [exp_nilpotentBCH J hJ hca hcb,
    IsNilpotent.exp_add_of_commute (hcomm a a) (hJ _ (hL _ ha)) (hJ _ (hR _ ha)),
    IsNilpotent.exp_add_of_commute (hcomm b b) (hJ _ (hL _ hb)) (hJ _ (hR _ hb)),
    IsNilpotent.exp_add_of_commute (hcomm _ _) (hJ _ (hL _ hc)) (hJ _ (hR _ hc)),
    ← IsNilpotent.map_exp (hI _ ha) L, ← IsNilpotent.map_exp (hI _ ha) R,
    ← IsNilpotent.map_exp (hI _ hb) L, ← IsNilpotent.map_exp (hI _ hb) R,
    ← IsNilpotent.map_exp (hI _ hc) L, ← IsNilpotent.map_exp (hI _ hc) R,
    exp_nilpotentBCH I hI ha hb, map_mul, map_mul]
  exact (hcomm (IsNilpotent.exp b) (IsNilpotent.exp a)).symm.mul_mul_mul_comm _ _

end Erdos3

end

section

namespace Erdos3

variable (A : Type*) [Ring A] [Algebra ℚ A]

structure NilpotentAlgebraFiltration (s : ℕ) where
  layer : ℕ → Submodule ℚ A
  antitone : Antitone layer
  zero_eq_top : layer 0 = ⊤
  mul_mem : ∀ {i j : ℕ} {a b : A}, a ∈ layer i → b ∈ layer j → a * b ∈ layer (i + j)
  terminal : layer (s + 1) = ⊥

namespace NilpotentAlgebraFiltration
variable {A} {s : ℕ} (F : NilpotentAlgebraFiltration A s)

def layerAlgebra (i : ℕ) : NonUnitalSubalgebra ℚ A where
  carrier := F.layer i
  zero_mem' := (F.layer i).zero_mem
  add_mem' := (F.layer i).add_mem
  smul_mem' c _ hx := (F.layer i).smul_mem c hx
  mul_mem' ha hb := F.antitone (Nat.le_add_right i i) (F.mul_mem ha hb)

theorem pow_mem {i : ℕ} {a : A} (ha : a ∈ F.layer i) (n : ℕ) :
    a ^ n ∈ F.layer (n * i) := by
  induction n with
  | zero => simp [F.zero_eq_top]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact F.mul_mem ih ha

theorem pow_eq_zero {i : ℕ} (hi : 1 ≤ i) {a : A} (ha : a ∈ F.layer i) :
    a ^ (s + 1) = 0 := by
  have h := F.antitone (Nat.le_mul_of_pos_right (s + 1) hi) (F.pow_mem ha (s + 1))
  simpa only [F.terminal, Submodule.mem_bot] using h

theorem isNilpotent_of_mem {i : ℕ} (hi : 1 ≤ i) {a : A} (ha : a ∈ F.layer i) :
    IsNilpotent a := ⟨s + 1, F.pow_eq_zero hi ha⟩

theorem positive_nilpotent : ∀ a ∈ F.layerAlgebra 1, IsNilpotent a :=
  fun _ ha => F.isNilpotent_of_mem le_rfl ha

theorem bchPolynomial_formula {a b : A} (ha : a ∈ F.layer 1) (hb : b ∈ F.layer 1) :
    bchPolynomialEval a b (bchPolynomial (s + 1)) = nilpotentBCH a b :=
  bchPolynomialEval_eq (F.layerAlgebra 1) (fun _ hx => F.pow_eq_zero le_rfl hx) ha hb

theorem bch_mem {i : ℕ} (hi : 1 ≤ i) {a b : A}
    (ha : a ∈ F.layer i) (hb : b ∈ F.layer i) : nilpotentBCH a b ∈ F.layer i :=
  nilpotentBCH_mem (F.layerAlgebra i) ha hb
    (F.isNilpotent_of_mem hi ha) (F.isNilpotent_of_mem hi hb)

theorem exp_sub_one_mem_layer {i : ℕ} {a : A} (ha : a ∈ F.layer i)
    (hna : IsNilpotent a) : IsNilpotent.exp a - 1 ∈ F.layer i :=
  exp_sub_one_mem (F.layerAlgebra i) ha hna

end NilpotentAlgebraFiltration
end Erdos3

end

section

namespace Erdos3
open TensorProduct
variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

theorem seriesMap_commute (L R : A →ₐ[ℚ] B) (hcomm : ∀ a b, Commute (L a) (R b))
    (f g : PowerSeries A) : Commute (PowerSeries.mapAlgHom L f) (PowerSeries.mapAlgHom R g) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  conv_rhs => rw [← Finset.HasAntidiagonal.map_swap_antidiagonal]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  apply Finset.sum_congr rfl
  intro ij _
  exact (hcomm _ _).eq

theorem truncatedSeriesMap_commute (s : ℕ) (L R : A →ₐ[ℚ] B)
    (hcomm : ∀ a b, Commute (L a) (R b)) (p q : TruncatedSeries A s) :
    Commute (truncatedSeriesMap s L p) (truncatedSeriesMap s R q) := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  obtain ⟨g, rfl⟩ := truncatedSeriesMk_surjective s q
  exact (seriesMap_commute L R hcomm f g).map (truncatedSeriesMk s)

variable {X : Type*}

def TruncatedPrimitive {s : ℕ} (p : TruncatedSeries (FreeAlgebra ℚ X) s) : Prop :=
  truncatedSeriesMap s freeCoproduct p =
    truncatedSeriesMap s Algebra.TensorProduct.includeLeft p +
      truncatedSeriesMap s Algebra.TensorProduct.includeRight p

theorem TruncatedPrimitive.coeff {s : ℕ} {p : TruncatedSeries (FreeAlgebra ℚ X) s}
    (hp : TruncatedPrimitive p) (n : ℕ) (hn : n ≤ s) :
    FreePrimitive (truncatedSeriesCoeff s n hn p) := by
  have h := congrArg (truncatedSeriesCoeff s n hn) hp
  simpa only [FreePrimitive, truncatedSeriesCoeff_map, map_add, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply] using h

theorem truncatedPrimitive_iff_coeff {s : ℕ} (p : TruncatedSeries (FreeAlgebra ℚ X) s) :
    TruncatedPrimitive p ↔ ∀ n (hn : n ≤ s), FreePrimitive (truncatedSeriesCoeff s n hn p) := by
  refine ⟨fun hp n hn => hp.coeff n hn, fun h => ?_⟩
  apply truncatedSeries_ext
  intro n hn
  simpa only [FreePrimitive, truncatedSeriesCoeff_map, map_add, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply] using h n hn

theorem TruncatedPrimitive.bch {s : ℕ} {p q : TruncatedSeries (FreeAlgebra ℚ X) s}
    (hp : TruncatedPrimitive p) (hq : TruncatedPrimitive q)
    (hp0 : p ∈ truncatedSeriesPositive s) (hq0 : q ∈ truncatedSeriesPositive s) :
    TruncatedPrimitive (nilpotentBCH p q) := by
  let I := truncatedSeriesPositive (A := FreeAlgebra ℚ X) s
  let J := truncatedSeriesPositive (A := FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s
  let D : TruncatedSeries (FreeAlgebra ℚ X) s →ₐ[ℚ]
      TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s :=
    truncatedSeriesMap s freeCoproduct
  let L : TruncatedSeries (FreeAlgebra ℚ X) s →ₐ[ℚ]
      TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s :=
    truncatedSeriesMap s Algebra.TensorProduct.includeLeft
  let R : TruncatedSeries (FreeAlgebra ℚ X) s →ₐ[ℚ]
      TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s :=
    truncatedSeriesMap s Algebra.TensorProduct.includeRight
  have hI : ∀ a ∈ I, IsNilpotent a := fun _ ha => truncatedSeriesPositive_nilpotent ha
  have hJ : ∀ a ∈ J, IsNilpotent a := fun _ ha => truncatedSeriesPositive_nilpotent ha
  change D (nilpotentBCH p q) = L (nilpotentBCH p q) + R (nilpotentBCH p q)
  calc
    D (nilpotentBCH p q) = nilpotentBCH (D p) (D q) :=
      map_nilpotentBCH (A := TruncatedSeries (FreeAlgebra ℚ X) s)
        (B := TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s)
        I hI D (a := p) (b := q) hp0 hq0
    _ = nilpotentBCH (L p + R p) (L q + R q) := congrArg₂ nilpotentBCH hp hq
    _ = L (nilpotentBCH p q) + R (nilpotentBCH p q) := ?_
  apply nilpotentBCH_commuting_maps (A := TruncatedSeries (FreeAlgebra ℚ X) s)
    (B := TruncatedSeries (FreeAlgebra ℚ X ⊗[ℚ] FreeAlgebra ℚ X) s) I hI J hJ L R
    (fun _ ha => truncatedSeriesMap_positive s _ ha)
    (fun _ ha => truncatedSeriesMap_positive s _ ha) _ hp0 hq0
  intro a b
  apply truncatedSeriesMap_commute
  intro u v
  change (u ⊗ₜ[ℚ] 1) * (1 ⊗ₜ[ℚ] v) = (1 ⊗ₜ[ℚ] v) * (u ⊗ₜ[ℚ] 1)
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Erdos3

end

section

namespace Erdos3
variable {X : Type*}
local instance r1AssociativeLieRing5 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

noncomputable def scaledFreeGenerator (s : ℕ) (x : X) : TruncatedSeries (FreeAlgebra ℚ X) s :=
  truncatedSeriesMk s (PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x))

theorem scaledFreeGenerator_positive (s : ℕ) (x : X) :
    scaledFreeGenerator s x ∈ truncatedSeriesPositive s := by
  rw [mem_truncatedSeriesPositive]
  change PowerSeries.constantCoeff (PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x)) = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]
  rfl

theorem scaledFreeGenerator_primitive (s : ℕ) (x : X) :
    TruncatedPrimitive (scaledFreeGenerator s x) := by
  apply (truncatedPrimitive_iff_coeff _).mpr
  intro n hn
  change FreePrimitive (PowerSeries.coeff n (PowerSeries.monomial 1 (FreeAlgebra.ι ℚ x)))
  rw [PowerSeries.coeff_monomial]
  split_ifs
  · exact freePrimitive_generator x
  · simp [FreePrimitive]

theorem scaled_bchPolynomial (s : ℕ) :
    truncatedSeriesMk s (freeScaleSeries (bchPolynomial (s + 1))) =
      nilpotentBCH (scaledFreeGenerator s (0 : Fin 2)) (scaledFreeGenerator s (1 : Fin 2)) := by
  have h := bchPolynomialEval_eq (A := TruncatedSeries (FreeAlgebra ℚ (Fin 2)) s)
    (truncatedSeriesPositive s) (k := s + 1)
    (fun _ ha => truncatedSeriesPositive_pow ha)
    (a := scaledFreeGenerator s (0 : Fin 2)) (b := scaledFreeGenerator s (1 : Fin 2))
    (scaledFreeGenerator_positive s (0 : Fin 2)) (scaledFreeGenerator_positive s (1 : Fin 2))
  rw [bchPolynomialEval_formula] at h
  simpa only [bchPolynomial, map_finiteLog, map_sub, map_mul, map_one, map_finiteExp,
    freeScaleSeries_generator, scaledFreeGenerator] using h

theorem bchHomogeneousPart_primitive (s n : ℕ) (hn : n ≤ s) :
    FreePrimitive (freeHomogeneousPart n (bchPolynomial (s + 1))) := by
  have h := (scaledFreeGenerator_primitive s (0 : Fin 2)).bch
    (scaledFreeGenerator_primitive s (1 : Fin 2))
    (scaledFreeGenerator_positive s (0 : Fin 2)) (scaledFreeGenerator_positive s (1 : Fin 2))
  rw [← scaled_bchPolynomial] at h
  exact h.coeff n hn

theorem bchHomogeneousPart_mem (s n : ℕ) (hn : n ≤ s) :
    freeHomogeneousPart n (bchPolynomial (s + 1)) ∈ freeAssociativeLieSubalgebra :=
  (bchHomogeneousPart_primitive s n hn).mem

theorem bchTruncation_mem (s : ℕ) :
    freeTruncation s (bchPolynomial (s + 1)) ∈ freeAssociativeLieSubalgebra := by
  rw [freeTruncation_apply]
  apply freeAssociativeLieSubalgebra.sum_mem
  intro n hn
  exact bchHomogeneousPart_mem s n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

noncomputable def bchLiePolynomial (s : ℕ) : FreeLieAlgebra ℚ (Fin 2) :=
  Classical.choose (bchTruncation_mem s)

theorem bchLiePolynomial_expansion (s : ℕ) :
    freeLieAssociativeExpansion (bchLiePolynomial s) = freeTruncation s (bchPolynomial (s + 1)) :=
  Classical.choose_spec (bchTruncation_mem s)

noncomputable def lieBCH {L : Type*} [LieRing L] [LieAlgebra ℚ L] (s : ℕ) (a b : L) : L :=
  FreeLieAlgebra.lift ℚ ![a, b] (bchLiePolynomial s)

end Erdos3

end

section

namespace Erdos3

noncomputable def bchWordCoefficients (s : ℕ) : FreeSemigroup (Fin 2) →₀ ℚ :=
  (freeLieWordExpansion (bchLiePolynomial s)).coeff

noncomputable def bchBracketSupport (s : ℕ) : Finset (FreeSemigroup (Fin 2)) :=
  (bchWordCoefficients s).support

noncomputable def bchBracketCoefficient (s : ℕ) (w : FreeSemigroup (Fin 2)) : ℚ :=
  bchWordCoefficients s w / w.length

theorem bchWordExpansion_truncation (s : ℕ) :
    wordTruncation s (freeLieWordExpansion (bchLiePolynomial s)) =
      freeLieWordExpansion (bchLiePolynomial s) := by
  apply wordPolynomialEmbedding_injective
  rw [wordPolynomialEmbedding_truncation, wordPolynomialEmbedding_freeLieExpansion,
    bchLiePolynomial_expansion, freeTruncation_idempotent]

theorem bchBracketSupport_length (s : ℕ) {w : FreeSemigroup (Fin 2)}
    (hw : w ∈ bchBracketSupport s) : w.length ≤ s := by
  have h := congrArg (fun p : WordPolynomial (Fin 2) => p.coeff w) (bchWordExpansion_truncation s)
  rw [wordTruncation_coeff] at h
  by_contra hgt
  rw [if_neg hgt] at h
  exact (Finsupp.mem_support_iff.mp hw) h.symm

theorem lieBCH_bracket_formula {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (s : ℕ) (a b : L) :
    lieBCH s a b = ∑ w ∈ bchBracketSupport s, bchBracketCoefficient s w • dynkinWord ![a, b] w := by
  rw [lieBCH, ← dynkinProjection_lift]
  change (bchWordCoefficients s).sum (fun w r => r • ((w.length : ℚ)⁻¹ • dynkinWord ![a, b] w)) = _
  simp only [Finsupp.sum, bchBracketSupport, bchBracketCoefficient, smul_smul, div_eq_mul_inv]

noncomputable def bchCoefficientHeight (s : ℕ) : ℕ :=
  1 + (bchBracketSupport s).sup (fun w =>
    max (bchBracketCoefficient s w).num.natAbs (bchBracketCoefficient s w).den)

theorem bchBracketCoefficient_height (s : ℕ) {w : FreeSemigroup (Fin 2)}
    (hw : w ∈ bchBracketSupport s) : RationalHeightLE (bchBracketCoefficient s w) (bchCoefficientHeight s) := by
  have h := Finset.le_sup (f := fun w =>
    max (bchBracketCoefficient s w).num.natAbs (bchBracketCoefficient s w).den) hw
  constructor
  · exact (le_max_left _ _).trans (h.trans (Nat.le_add_left _ 1))
  · exact (le_max_right _ _).trans (h.trans (Nat.le_add_left _ 1))

theorem exists_bch_integer_coefficients (s : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ bchCoefficientHeight s ^ (bchBracketSupport s).card ∧
      ∃ c : (w : FreeSemigroup (Fin 2)) → w ∈ bchBracketSupport s → ℤ,
        (∀ w hw, (c w hw : ℚ) = (D : ℚ) * bchBracketCoefficient s w) ∧
        ∀ w hw, (c w hw).natAbs ≤ bchCoefficientHeight s ^ (bchBracketSupport s).card := by
  classical
  let q : bchBracketSupport s → ℚ := fun w => bchBracketCoefficient s w
  have hq : ∀ w, RationalHeightLE (q w) (bchCoefficientHeight s) :=
    fun w => bchBracketCoefficient_height s w.property
  obtain ⟨D, hD, hDb, c, hc, hcb⟩ := exists_bounded_integer_array q hq
  refine ⟨D, hD, ?_, (fun w hw => c ⟨w, hw⟩), ?_, ?_⟩
  · simpa only [Fintype.card_coe] using hDb
  · intro w hw
    exact hc ⟨w, hw⟩
  · intro w hw
    simpa only [Fintype.card_coe] using hcb ⟨w, hw⟩

end Erdos3

end

section

namespace Erdos3
variable {X A : Type*} [Ring A] [Algebra ℚ A]
local instance r1AssociativeLieRing6 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

namespace NilpotentAlgebraFiltration
variable {s : ℕ} (F : NilpotentAlgebraFiltration A s) (f : X → A)

theorem eval_freeWord_mem (hf : ∀ x, f x ∈ F.layer 1) (w : FreeMonoid X) :
    FreeAlgebra.lift ℚ f (freeWord w) ∈ F.layer w.length := by
  induction w using freeMonoid_induction_right with
  | h1 => simp [F.zero_eq_top]
  | hstep w x hw =>
    rw [map_mul, map_mul, freeWord_of, FreeAlgebra.lift_ι_apply,
      FreeMonoid.length_mul, FreeMonoid.length_of]
    exact F.mul_mem hw (hf x)

theorem eval_freeWord_eq_zero (hf : ∀ x, f x ∈ F.layer 1) (w : FreeMonoid X)
    (hw : s < w.length) : FreeAlgebra.lift ℚ f (freeWord w) = 0 := by
  have h := F.antitone (Nat.succ_le_of_lt hw) (F.eval_freeWord_mem f hf w)
  simpa only [F.terminal, Submodule.mem_bot] using h

theorem eval_freeTruncation (hf : ∀ x, f x ∈ F.layer 1) (p : FreeAlgebra ℚ X) :
    FreeAlgebra.lift ℚ f (freeTruncation s p) = FreeAlgebra.lift ℚ f p := by
  apply freeAlgebra_linear_induction (fun p =>
    FreeAlgebra.lift ℚ f (freeTruncation s p) = FreeAlgebra.lift ℚ f p)
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro r p hp
    simp only [map_smul, hp]
  · intro w
    rw [freeTruncation_word]
    split_ifs with hw
    · rfl
    · rw [map_zero, F.eval_freeWord_eq_zero f hf w (Nat.lt_of_not_ge hw)]

end NilpotentAlgebraFiltration

theorem freeLieAssociativeExpansion_eval (f : X → A) (p : FreeLieAlgebra ℚ X) :
    FreeAlgebra.lift ℚ f (freeLieAssociativeExpansion p) = FreeLieAlgebra.lift ℚ f p := by
  have h : (FreeAlgebra.lift ℚ f).toLieHom.comp freeLieAssociativeExpansion = FreeLieAlgebra.lift ℚ f := by
    apply FreeLieAlgebra.hom_ext
    intro x
    simp [freeLieAssociativeExpansion]
  exact DFunLike.congr_fun h p

theorem NilpotentAlgebraFiltration.lieBCH_eq {s : ℕ} (F : NilpotentAlgebraFiltration A s)
    {a b : A} (ha : a ∈ F.layer 1) (hb : b ∈ F.layer 1) : lieBCH s a b = nilpotentBCH a b := by
  rw [lieBCH, ← freeLieAssociativeExpansion_eval, bchLiePolynomial_expansion,
    F.eval_freeTruncation ![a, b] (by intro x; fin_cases x <;> assumption)]
  exact F.bchPolynomial_formula ha hb

end Erdos3

end

section

namespace Erdos3

open Module

section General

variable {X Y L : Type*} [TopologicalSpace Y] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousConstSMul ℚ L]

omit [IsTopologicalAddGroup L] [ContinuousConstSMul ℚ L] in
theorem continuous_rightBracketList
    (hlie : Continuous (fun z : L × L => ⁅z.1, z.2⁆))
    (f : X → Y → L) (hf : ∀ x, Continuous (f x)) (xs : List X)
    (a : Y → L) (ha : Continuous a) :
    Continuous (fun y => rightBracketList (fun x => f x y) xs (a y)) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (fun y => ⁅a y, f x y⁆) (hlie.comp (ha.prodMk (hf x)))

omit [IsTopologicalAddGroup L] [ContinuousConstSMul ℚ L] in
theorem continuous_dynkinWord
    (hlie : Continuous (fun z : L × L => ⁅z.1, z.2⁆))
    (f : X → Y → L) (hf : ∀ x, Continuous (f x)) (w : FreeSemigroup X) :
    Continuous (fun y => dynkinWord (fun x => f x y) w) :=
  continuous_rightBracketList hlie f hf w.tail (f w.head) (hf w.head)

theorem continuous_lieBCH
    (hlie : Continuous (fun z : L × L => ⁅z.1, z.2⁆)) (s : ℕ) :
    Continuous (fun z : L × L => lieBCH s z.1 z.2) := by
  simp only [lieBCH_bracket_formula]
  apply continuous_finsetSum
  intro w _
  apply Continuous.const_smul
  exact continuous_dynkinWord hlie (fun i (z : L × L) => ![z.1, z.2] i)
    (by intro i; fin_cases i; exact continuous_fst; exact continuous_snd) w

end General

section Real

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

theorem continuous_lie_of_real_basis (e : Basis ι ℝ L) :
    Continuous (fun z : L × L => ⁅z.1, z.2⁆) := by
  classical
  have hcoord (i : ι) : Continuous (fun x : L => e.repr x i) :=
    (continuous_apply i).comp e.equivFunL.continuous
  have hformula (a b : L) : ⁅a, b⁆ =
      ∑ i, ∑ j, e.repr a i • e.repr b j • ⁅e i, e j⁆ := by
    conv_lhs => rw [← e.sum_repr a, ← e.sum_repr b]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _
  have heq : (fun z : L × L => ⁅z.1, z.2⁆) =
      (fun z => ∑ i, ∑ j, e.repr z.1 i • e.repr z.2 j • ⁅e i, e j⁆) :=
    funext (fun z => hformula z.1 z.2)
  rw [heq]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((hcoord i).comp continuous_fst).smul
    (((hcoord j).comp continuous_snd).smul continuous_const)

theorem continuous_lie_finiteDimensional [FiniteDimensional ℝ L] :
    Continuous (fun z : L × L => ⁅z.1, z.2⁆) :=
  continuous_lie_of_real_basis (Module.finBasis ℝ L)

end Real

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3
variable {A : Type*} [Ring A] [Algebra ℚ A]

noncomputable def truncatedSeriesLayer (s i : ℕ) : Submodule ℚ (TruncatedSeries A s) where
  carrier := {p | ∀ n (hn : n ≤ s), n < i → truncatedSeriesCoeff s n hn p = 0}
  zero_mem' n hn _ := map_zero _
  add_mem' hp hq n hn hi := by rw [map_add, hp n hn hi, hq n hn hi, zero_add]
  smul_mem' r p hp n hn hi := by rw [map_smul, hp n hn hi, smul_zero]

theorem truncatedSeriesLayer_mul {s i j : ℕ} {p q : TruncatedSeries A s}
    (hp : p ∈ truncatedSeriesLayer s i) (hq : q ∈ truncatedSeriesLayer s j) :
    p * q ∈ truncatedSeriesLayer s (i + j) := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  obtain ⟨g, rfl⟩ := truncatedSeriesMk_surjective s q
  intro n hn hij
  change PowerSeries.coeff n (f * g) = 0
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases ha : ab.1 < i
  · change ∀ n (hn : n ≤ s), n < i → PowerSeries.coeff n f = 0 at hp
    rw [hp ab.1 (by omega) ha, zero_mul]
  · change ∀ n (hn : n ≤ s), n < j → PowerSeries.coeff n g = 0 at hq
    rw [hq ab.2 (by omega) (by omega), mul_zero]

noncomputable def truncatedSeriesFiltration (s : ℕ) : NilpotentAlgebraFiltration (TruncatedSeries A s) s where
  layer := truncatedSeriesLayer s
  antitone _ _ hij _ hp n hn hi := hp n hn (lt_of_lt_of_le hi hij)
  zero_eq_top := by ext p; simp [truncatedSeriesLayer]
  mul_mem := truncatedSeriesLayer_mul
  terminal := by
    apply le_antisymm
    · intro p hp
      rw [Submodule.mem_bot]
      apply truncatedSeries_ext
      intro n hn
      rw [map_zero]
      exact hp n hn (Nat.lt_succ_of_le hn)
    · exact bot_le

theorem truncatedSeriesLayer_one {s : ℕ} {p : TruncatedSeries A s} :
    p ∈ truncatedSeriesLayer s 1 ↔ p ∈ truncatedSeriesPositive s := by
  obtain ⟨f, rfl⟩ := truncatedSeriesMk_surjective s p
  constructor
  · intro h
    change PowerSeries.constantCoeff f = 0
    simpa only [truncatedSeriesCoeff_mk, PowerSeries.coeff_zero_eq_constantCoeff] using h 0 (Nat.zero_le s) (by decide)
  · intro h n hn hi
    have hn0 : n = 0 := Nat.lt_one_iff.mp hi
    subst n
    change PowerSeries.coeff 0 f = 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact h

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem abs_finset_prod_sub_prod_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ S, |f i| ≤ B) (hg : ∀ i ∈ S, |g i| ≤ B)
    (hdiff : ∀ i ∈ S, |f i - g i| ≤ δ) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ S.card * δ * B ^ S.card := by
  classical
  revert hf hg hdiff
  induction S using Finset.induction_on with
  | empty => intro _ _ _; simp
  | @insert a S ha ih =>
    intro hf hg hdiff
    have hfS := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgS := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hdS := fun i hi => hdiff i (Finset.mem_insert_of_mem hi)
    have hrec := ih hfS hgS hdS
    have hprod : |∏ i ∈ S, g i| ≤ B ^ S.card := by
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i ∈ S, B := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hgS
        _ = _ := by simp
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc
      _ = |f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) + (f a - g a) * ∏ i ∈ S, g i| := by
        congr 1
        ring
      _ ≤ |f a| * |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| + |f a - g a| * |∏ i ∈ S, g i| := by
        simpa only [abs_mul] using abs_add_le
          (f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i)) ((f a - g a) * ∏ i ∈ S, g i)
      _ ≤ B * (S.card * δ * B ^ S.card) + δ * B ^ S.card :=
        add_le_add (mul_le_mul (hf a (Finset.mem_insert_self _ _)) hrec
          (abs_nonneg _) (by linarith))
          (mul_le_mul (hdiff a (Finset.mem_insert_self _ _)) hprod (abs_nonneg _) hδ)
      _ = (S.card : ℝ) * δ * B ^ (S.card + 1) + δ * B ^ S.card := by rw [pow_succ]; ring
      _ ≤ (S.card : ℝ) * δ * B ^ (S.card + 1) + δ * B ^ (S.card + 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_succ _)) hδ)
      _ = _ := by push_cast; ring

theorem abs_pow_sub_pow_box_bound {x y B δ : ℝ} {n s : ℕ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hxy : |x - y| ≤ δ) (hn : n ≤ s) :
    |x ^ n - y ^ n| ≤ δ * s * B ^ s := by
  apply (abs_pow_sub_pow_le x y n).trans
  apply mul_le_mul (mul_le_mul hxy (Nat.cast_le.mpr hn) (Nat.cast_nonneg _) hδ)
  · exact (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _).trans
      (pow_le_pow_right₀ hB (by omega))
  · positivity
  · positivity

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

structure TriangularSlots (d : ℕ) where
  center : (Fin d → ℝ) → Fin d → ℝ
  lower : ∀ i x y, (∀ j, j < i → x j = y j) → center x i = center y i

namespace TriangularSlots

variable {d : ℕ}

def residual (A : TriangularSlots d) (b : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (b i : ℝ) - A.center (fun j => (b j : ℝ)) i

theorem integer_unique (A : TriangularSlots d) {b c : Fin d → ℤ} {r t : ℝ}
    (hgap : r + t < 1)
    (hb : ∀ i, |A.residual b i| ≤ r) (hc : ∀ i, |A.residual c i| ≤ t) : b = c := by
  have hall : ∀ n : ℕ, ∀ i : Fin d, i.val = n → b i = c i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      have hcenter : A.center (fun j => (b j : ℝ)) i = A.center (fun j => (c j : ℝ)) i := by
        apply A.lower
        intro j hj
        have hjn : j.val < n := by simpa only [Fin.lt_def, ← hi] using hj
        rw [ih j.val hjn j rfl]
      have heq : ((b i - c i : ℤ) : ℝ) = A.residual b i - A.residual c i := by
        simp only [residual, Int.cast_sub, hcenter]
        ring
      have habs : |((b i - c i : ℤ) : ℝ)| < 1 := by
        rw [heq]
        exact (abs_sub _ _).trans_lt ((add_le_add (hb i) (hc i)).trans_lt hgap)
      have hl : (-1 : ℤ) < b i - c i := by exact_mod_cast (abs_lt.mp habs).1
      have hr : b i - c i < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
      omega
  exact funext (fun i => hall i.val i rfl)

end TriangularSlots

structure PatchKernel (d : ℕ) where
  value : (Fin d → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  support : ∀ x, value x ≠ 0 → ∀ i, |x i| ≤ 1 / 4
  lip : ℝ≥0
  lipschitz : LipschitzWith lip value

namespace TriangularSlots

variable {d : ℕ} (A : TriangularSlots d) (Φ : PatchKernel d)

theorem contributing_unique {b c : Fin d → ℤ}
    (hb : Φ.value (A.residual b) ≠ 0) (hc : Φ.value (A.residual c) ≠ 0) : b = c :=
  A.integer_unique (by norm_num) (Φ.support _ hb) (Φ.support _ hc)

noncomputable def patchValue : ℝ := ∑' b : Fin d → ℤ, Φ.value (A.residual b)

theorem patchValue_eq_of_nonzero {b : Fin d → ℤ} (hb : Φ.value (A.residual b) ≠ 0) :
    A.patchValue Φ = Φ.value (A.residual b) := by
  apply tsum_eq_single b
  intro c hcb
  by_contra hc
  exact hcb (A.contributing_unique Φ hc hb)

theorem patchValue_eq_zero (h : ∀ b : Fin d → ℤ, Φ.value (A.residual b) = 0) :
    A.patchValue Φ = 0 := by
  simp only [patchValue, h, tsum_zero]

end TriangularSlots

end Erdos3

end

section

namespace Erdos3.TriangularSlots

variable {D E d : ℕ}

theorem ext {A B : TriangularSlots d}
    (h : ∀ x i, A.center x i = B.center x i) : A = B := by
  have hc : A.center = B.center := funext (fun x => funext (h x))
  cases A
  cases B
  cases hc
  rfl

end Erdos3.TriangularSlots

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

abbrev VectorPolynomial (σ R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :=
  MvPolynomial σ R ⊗[R] V

namespace VectorPolynomial

variable {σ R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

noncomputable def coefficients : VectorPolynomial σ R V ≃ₗ[R] (σ →₀ ℕ) →₀ V := by
  classical
  exact TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials σ R)

noncomputable def monomial (α : σ →₀ ℕ) (v : V) : VectorPolynomial σ R V :=
  MvPolynomial.monomial α (1 : R) ⊗ₜ[R] v

@[simp] theorem coefficients_tmul (p : MvPolynomial σ R) (v : V) (α : σ →₀ ℕ) :
    coefficients (p ⊗ₜ[R] v) α = p.coeff α • v := by
  classical
  exact TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply _ _ _ _

@[simp] theorem coefficients_monomial (α : σ →₀ ℕ) (v : V) :
    coefficients (monomial (R := R) α v) = Finsupp.single α v := by
  classical
  ext β
  by_cases h : α = β
  · subst β
    simp [monomial]
  · simp [monomial, h, Ne.symm h]

theorem sum_monomial_coefficients (p : VectorPolynomial σ R V) :
    (coefficients p).sum (fun α v => monomial (R := R) α v) = p := by
  classical
  exact (TensorProduct.equivFinsuppOfBasisLeft_symm_apply
    (MvPolynomial.basisMonomials σ R) (coefficients p)).symm.trans
      (coefficients.symm_apply_apply p)

noncomputable def map (f : V →ₗ[R] W) : VectorPolynomial σ R V →ₗ[R] VectorPolynomial σ R W :=
  f.lTensor (MvPolynomial σ R)

@[simp] theorem coefficients_map (f : V →ₗ[R] W) (p : VectorPolynomial σ R V)
    (α : σ →₀ ℕ) : coefficients (map f p) α = f (coefficients p α) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul q v => simp [map]
  | add p q hp hq => simp [hp, hq]

def DegreeLE (w : σ → ℕ) (d : ℕ) (p : VectorPolynomial σ R V) : Prop :=
  ∀ α, d < Finsupp.weight w α → coefficients p α = 0

noncomputable def eval (x : σ → R) : VectorPolynomial σ R V →ₗ[R] V :=
  (TensorProduct.lid R V).toLinearMap.comp
    ((MvPolynomial.aeval x).toLinearMap.rTensor V)

@[simp] theorem eval_tmul (x : σ → R) (q : MvPolynomial σ R) (v : V) :
    eval x (q ⊗ₜ[R] v) = MvPolynomial.aeval x q • v := rfl

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

variable {σ ι R S V : Type*} [CommRing R] [CommRing S] [AddCommGroup V] [Module R V]

noncomputable def coordinate (f : V →+ S) (p : VectorPolynomial σ R V) : MvPolynomial σ S :=
  (MvPolynomial.basisMonomials σ S).repr.symm ((coefficients p).mapRange f f.map_zero)

@[simp] theorem coeff_coordinate (f : V →+ S) (p : VectorPolynomial σ R V) (α : σ →₀ ℕ) :
    (coordinate f p).coeff α = f (coefficients p α) := by
  change ((MvPolynomial.basisMonomials σ S).repr
    ((MvPolynomial.basisMonomials σ S).repr.symm _)) α = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem coordinate_monomial (f : V →+ S) (α : σ →₀ ℕ) (v : V) :
    coordinate f (monomial (R := R) α v) = MvPolynomial.monomial α (f v) := by
  classical
  ext β
  by_cases h : α = β
  · subst β
    simp
  · simp [h, Ne.symm h]

@[simp] theorem coordinate_sum {κ : Type*} (f : V →+ S) (u : Finset κ)
    (p : κ → VectorPolynomial σ R V) :
    coordinate f (∑ i ∈ u, p i) = ∑ i ∈ u, coordinate f (p i) := by
  ext α
  simp only [coeff_coordinate, map_sum, Finsupp.finsetSum_apply, MvPolynomial.coeff_sum]

theorem scalar_weightedDegree_le_iff (w : σ → ℕ) (d : ℕ) (p : MvPolynomial σ S) :
    p.weightedTotalDegree w ≤ d ↔
      ∀ α, d < Finsupp.weight w α → p.coeff α = 0 := by
  classical
  simp only [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff,
    MvPolynomial.mem_support_iff]
  exact ⟨fun h α hd => Classical.byContradiction (fun hα => (not_le_of_gt hd) (h α hα)),
    fun h α hα => le_of_not_gt (fun hd => hα (h α hd))⟩

end Erdos3.VectorPolynomial

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped Pointwise

variable {σ R : Type*} [CommRing R]

noncomputable def weightedSupportLE (w : σ → ℕ) (d : ℕ) : Submodule R (MvPolynomial σ R) :=
  MvPolynomial.restrictSupport R {α | Finsupp.weight w α ≤ d}

theorem weightedSupportLE_monomial (w : σ → ℕ) (α : σ →₀ ℕ) (r : R) :
    monomial α r ∈ weightedSupportLE w (Finsupp.weight w α) := by
  apply (monomial_mem_restrictSupport R).mpr
  left
  change Finsupp.weight w α ≤ Finsupp.weight w α
  exact le_rfl

theorem weightedSupportLE_mul {w : σ → ℕ} {d e : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (hq : q ∈ weightedSupportLE w e) :
    p * q ∈ weightedSupportLE w (d + e) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hα)
  exact (map_add (Finsupp.weight w) β γ).trans_le (Nat.add_le_add (hp hβ) (hq hγ))

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ R : Type*} [CommRing R]

theorem weightedSupportLE_C (w : σ → ℕ) (d : ℕ) (r : R) :
    C r ∈ weightedSupportLE w d := by
  exact (monomial_mem_restrictSupport R).mpr (Or.inl (by simp))

theorem weightedSupportLE_X (w : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ R) ∈ weightedSupportLE w (w i) := by
  simpa only [X, Finsupp.weight_single, one_smul] using
    weightedSupportLE_monomial w (Finsupp.single i 1) (1 : R)

theorem weightedSupportLE_pow {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (n : ℕ) :
    p ^ n ∈ weightedSupportLE w (n * d) := by
  induction n with
  | zero => simpa using weightedSupportLE_C w 0 (1 : R)
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using weightedSupportLE_mul ih hp

theorem weightedSupportLE_prod {ι : Type*} (s : Finset ι) (w : σ → ℕ)
    (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weightedSupportLE w (d i)) :
    (∏ i ∈ s, f i) ∈ weightedSupportLE w (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedSupportLE_C w 0 (1 : R)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightedSupportLE_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem weightedSupportLE_aeval_monomial (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (α : σ →₀ ℕ) (r : R) :
    aeval (R := R) f (monomial α r) ∈ weightedSupportLE v (Finsupp.weight w α) := by
  classical
  rw [aeval_monomial]
  have hprod := weightedSupportLE_prod α.support v (fun i => f i ^ α i)
    (fun i => α i * w i) (fun i _ => weightedSupportLE_pow (hf i) (α i))
  have hweight : (∑ i ∈ α.support, α i * w i) = Finsupp.weight w α := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
  rw [hweight] at hprod
  simpa only [zero_add, MvPolynomial.algebraMap_eq, Finsupp.prod] using
    weightedSupportLE_mul (weightedSupportLE_C v 0 r) hprod

theorem mem_weightedSupportLE_iff (w : σ → ℕ) (d : ℕ) (p : MvPolynomial σ R) :
    p ∈ weightedSupportLE w d ↔ p.weightedTotalDegree w ≤ d := by
  classical
  change (∀ α ∈ p.support, Finsupp.weight w α ≤ d) ↔ _
  simp only [weightedTotalDegree, Finset.sup_le_iff]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial

def earlierSlot {d : ℕ} (i : Fin d) (j : Fin i.val) : Fin d :=
  ⟨j.val, lt_trans j.isLt i.isLt⟩

def patchVariableWeight {σ : Type*} {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    σ ⊕ Fin i.val → ℕ := Sum.elim (fun _ => 1) (fun j => w (earlierSlot i j))

structure PolynomialSlots (σ : Type*) (d : ℕ) (w : Fin d → ℕ) where
  center : (i : Fin d) → MvPolynomial (σ ⊕ Fin i.val) ℝ
  degree : ∀ i, center i ∈ weightedSupportLE (patchVariableWeight w i) (w i)

namespace PolynomialSlots

variable {σ : Type*} {d D E : ℕ} {w : Fin d → ℕ}

noncomputable def slots (A : PolynomialSlots σ d w) (t : σ → ℝ) : TriangularSlots d where
  center x i := aeval (Sum.elim t (fun j => x (earlierSlot i j))) (A.center i)
  lower i x y hxy := by
    apply congrArg (fun f : σ ⊕ Fin i.val → ℝ => aeval f (A.center i))
    funext v
    cases v with
    | inl a => rfl
    | inr j => exact hxy (earlierSlot i j) (by simpa only [Fin.lt_def, earlierSlot] using j.isLt)

end PolynomialSlots

structure PolynomialPatch (σ : Type*) (s d : ℕ) where
  weight : Fin d → ℕ
  weight_pos : ∀ i, 1 ≤ weight i
  weight_le : ∀ i, weight i ≤ s
  weight_mono : Monotone weight
  form : PolynomialSlots σ d weight
  kernel : PatchKernel d

namespace PolynomialPatch

variable {σ : Type*} {s d D E : ℕ}

noncomputable def value (A : PolynomialPatch σ s d) (t : σ → ℝ) : ℝ :=
  (A.form.slots t).patchValue A.kernel

end PolynomialPatch

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def uniformIntervalGrid (B : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  -B + (2 * B / N) * k

theorem uniformIntervalGrid_mem {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 0 < N)
    (k : Fin (N + 1)) : |uniformIntervalGrid B N k| ≤ B := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hstep : 0 ≤ 2 * B / N := by positivity
  have htop : (2 * B / N) * N = 2 * B := div_mul_cancel₀ _ hNr.ne'
  have hle := mul_le_mul_of_nonneg_left hk hstep
  apply abs_le.mpr
  dsimp [uniformIntervalGrid]
  constructor
  · have := mul_nonneg hstep (Nat.cast_nonneg k.val)
    linarith
  · linarith

theorem exists_uniformIntervalGrid_approx {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 0 < N)
    (x : ℝ) (hx : |x| ≤ B) :
    ∃ k : Fin (N + 1), |x - uniformIntervalGrid B N k| ≤ 2 * B / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let δ : ℝ := 2 * B / N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ * N = 2 * B := div_mul_cancel₀ _ hNr.ne'
  let q : ℝ := (x + B) / δ
  have hq0 : 0 ≤ q := div_nonneg (by linarith [(abs_le.mp hx).1]) hδ.le
  have hqN : q ≤ N := by
    apply (div_le_iff₀ hδ).mpr
    linarith [(abs_le.mp hx).2]
  let k : Fin (N + 1) := ⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hqN)⟩
  refine ⟨k, ?_⟩
  have hq : δ * q = x + B := by dsimp [q]; field_simp
  have heq : x - uniformIntervalGrid B N k = δ * (q - ⌊q⌋₊) := by
    change x - (-B + δ * (⌊q⌋₊ : ℝ)) = _
    rw [mul_sub, hq]
    ring
  rw [heq, abs_mul, abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_left (Nat.abs_sub_floor_le hq0) hδ.le).trans_eq (mul_one δ)

noncomputable def uniformBoxGrid {ι : Type*} (B : ℝ) (N : ℕ) (k : ι → Fin (N + 1)) : ι → ℝ :=
  fun i => uniformIntervalGrid B N (k i)

theorem uniformBoxGrid_mem {ι : Type*} {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 0 < N)
    (k : ι → Fin (N + 1)) (i : ι) : |uniformBoxGrid B N k i| ≤ B :=
  uniformIntervalGrid_mem hB hN (k i)

theorem exists_uniformBoxGrid_approx {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 < B)
    {N : ℕ} (hN : 0 < N) (v : ι → ℝ) (hv : ∀ i, |v i| ≤ B) :
    ∃ k : ι → Fin (N + 1), dist v (uniformBoxGrid B N k) ≤ 2 * B / N := by
  classical
  choose k hk using fun i => exists_uniformIntervalGrid_approx hB hN (v i) (hv i)
  refine ⟨k, ?_⟩
  apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 2 * B / N)).mpr
  intro i
  simpa only [Real.dist_eq, uniformBoxGrid] using hk i

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

def boundedSpanCell (v : ι → V) (c : ℝ) : Set V :=
  (fun t : ι → ℝ => ∑ i, t i • v i) '' Set.univ.pi (fun _ => Set.Icc 0 c)

theorem boundedSpanCell_subset_span (v : ι → V) (c : ℝ) :
    boundedSpanCell v c ⊆ Submodule.span ℝ (Set.range v) := by
  rintro _ ⟨t, _, rfl⟩
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem exists_bounded_span_remainder (v : ι → V) (c : ℝ) (hc : 0 < c)
    (x : V) (hx : x ∈ Submodule.span ℝ (Set.range v)) :
    ∃ r ∈ boundedSpanCell v c, ∃ z : ι → ℤ, x = r + ∑ i, ((z i : ℝ) * c) • v i := by
  classical
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let z : ι → ℤ := fun i => ⌊t i / c⌋
  let u : ι → ℝ := fun i => t i - (z i : ℝ) * c
  refine ⟨∑ i, u i • v i, ⟨u, ?_, rfl⟩, z, ?_⟩
  · intro i _
    exact ⟨Int.sub_floor_div_mul_nonneg (t i) hc, (Int.sub_floor_div_mul_lt (t i) hc).le⟩
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_smul]
    congr 1
    dsimp [u]
    ring

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

theorem isCompact_boundedSpanCell (v : ι → V) (c : ℝ) : IsCompact (boundedSpanCell v c) := by
  apply (isCompact_univ_pi (fun _ : ι => isCompact_Icc)).image
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι κ : Type*}

def IntegralVector (x : ι → ℚ) : Prop := ∃ z : ι → ℤ, ∀ i, x i = (z i : ℚ)

theorem IntegralVector.nat_smul {x : ι → ℚ} (hx : IntegralVector x) (n : ℕ) :
    IntegralVector ((n : ℚ) • x) := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun i => (n : ℤ) * z i, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hz, Int.cast_mul, Int.cast_natCast]

def scaledIntegerGrid (L : ℕ) : Set (ι → ℚ) :=
  {x | ∃ z : ι → ℤ, x = (L : ℚ) • (fun i => (z i : ℚ))}

def denominatorGrid (L : ℕ) : Set (ι → ℚ) :=
  {x | IntegralVector ((L : ℚ) • x)}

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def matrixDenominator (A : Matrix ι κ ℚ) : ℕ :=
  arrayDenominator (fun ij : ι × κ => A ij.1 ij.2)

def clearedMatrix (A : Matrix ι κ ℚ) : Matrix ι κ ℤ :=
  fun i j => clearedArray (fun ij : ι × κ => A ij.1 ij.2) (i, j)

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrixDenominator_pos (A : Matrix ι κ ℚ) : 0 < matrixDenominator A :=
  arrayDenominator_pos _

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrixDenominator_le (A : Matrix ι κ ℚ) {H : ℕ}
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    matrixDenominator A ≤ H ^ (Fintype.card ι * Fintype.card κ) := by
  simpa only [matrixDenominator, Fintype.card_prod] using
    arrayDenominator_le (fun ij : ι × κ => A ij.1 ij.2) (fun ij => (hA ij.1 ij.2).2)

theorem clearedMatrix_cast (A : Matrix ι κ ℚ) :
    (clearedMatrix A).map (Int.castRingHom ℚ) = (matrixDenominator A : ℚ) • A := by
  ext i j
  exact clearedArray_cast (fun ij : ι × κ => A ij.1 ij.2) (i, j)

theorem integralVector_denominator_mulVec (A : Matrix ι κ ℚ) (x : κ → ℚ)
    (hx : IntegralVector x) :
    IntegralVector ((matrixDenominator A : ℚ) • (A *ᵥ x)) := by
  obtain ⟨z, hz⟩ := hx
  have hx_eq : x = fun i => (z i : ℚ) := funext hz
  refine ⟨(clearedMatrix A) *ᵥ z, fun i => ?_⟩
  rw [← Matrix.smul_mulVec, ← clearedMatrix_cast, hx_eq]
  exact ((Int.castRingHom ℚ).map_mulVec (clearedMatrix A) z i).symm

theorem exists_bounded_rational_left_inverse (B : Matrix ι κ ℚ)
    (hli : LinearIndependent ℚ B.col) {H : ℕ} (hH : 1 ≤ H)
    (hB : ∀ i j, RationalHeightLE (B i j) H) :
    ∃ C : Matrix κ ι ℚ, C * B = 1 ∧
      ∀ i j, RationalHeightLE (C i j) (rationalSolveHeight (Fintype.card κ) H) := by
  have hsurj : Function.Surjective Bᵀ.mulVec :=
    mulVec_surjective_of_independent_rows Bᵀ hli
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_section Bᵀ hsurj hH (fun i j => hB j i)
  refine ⟨Sᵀ, ?_, fun i j => hSH j i⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
    congrArg Matrix.transpose hS

theorem rational_embedding_grid_bounds (B : Matrix ι κ ℚ) (C : Matrix κ ι ℚ)
    (hCB : C * B = 1) :
    scaledIntegerGrid (matrixDenominator B * matrixDenominator C) ⊆
      {x | IntegralVector (B *ᵥ x)} ∧
    {x | IntegralVector (B *ᵥ x)} ⊆
      denominatorGrid (matrixDenominator B * matrixDenominator C) := by
  constructor
  · rintro x ⟨z, rfl⟩
    have hz : IntegralVector (fun i => (z i : ℚ)) := ⟨z, fun _ => rfl⟩
    have h := (integralVector_denominator_mulVec B _ hz).nat_smul (matrixDenominator C)
    simpa only [Set.mem_ofPred_eq, Matrix.mulVec_smul, smul_smul, Nat.cast_mul, mul_comm] using h
  · intro x hx
    have h := (integralVector_denominator_mulVec C (B *ᵥ x) hx).nat_smul (matrixDenominator B)
    rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec] at h
    simpa only [denominatorGrid, Set.mem_ofPred_eq, smul_smul, Nat.cast_mul] using h

end Erdos3

end

section

namespace Erdos3

theorem rational_grid_height_le_exp (n d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ((H ^ (n * d) * rationalSolveHeight d H ^ (d * n) : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 8) := by
  have hsolve := rationalSolveHeight_le_budget d H hp hd hH
  have hA := pow_le_pow_left₀ (Nat.cast_nonneg H) hH (n * d)
  have hC := pow_le_pow_left₀ (Nat.cast_nonneg (rationalSolveHeight d H)) hsolve (d * n)
  rw [← Real.exp_nat_mul] at hA hC
  have hlog : p + (p + 2) ^ 5 ≤ (p + 2) ^ 6 := by
    have hp5 := le_power_budget hp (by decide : 1 ≤ 5)
    calc
      _ ≤ 2 * (p + 2) ^ 5 := by linarith
      _ ≤ (p + 2) * (p + 2) ^ 5 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  push_cast
  calc
    _ ≤ Real.exp ((n * d : ℕ) * p) * Real.exp ((d * n : ℕ) * (p + 2) ^ 5) :=
      mul_le_mul hA hC (by positivity) (by positivity)
    _ = Real.exp ((n : ℝ) * d * (p + (p + 2) ^ 5)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ Real.exp ((p + 2) ^ 2 * (p + 2) ^ 6) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul _ hlog (by positivity) (by positivity)
      calc
        (n : ℝ) * d ≤ (p + 2) * (p + 2) := by gcongr <;> linarith
        _ = (p + 2) ^ 2 := by ring
    _ = _ := by rw [← pow_add]

end Erdos3

end

section

namespace Erdos3

theorem finite_card_rational_grid_box {ι : Type*} [Fintype ι]
    (S : Set (ι → ℚ)) (l N : ℕ) (hl : 0 < l) {B : ℝ}
    (hgrid : S ⊆ denominatorGrid l)
    (hbound : ∀ x ∈ S, ∀ i, |(x i : ℝ)| ≤ B)
    (hN : (l : ℝ) * B ≤ N) :
    S.Finite ∧ S.ncard ≤ (2 * N + 1) ^ Fintype.card ι := by
  classical
  let z : S → ι → ℤ := fun x => Classical.choose (hgrid x.property)
  have hz (x : S) (i : ι) : (l : ℚ) * x.val i = (z x i : ℚ) :=
    Classical.choose_spec (hgrid x.property) i
  have hzi (x : S) (i : ι) : z x i ∈ Set.Icc (-(N : ℤ)) N := by
    have heq : (l : ℝ) * (x.val i : ℝ) = (z x i : ℝ) := by exact_mod_cast hz x i
    have hb : |(z x i : ℝ)| ≤ (N : ℝ) := by
      rw [← heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
      exact (mul_le_mul_of_nonneg_left (hbound x x.property i) (Nat.cast_nonneg l)).trans hN
    apply abs_le.mp
    exact_mod_cast hb
  let f : S → (ι → Set.Icc (-(N : ℤ)) N) := fun x i => ⟨z x i, hzi x i⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hi : z x i = z y i := congrArg Subtype.val (congrFun hxy i)
    apply mul_left_cancel₀ (show (l : ℚ) ≠ 0 by exact_mod_cast hl.ne')
    rw [hz, hz, hi]
  let : Finite S := Finite.of_injective f hf
  have hcardI : Fintype.card (Set.Icc (-(N : ℤ)) N) = 2 * N + 1 := by
    have h := Int.card_fintype_Icc_of_le (-(N : ℤ)) N (show -(N : ℤ) ≤ N + 1 by omega)
    omega
  refine ⟨Set.toFinite S, ?_⟩
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun, hcardI] using hc

end Erdos3

end

section

namespace Erdos3

theorem scaledIntegerGrid_subset_of_dvd {ι : Type*} {l m : ℕ} (h : l ∣ m) :
    (scaledIntegerGrid m : Set (ι → ℚ)) ⊆ scaledIntegerGrid l := by
  obtain ⟨k, rfl⟩ := h
  rintro x ⟨z, rfl⟩
  refine ⟨fun i => (k : ℤ) * z i, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  ring

theorem denominatorGrid_subset_of_dvd {ι : Type*} {l m : ℕ} (h : l ∣ m) :
    (denominatorGrid l : Set (ι → ℚ)) ⊆ denominatorGrid m := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  have hmul := IntegralVector.nat_smul hx k
  change IntegralVector (((l * k : ℕ) : ℚ) • x)
  simpa only [smul_smul, Nat.cast_mul, mul_comm] using hmul

end Erdos3

end

section

namespace Erdos3

open Topology

variable {ι : Type*}

def realIntegerGrid : Set (ι → ℝ) := Set.range (fun z : ι → ℤ => fun i => (z i : ℝ))

def realDenominatorGrid (l : ℕ) : Set (ι → ℝ) :=
  (fun x : ι → ℝ => (l : ℝ) • x) ⁻¹' realIntegerGrid

theorem isClosedEmbedding_integerVectors :
    IsClosedEmbedding (fun z : ι → ℤ => fun i => (z i : ℝ)) :=
  IsClosedEmbedding.piMap (fun _ => Real.isClosedEmbedding_intCast)

theorem isClosed_realIntegerGrid : IsClosed (realIntegerGrid : Set (ι → ℝ)) :=
  isClosedEmbedding_integerVectors.isClosed_range

theorem isClosed_realDenominatorGrid (l : ℕ) :
    IsClosed (realDenominatorGrid l : Set (ι → ℝ)) :=
  isClosed_realIntegerGrid.preimage (continuous_const_smul (l : ℝ))

theorem real_cast_mem_denominatorGrid_iff (l : ℕ) (x : ι → ℚ) :
    (fun i => (x i : ℝ)) ∈ realDenominatorGrid l ↔ x ∈ denominatorGrid l := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, fun i => ?_⟩
    have hi := (congrFun hz i).symm
    change (l : ℝ) * (x i : ℝ) = (z i : ℝ) at hi
    change (l : ℚ) * x i = (z i : ℚ)
    exact_mod_cast hi
  · rintro ⟨z, hz⟩
    refine ⟨z, funext (fun i => ?_)⟩
    have hi := hz i
    change (l : ℚ) * x i = (z i : ℚ) at hi
    change (z i : ℝ) = (l : ℝ) * (x i : ℝ)
    exact_mod_cast hi.symm

variable [Finite ι]

theorem isDiscrete_realIntegerGrid : IsDiscrete (realIntegerGrid : Set (ι → ℝ)) :=
  isClosedEmbedding_integerVectors.isEmbedding.isInducing.isDiscrete_range

theorem isDiscrete_realDenominatorGrid (l : ℕ) (hl : 0 < l) :
    IsDiscrete (realDenominatorGrid l : Set (ι → ℝ)) := by
  apply isDiscrete_realIntegerGrid.preimage (continuous_const_smul (l : ℝ)).continuousOn
  exact (Homeomorph.smulOfNeZero (α := ι → ℝ) (l : ℝ) (by exact_mod_cast hl.ne')).injective

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem scaled_grid_mulVec (B : Matrix ι κ ℚ) (l : ℕ) (x : κ → ℚ)
    (hx : IntegralVector (B *ᵥ x)) : B *ᵥ ((l : ℚ) • x) ∈ scaledIntegerGrid l := by
  obtain ⟨z, hz⟩ := hx
  exact ⟨z, by rw [Matrix.mulVec_smul, funext hz]⟩

theorem rational_preimage_grid_transport (B : Matrix ι κ ℚ) (C : Matrix κ ι ℚ)
    (hCB : C * B = 1) (l : ℕ) (Γ : Set (ι → ℚ))
    (hinner : scaledIntegerGrid l ⊆ Γ) (houter : Γ ⊆ denominatorGrid l) :
    scaledIntegerGrid (l * (matrixDenominator B * matrixDenominator C)) ⊆ B.mulVec ⁻¹' Γ ∧
      B.mulVec ⁻¹' Γ ⊆ denominatorGrid (l * (matrixDenominator B * matrixDenominator C)) := by
  constructor
  · rintro x ⟨z, rfl⟩
    apply hinner
    have hz : ((matrixDenominator B * matrixDenominator C : ℕ) : ℚ) •
        (fun i => (z i : ℚ)) ∈ scaledIntegerGrid (matrixDenominator B * matrixDenominator C) :=
      ⟨z, rfl⟩
    have h := scaled_grid_mulVec B l _ ((rational_embedding_grid_bounds B C hCB).1 hz)
    simpa only [smul_smul, Nat.cast_mul] using h
  · intro x hx
    have h := (integralVector_denominator_mulVec C ((l : ℚ) • (B *ᵥ x)) (houter hx)).nat_smul
      (matrixDenominator B)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec] at h
    simpa only [denominatorGrid, Set.mem_ofPred_eq, smul_smul, Nat.cast_mul,
      mul_assoc, mul_left_comm, mul_comm] using h

theorem grid_allowance_mul_le_exp {p : ℝ} (hp : 0 ≤ p) {l K : ℕ}
    (hl : (l : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp ((p + 2) ^ 8)) :
    ((l * K : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 9) := by
  calc
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ 8) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hl hK (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (p + (p + 2) ^ 8) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((p + 2) ^ 9) := by
      apply Real.exp_le_exp.mpr
      have hp8 := le_power_budget hp (by decide : 1 ≤ 8)
      calc
        _ ≤ 2 * (p + 2) ^ 8 := by linarith
        _ ≤ (p + 2) * (p + 2) ^ 8 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

theorem exists_preimage_grid_exp_bound (B : Matrix ι κ ℚ)
    (hli : LinearIndependent ℚ B.col) {H l : ℕ} (hHpos : 1 ≤ H) (hlpos : 0 < l)
    (hB : ∀ i j, RationalHeightLE (B i j) H) (Γ : Set (ι → ℚ))
    (hinner : scaledIntegerGrid l ⊆ Γ) (houter : Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hd : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hl : (l : ℝ) ≤ Real.exp p) :
    ∃ L : ℕ, 0 < L ∧ (L : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid L ⊆ B.mulVec ⁻¹' Γ ∧ B.mulVec ⁻¹' Γ ⊆ denominatorGrid L := by
  obtain ⟨C, hCB, hC⟩ := exists_bounded_rational_left_inverse B hli hHpos hB
  have hK : ((matrixDenominator B * matrixDenominator C : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 8) := by
    have hc := Nat.mul_le_mul (matrixDenominator_le B hB) (matrixDenominator_le C hC)
    exact (show ((matrixDenominator B * matrixDenominator C : ℕ) : ℝ) ≤
      ((H ^ (Fintype.card ι * Fintype.card κ) *
        rationalSolveHeight (Fintype.card κ) H ^ (Fintype.card κ * Fintype.card ι) : ℕ) : ℝ) from
      by exact_mod_cast hc).trans (rational_grid_height_le_exp _ _ _ hp hn hd hH)
  exact ⟨l * (matrixDenominator B * matrixDenominator C),
    Nat.mul_pos hlpos (Nat.mul_pos (matrixDenominator_pos B) (matrixDenominator_pos C)),
    grid_allowance_mul_le_exp hp hl hK, rational_preimage_grid_transport B C hCB l Γ hinner houter⟩

end Erdos3

end

section

namespace Erdos3

theorem grid_box_count_le_exp (C d l : ℕ) (hC : 2 ≤ C) {p : ℝ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hl : (l : ℝ) ≤ Real.exp p) :
    (((2 * ⌈(l : ℝ) * Real.exp ((p + C) ^ C)⌉₊ + 1) ^ d : ℕ) : ℝ) ≤
      Real.exp ((p + (C + 5)) ^ (C + 5)) := by
  let t := p + (C + 5 : ℕ)
  have ht : 5 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  have ht1 : 1 ≤ t := by linarith
  have hpt : p ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  have hshift : p + C ≤ t := by dsimp [t]; push_cast; linarith
  have hpT : p ≤ t ^ C := by
    apply hpt.trans
    simpa only [pow_one] using pow_le_pow_right₀ ht1 (show 1 ≤ C by omega)
  have hprod : (l : ℝ) * Real.exp ((p + C) ^ C) ≤ Real.exp (t ^ (C + 1)) := by
    calc
      _ ≤ Real.exp (t ^ C) * Real.exp (t ^ C) :=
        mul_le_mul (hl.trans (Real.exp_le_exp.mpr hpT))
          (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) hshift C))
          (by positivity) (by positivity)
      _ = Real.exp (2 * t ^ C) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t ^ C)]
  have hceil := (Nat.ceil_lt_add_one
    (show 0 ≤ (l : ℝ) * Real.exp ((p + C) ^ C) by positivity)).le
  have hone : 1 ≤ Real.exp (t ^ (C + 1)) := Real.one_le_exp (by positivity)
  have hcount : ((2 * ⌈(l : ℝ) * Real.exp ((p + C) ^ C)⌉₊ + 1 : ℕ) : ℝ) ≤
      Real.exp (t ^ (C + 2)) := by
    have hfive : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    calc
      _ ≤ 5 * Real.exp (t ^ (C + 1)) := by push_cast; linarith
      _ ≤ Real.exp 4 * Real.exp (t ^ (C + 1)) :=
        mul_le_mul_of_nonneg_right hfive (by positivity)
      _ = Real.exp (4 + t ^ (C + 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [show C + 2 = (C + 1) + 1 by omega, pow_succ t (C + 1)]
        have hpow : 1 ≤ t ^ (C + 1) := one_le_pow₀ ht1
        nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t ^ (C + 1))]
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (t ^ (C + 2))) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount d
    _ = Real.exp ((d : ℝ) * t ^ (C + 2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (t ^ (C + 3)) := by
      apply Real.exp_le_exp.mpr
      rw [show C + 3 = (C + 2) + 1 by omega, pow_succ' t (C + 2)]
      exact mul_le_mul_of_nonneg_right (hd.trans hpt) (by positivity)
    _ ≤ Real.exp (t ^ (C + 5)) := Real.exp_le_exp.mpr (pow_le_pow_right₀ ht1 (by omega))
    _ = _ := by simp [t]

end Erdos3

end

section

namespace Erdos3

theorem finite_index_of_bounded_grid_representatives {G ι : Type*} [Group G] [Fintype ι]
    (f : G → ι → ℚ) (hf : Function.Injective f) (Γ Λ : Subgroup G)
    (l N : ℕ) (hl : 0 < l) {B : ℝ}
    (hgrid : ∀ g ∈ Γ, f g ∈ denominatorGrid l) (hN : (l : ℝ) * B ≤ N)
    (hrep : ∀ g ∈ Γ, ∃ r ∈ Γ, (∀ i, |(f r i : ℝ)| ≤ B) ∧
      ∃ γ ∈ Λ, g = r * γ) :
    (Λ.subgroupOf Γ).FiniteIndex ∧ Λ.relIndex Γ ≤ (2 * N + 1) ^ Fintype.card ι := by
  classical
  let R : Set G := {r | r ∈ Γ ∧ ∀ i, |(f r i : ℝ)| ≤ B}
  let S : Set (ι → ℚ) := f '' R
  have hS := finite_card_rational_grid_box S l N hl
    (by rintro _ ⟨r, hr, rfl⟩; exact hgrid r hr.1)
    (by rintro _ ⟨r, hr, rfl⟩ i; exact hr.2 i) hN
  let : Finite S := hS.1.to_subtype
  let fR : R → S := fun r => ⟨f r.val, ⟨r.val, r.property, rfl⟩⟩
  have hfR : Function.Injective fR := by
    intro x y hxy
    exact Subtype.ext (hf (congrArg Subtype.val hxy))
  let : Finite R := Finite.of_injective fR hfR
  let q : R → (Γ ⧸ Λ.subgroupOf Γ) := fun r => QuotientGroup.mk (⟨r.val, r.property.1⟩ : Γ)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨r, hr, hb, γ, hγ, heq⟩ := hrep g g.property
    refine ⟨⟨r, hr, hb⟩, ?_⟩
    apply QuotientGroup.eq.mpr
    change r⁻¹ * g.val ∈ Λ
    rw [heq, inv_mul_cancel_left]
    exact hγ
  let : Finite (Γ ⧸ Λ.subgroupOf Γ) := Finite.of_surjective q hq
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, ?_⟩
  exact (Nat.card_le_card_of_surjective q hq).trans
    ((Nat.card_le_card_of_injective fR hfR).trans hS.2)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module ℚ V]

noncomputable def spanningCoordinateMatrix (e : Basis ι ℚ V) (v : κ → V) : Matrix ι κ ℚ :=
  fun i j => e.repr (v j) i

theorem spanningCoordinateMatrix_mulVec (e : Basis ι ℚ V) (v : κ → V) (t : κ → ℚ) :
    e.equivFun (∑ j, t j • v j) = spanningCoordinateMatrix e v *ᵥ t := by
  ext i
  simp [spanningCoordinateMatrix, Matrix.mulVec, dotProduct, mul_comm]

noncomputable def rationalSpanGridStep (e : Basis ι ℚ V) (v : κ → V) (l : ℕ) : ℕ :=
  l * matrixDenominator (spanningCoordinateMatrix e v)

theorem rationalSpanGridStep_pos (e : Basis ι ℚ V) (v : κ → V) (l : ℕ) (hl : 0 < l) :
    0 < rationalSpanGridStep e v l :=
  Nat.mul_pos hl (matrixDenominator_pos _)

theorem rationalSpanGridStep_le (e : Basis ι ℚ V) (v : κ → V) (l : ℕ) {H : ℕ}
    (hv : ∀ i j, RationalHeightLE (e.repr (v j) i) H) :
    rationalSpanGridStep e v l ≤ l * H ^ (Fintype.card ι * Fintype.card κ) :=
  Nat.mul_le_mul_left l (matrixDenominator_le _ hv)

theorem rationalSpanGridStep_combination (e : Basis ι ℚ V) (v : κ → V) (l : ℕ) (z : κ → ℤ) :
    e.equivFun (∑ j, ((z j : ℚ) * (rationalSpanGridStep e v l : ℚ)) • v j) ∈ scaledIntegerGrid l := by
  classical
  let B := spanningCoordinateMatrix e v
  have hz : IntegralVector (fun j => (z j : ℚ)) := ⟨z, fun _ => rfl⟩
  have hB : IntegralVector (B *ᵥ ((matrixDenominator B : ℚ) • (fun j => (z j : ℚ)))) := by
    rw [Matrix.mulVec_smul]
    exact integralVector_denominator_mulVec B _ hz
  have heq : (fun j => (z j : ℚ) * (rationalSpanGridStep e v l : ℚ)) =
      (l : ℚ) • ((matrixDenominator B : ℚ) • (fun j => (z j : ℚ))) := by
    ext j
    simp only [rationalSpanGridStep, Nat.cast_mul, Pi.smul_apply, smul_eq_mul, B]
    ring
  rw [spanningCoordinateMatrix_mulVec, heq]
  exact scaled_grid_mulVec B l _ hB

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem eq_zero_of_mem_realDenominatorGrid_of_abs_lt {ι : Type*} {l : ℕ}
    (hl : 0 < l) {v : ι → ℝ} (hv : v ∈ realDenominatorGrid l)
    (hsmall : ∀ i, |v i| < 1 / (l : ℝ)) : v = 0 := by
  obtain ⟨z, hz⟩ := hv
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  funext i
  have hzi : (z i : ℝ) = (l : ℝ) * v i := congrFun hz i
  have habs : |(z i : ℝ)| < 1 := by
    rw [hzi, abs_mul, abs_of_pos hl']
    simpa only [mul_comm] using (lt_div_iff₀ hl').mp (hsmall i)
  have hz0 : z i = 0 := by
    have h : |z i| < (1 : ℤ) := by exact_mod_cast habs
    have := abs_lt.mp h
    omega
  have hv0 : (l : ℝ) * v i = 0 := by simpa only [hz0, Int.cast_zero] using hzi.symm
  exact (mul_eq_zero.mp hv0).resolve_left hl'.ne'

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem rational_abs_real_le_numerator (q : ℚ) :
    |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
  have hdenabs : |(q.den : ℝ)| = (q.den : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [Rat.cast_def, abs_div, hdenabs]
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  simpa only [Nat.cast_natAbs, Int.cast_abs] using div_le_self (abs_nonneg (q.num : ℝ)) hden

theorem RationalHeightLE.abs_real_le {q : ℚ} {H : ℕ} (hq : RationalHeightLE q H) :
    |(q : ℝ)| ≤ H :=
  (rational_abs_real_le_numerator q).trans (Nat.cast_le.mpr hq.1)

variable {ι κ V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

theorem boundedSpanCell_linear_bound (v : ι → V) (f : V →ₗ[ℝ] ℝ) {c H : ℝ}
    (hc : 0 ≤ c) (hv : ∀ i, |f (v i)| ≤ H) {x : V} (hx : x ∈ boundedSpanCell v c) :
    |f x| ≤ Fintype.card ι * c * H := by
  classical
  obtain ⟨t, ht, rfl⟩ := hx
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ ≤ ∑ i, |t i * f (v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, c * H := by
      apply Finset.sum_le_sum
      intro i _
      have hi := ht i (Set.mem_univ i)
      rw [abs_mul, abs_of_nonneg hi.1]
      exact mul_le_mul hi.2 (hv i) (abs_nonneg _) hc
    _ = _ := by simp [mul_assoc]

theorem boundedSpanCell_coordinate_bound (e : Module.Basis κ ℝ V) (v : ι → V) {c H : ℝ}
    (hc : 0 ≤ c) (hv : ∀ i j, |e.repr (v i) j| ≤ H) {x : V}
    (hx : x ∈ boundedSpanCell v c) (j : κ) :
    |e.repr x j| ≤ Fintype.card ι * c * H :=
  boundedSpanCell_linear_bound v (e.coord j) hc (fun i => hv i j) hx

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem polynomial_support_card_le {σ R : Type*} [Fintype σ] [CommSemiring R]
    (p : MvPolynomial σ R) {s : ℕ} (hp : p.totalDegree ≤ s) :
    p.support.card ≤ (s + 1) * (Fintype.card σ + 1) ^ s := by
  classical
  let code : p.support → (Σ n : Fin (s + 1), Fin n.val → σ) := fun m =>
    ⟨⟨m.val.toMultiset.toList.length, by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      exact Nat.lt_succ_of_le ((MvPolynomial.le_totalDegree m.property).trans hp)⟩,
      m.val.toMultiset.toList.get⟩
  have hinj : Function.Injective code := by
    intro m n hmn
    have hl := congrArg (fun z : Σ n : Fin (s + 1), Fin n.val → σ => List.ofFn z.2) hmn
    change List.ofFn m.val.toMultiset.toList.get = List.ofFn n.val.toMultiset.toList.get at hl
    rw [List.ofFn_get, List.ofFn_get] at hl
    have hm := congrArg (fun l : List σ => (l : Multiset σ)) hl
    rw [Multiset.coe_toList, Multiset.coe_toList] at hm
    apply Subtype.ext
    ext x
    have hx := congrArg (fun m : Multiset σ => m.count x) hm
    simpa only [Finsupp.count_toMultiset] using hx
  have hcard := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at hcard
  calc
    p.support.card ≤ ∑ n : Fin (s + 1), Fintype.card σ ^ n.val := hcard
    _ ≤ ∑ _n : Fin (s + 1), (Fintype.card σ + 1) ^ s := by
      apply Finset.sum_le_sum
      intro n _
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ n.isLt))
    _ = (s + 1) * (Fintype.card σ + 1) ^ s := by simp

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial

def RationalPolynomialHeightLE {σ : Type*} (p : MvPolynomial σ ℚ) (H : ℕ) : Prop :=
  ∀ m, RationalHeightLE (p.coeff m) H

namespace RationalPolynomialHeightLE

variable {σ : Type*} {p : MvPolynomial σ ℚ} {H K : ℕ}

theorem mono (hp : RationalPolynomialHeightLE p H) (hHK : H ≤ K) :
    RationalPolynomialHeightLE p K := fun m => (hp m).mono hHK

theorem one_le (hp : RationalPolynomialHeightLE p H) : 1 ≤ H :=
  (Nat.one_le_iff_ne_zero.mpr (p.coeff 0).den_ne_zero).trans (hp 0).2

theorem X (x : σ) : RationalPolynomialHeightLE (MvPolynomial.X x : MvPolynomial σ ℚ) 1 := by
  classical
  intro m
  rw [coeff_X]
  split_ifs
  · exact rationalHeightLE_one le_rfl
  · exact rationalHeightLE_zero le_rfl

theorem C_mul {q : ℚ} (hq : RationalHeightLE q H)
    (hp : RationalPolynomialHeightLE p K) :
    RationalPolynomialHeightLE (MvPolynomial.C q * p) (H * K) := by
  intro m
  rw [coeff_C_mul]
  exact hq.mul (hp m)

theorem mul_X (hp : RationalPolynomialHeightLE p H) (x : σ) :
    RationalPolynomialHeightLE (p * MvPolynomial.X x) H := by
  classical
  intro m
  rw [coeff_mul_X']
  split_ifs
  · exact hp _
  · exact rationalHeightLE_zero hp.one_le

theorem sum {ι : Type*} [Fintype ι] (p : ι → MvPolynomial σ ℚ)
    (hp : ∀ i, RationalPolynomialHeightLE (p i) H) :
    RationalPolynomialHeightLE (∑ i, p i) ((Fintype.card ι + 1) * H ^ Fintype.card ι) := by
  classical
  intro m
  rw [coeff_sum]
  exact rationalHeightLE_sum (fun i => (p i).coeff m) (fun i => hp i m)

theorem sum_finset {ι : Type*} (t : Finset ι) (p : ι → MvPolynomial σ ℚ)
    (hp : ∀ i ∈ t, RationalPolynomialHeightLE (p i) H) :
    RationalPolynomialHeightLE (∑ i ∈ t, p i) ((t.card + 1) * H ^ t.card) := by
  classical
  simpa only [Fintype.card_coe, Finset.sum_coe_sort] using
    sum (fun i : t => p i) (fun i => hp i i.property)

end RationalPolynomialHeightLE

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem abs_aeval_le_box_bound {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ)
    (v : σ → ℝ) {A B : ℝ} {s : ℕ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hcoeff : ∀ m, |((P.coeff m : ℚ) : ℝ)| ≤ A) (hv : ∀ i, |v i| ≤ B)
    (hdegree : P.totalDegree ≤ s) :
    |aeval v P| ≤ P.support.card * A * B ^ s := by
  classical
  change |P.eval₂ (algebraMap ℚ ℝ) v| ≤ _
  rw [eval₂_eq']
  calc
    _ ≤ ∑ m ∈ P.support, |algebraMap ℚ ℝ (P.coeff m) * ∏ i, v i ^ m i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ P.support, A * B ^ s := by
      apply Finset.sum_le_sum
      intro m hm
      rw [abs_mul, Finset.abs_prod]
      have hprod : (∏ i, |v i ^ m i|) ≤ B ^ s := by
        calc
          _ = ∏ i, |v i| ^ m i := by simp only [abs_pow]
          _ ≤ ∏ i, B ^ m i :=
            Finset.prod_le_prod (fun _ _ => by positivity)
              (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hv i) _)
          _ = B ^ (∑ i, m i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ B ^ s := by
            apply pow_le_pow_right₀ hB
            have hmdegree := (le_totalDegree hm).trans hdegree
            rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdegree
      exact mul_le_mul (hcoeff m) hprod (by positivity) hA
    _ = _ := by simp [mul_assoc]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped NNReal

theorem abs_aeval_sub_aeval_box_bound {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℚ)
    (v w : σ → ℝ) {A B δ : ℝ} {s : ℕ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hcoeff : ∀ m, |((P.coeff m : ℚ) : ℝ)| ≤ A)
    (hv : ∀ i, |v i| ≤ B) (hw : ∀ i, |w i| ≤ B) (hvw : ∀ i, |v i - w i| ≤ δ)
    (hdegree : P.totalDegree ≤ s) :
    |aeval v P - aeval w P| ≤
      P.support.card * A * Fintype.card σ * s * B ^ (s * (Fintype.card σ + 1)) * δ := by
  classical
  have hmonomial (m : σ →₀ ℕ) (hm : m ∈ P.support) :
      |(∏ i, v i ^ m i) - ∏ i, w i ^ m i| ≤
        Fintype.card σ * (δ * s * B ^ s) * (B ^ s) ^ Fintype.card σ := by
    have hmdeg (i : σ) : m i ≤ s :=
      (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hdegree)
    have hpow (u : σ → ℝ) (hu : ∀ i, |u i| ≤ B) (i : σ) : |u i ^ m i| ≤ B ^ s := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hu i) _).trans (pow_le_pow_right₀ hB (hmdeg i))
    simpa only [Finset.card_univ] using
      abs_finset_prod_sub_prod_le Finset.univ (fun i => v i ^ m i) (fun i => w i ^ m i)
        (one_le_pow₀ hB) (by positivity)
        (fun i _ => hpow v hv i) (fun i _ => hpow w hw i)
        (fun i _ => abs_pow_sub_pow_box_bound hB hδ (hv i) (hw i) (hvw i) (hmdeg i))
  change |P.eval₂ (algebraMap ℚ ℝ) v - P.eval₂ (algebraMap ℚ ℝ) w| ≤ _
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ P.support, |algebraMap ℚ ℝ (P.coeff m) * ∏ i, v i ^ m i -
          algebraMap ℚ ℝ (P.coeff m) * ∏ i, w i ^ m i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ P.support, A * (Fintype.card σ * (δ * s * B ^ s) * (B ^ s) ^ Fintype.card σ) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hcoeff m) (hmonomial m hm) (abs_nonneg _) hA
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_add, Nat.mul_one, pow_add, pow_mul]
      ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial Module

variable {ι X L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

noncomputable def lieStructureConstants (e : Basis ι ℚ L) (i j k : ι) : ℚ :=
  e.repr ⁅e i, e j⁆ k

theorem lie_coordinate_formula (e : Basis ι ℚ L) (a b : L) (k : ι) :
    e.repr ⁅a, b⁆ k =
      ∑ ij : ι × ι, lieStructureConstants e ij.1 ij.2 k * e.repr a ij.1 * e.repr b ij.2 := by
  classical
  conv_lhs => rw [← e.sum_repr a, ← e.sum_repr b]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    lieStructureConstants, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def coordinateRightBracket (c : ι → ι → ι → ℚ) (x : X)
    (p : ι → MvPolynomial (X × ι) ℚ) (k : ι) : MvPolynomial (X × ι) ℚ :=
  ∑ ij : ι × ι, C (c ij.1 ij.2 k) * p ij.1 * MvPolynomial.X (x, ij.2)

noncomputable def coordinateBracketList (c : ι → ι → ι → ℚ) :
    List X → (ι → MvPolynomial (X × ι) ℚ) → (ι → MvPolynomial (X × ι) ℚ)
  | [], p => p
  | x :: xs, p => coordinateBracketList c xs (coordinateRightBracket c x p)

noncomputable def dynkinCoordinatePolynomial (c : ι → ι → ι → ℚ)
    (w : FreeSemigroup X) : ι → MvPolynomial (X × ι) ℚ :=
  coordinateBracketList c w.tail (fun i => MvPolynomial.X (w.head, i))

theorem coordinateRightBracket_totalDegree (c : ι → ι → ι → ℚ) (x : X)
    (p : ι → MvPolynomial (X × ι) ℚ) {n : ℕ}
    (hp : ∀ i, (p i).totalDegree ≤ n) (k : ι) :
    (coordinateRightBracket c x p k).totalDegree ≤ n + 1 := by
  apply totalDegree_finsetSum_le
  intro ij _
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_X]
    have h := totalDegree_mul (C (c ij.1 ij.2 k)) (p ij.1)
    rw [totalDegree_C, zero_add] at h
    exact Nat.add_le_add_right (h.trans (hp ij.1)) 1)

theorem coordinateBracketList_totalDegree (c : ι → ι → ι → ℚ) (xs : List X)
    (p : ι → MvPolynomial (X × ι) ℚ) {n : ℕ}
    (hp : ∀ i, (p i).totalDegree ≤ n) (k : ι) :
    (coordinateBracketList c xs p k).totalDegree ≤ n + xs.length := by
  induction xs generalizing p n with
  | nil => exact hp k
  | cons x xs ih =>
    simpa only [coordinateBracketList, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1 xs.length] using
      ih (coordinateRightBracket c x p) (coordinateRightBracket_totalDegree c x p hp)

theorem dynkinCoordinatePolynomial_totalDegree (c : ι → ι → ι → ℚ)
    (w : FreeSemigroup X) (k : ι) :
    (dynkinCoordinatePolynomial c w k).totalDegree ≤ w.length := by
  have h := coordinateBracketList_totalDegree c w.tail
    (fun i => MvPolynomial.X (w.head, i)) (n := 1)
    (fun _ => (totalDegree_X _).le) k
  simpa only [dynkinCoordinatePolynomial, FreeSemigroup.length, Nat.add_comm] using h

noncomputable def bchCoordinatePolynomial (c : ι → ι → ι → ℚ) (s : ℕ)
    (k : ι) : MvPolynomial (Fin 2 × ι) ℚ :=
  ∑ w ∈ bchBracketSupport s,
    C (bchBracketCoefficient s w) * dynkinCoordinatePolynomial c w k

theorem bchCoordinatePolynomial_totalDegree (c : ι → ι → ι → ℚ) (s : ℕ) (k : ι) :
    (bchCoordinatePolynomial c s k).totalDegree ≤ s := by
  apply totalDegree_finsetSum_le
  intro w hw
  have h := totalDegree_mul (C (bchBracketCoefficient s w)) (dynkinCoordinatePolynomial c w k)
  rw [totalDegree_C, zero_add] at h
  exact h.trans ((dynkinCoordinatePolynomial_totalDegree c w k).trans (bchBracketSupport_length s hw))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial

def lieCoordinateHeight (d H n : ℕ) : ℕ :=
  (d ^ 2 + H + 2) ^ ((2 * d ^ 2 + 2) ^ n)

theorem lieCoordinateHeight_pos (d H n : ℕ) : 0 < lieCoordinateHeight d H n := by
  unfold lieCoordinateHeight
  positivity

theorem lieCoordinateHeight_mono_length (d H : ℕ) : Monotone (lieCoordinateHeight d H) := by
  intro m n hmn
  unfold lieCoordinateHeight
  exact Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by omega) hmn)

theorem lieCoordinateHeight_step (d H n : ℕ) :
    (d ^ 2 + 1) * (H * lieCoordinateHeight d H n) ^ (d ^ 2) ≤
      lieCoordinateHeight d H (n + 1) := by
  let A := d ^ 2 + H + 2
  let N := d ^ 2
  let E := (2 * N + 2) ^ n
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by dsimp [N]; omega)
  have hH : H ≤ A := by dsimp [A]; omega
  have hN : N + 1 ≤ A := by dsimp [A, N]; omega
  change (N + 1) * (H * A ^ E) ^ N ≤ A ^ ((2 * N + 2) ^ (n + 1))
  calc
    (N + 1) * (H * A ^ E) ^ N ≤ A * (A * A ^ E) ^ N :=
      Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hH) _)
    _ = A ^ (1 + (1 + E) * N) := by
      rw [← pow_succ', ← pow_mul, ← pow_succ']
      congr 1
      ring
    _ ≤ A ^ ((2 * N + 2) ^ (n + 1)) := by
      apply Nat.pow_le_pow_right hA
      rw [pow_succ]
      change 1 + (1 + E) * N ≤ E * (2 * N + 2)
      nlinarith

variable {ι X : Type*} [Fintype ι]

theorem coordinateRightBracket_height (c : ι → ι → ι → ℚ) {H K : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (x : X)
    (p : ι → MvPolynomial (X × ι) ℚ)
    (hp : ∀ i, RationalPolynomialHeightLE (p i) K) (k : ι) :
    RationalPolynomialHeightLE (coordinateRightBracket c x p k)
      ((Fintype.card ι ^ 2 + 1) * (H * K) ^ (Fintype.card ι ^ 2)) := by
  have h := RationalPolynomialHeightLE.sum
    (fun ij : ι × ι => C (c ij.1 ij.2 k) * p ij.1 * MvPolynomial.X (x, ij.2))
    (fun ij => (RationalPolynomialHeightLE.C_mul (hc ij.1 ij.2 k) (hp ij.1)).mul_X (x, ij.2))
  simpa only [coordinateRightBracket, Fintype.card_prod, pow_two] using h

theorem coordinateBracketList_height (c : ι → ι → ι → ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (xs : List X)
    (p : ι → MvPolynomial (X × ι) ℚ) {n : ℕ}
    (hp : ∀ i, RationalPolynomialHeightLE (p i) (lieCoordinateHeight (Fintype.card ι) H n))
    (k : ι) :
    RationalPolynomialHeightLE (coordinateBracketList c xs p k)
      (lieCoordinateHeight (Fintype.card ι) H (n + xs.length)) := by
  induction xs generalizing p n with
  | nil => exact hp k
  | cons x xs ih =>
    have hstep : ∀ i, RationalPolynomialHeightLE (coordinateRightBracket c x p i)
        (lieCoordinateHeight (Fintype.card ι) H (n + 1)) := fun i =>
      (coordinateRightBracket_height c hc x p hp i).mono (lieCoordinateHeight_step _ _ _)
    simpa only [coordinateBracketList, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1 xs.length] using ih (coordinateRightBracket c x p) hstep

theorem dynkinCoordinatePolynomial_height (c : ι → ι → ι → ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (w : FreeSemigroup X) (k : ι) :
    RationalPolynomialHeightLE (dynkinCoordinatePolynomial c w k)
      (lieCoordinateHeight (Fintype.card ι) H w.length) := by
  have h := coordinateBracketList_height c hc w.tail
    (fun i => MvPolynomial.X (w.head, i)) (n := 0)
    (fun i => (RationalPolynomialHeightLE.X (w.head, i)).mono
      (lieCoordinateHeight_pos (Fintype.card ι) H 0)) k
  apply h.mono
  apply lieCoordinateHeight_mono_length
  change 0 + w.tail.length ≤ w.tail.length + 1
  omega

noncomputable def bchCoordinateHeight (s d H : ℕ) : ℕ :=
  ((bchBracketSupport s).card + 1) *
    (bchCoefficientHeight s * lieCoordinateHeight d H s) ^ (bchBracketSupport s).card

theorem bchCoordinatePolynomial_height (c : ι → ι → ι → ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (s : ℕ) (k : ι) :
    RationalPolynomialHeightLE (bchCoordinatePolynomial c s k)
      (bchCoordinateHeight s (Fintype.card ι) H) := by
  apply RationalPolynomialHeightLE.sum_finset
  intro w hw
  exact RationalPolynomialHeightLE.C_mul (bchBracketCoefficient_height s hw)
    ((dynkinCoordinatePolynomial_height c hc w k).mono
      (lieCoordinateHeight_mono_length _ _ (bchBracketSupport_length s hw)))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem exists_natPolynomial_eval_budget (P : Polynomial ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + N) ^ N := by
  let N := P.eval 1 + P.natDegree + 2
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro p hp
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by dsimp [N]; omega)
  have ht : 1 ≤ p + N := by linarith
  have hcoeff : ((P.eval 1 : ℕ) : ℝ) ≤ p + N := by
    have h : P.eval 1 ≤ N := by dsimp [N]; omega
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_left hp)
  have hsum : (∑ n ∈ P.support, (P.coeff n : ℝ)) = ((P.eval 1 : ℕ) : ℝ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one, Nat.cast_sum]
  calc
    P.eval₂ (Nat.castRingHom ℝ) p = ∑ n ∈ P.support, (P.coeff n : ℝ) * p ^ n := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rfl
    _ ≤ ∑ n ∈ P.support, (P.coeff n : ℝ) * (p + N) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (pow_le_pow_left₀ hp (le_add_of_nonneg_right (Nat.cast_nonneg N)) n).trans
      exact pow_le_pow_right₀ ht (Polynomial.le_natDegree_of_mem_supp n hn)
    _ = ((P.eval 1 : ℕ) : ℝ) * (p + N) ^ P.natDegree := by rw [← Finset.sum_mul, hsum]
    _ ≤ (p + N) * (p + N) ^ P.natDegree :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by linarith) _)
    _ = (p + N) ^ (P.natDegree + 1) := (pow_succ' _ _).symm
    _ ≤ (p + N) ^ N := pow_le_pow_right₀ ht (by dsimp [N]; omega)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem lieCoordinateHeight_le_exp (d H n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (lieCoordinateHeight d H n : ℝ) ≤ Real.exp ((p + 2) ^ (3 * n + 2)) := by
  have hd2 : (d : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2
  have hpexp : Real.exp p ≤ Real.exp (p ^ 2 + 1) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (p - 1)])
  have hsmall : (d : ℝ) ^ 2 + 2 ≤ Real.exp (p ^ 2 + 1) := by
    have h := Real.add_one_le_exp (p ^ 2 + 1)
    linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hbase : (d : ℝ) ^ 2 + H + 2 ≤ Real.exp ((p + 2) ^ 2) := by
    calc
      _ ≤ 2 * Real.exp (p ^ 2 + 1) := by linarith [hH.trans hpexp]
      _ ≤ Real.exp 1 * Real.exp (p ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = Real.exp (p ^ 2 + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hexponent : ((2 * d ^ 2 + 2) ^ n : ℕ) ≤ (p + 2) ^ (3 * n) := by
    push_cast
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [pow_nonneg hp 3]
  unfold lieCoordinateHeight
  push_cast
  calc
    _ ≤ (Real.exp ((p + 2) ^ 2)) ^ ((2 * d ^ 2 + 2) ^ n) :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((((2 * d ^ 2 + 2) ^ n : ℕ) : ℝ) * (p + 2) ^ 2) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((p + 2) ^ (3 * n) * (p + 2) ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexponent (by positivity))
    _ = _ := by rw [pow_add]

theorem bchCoordinateHeight_le_exp (s d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hc : (bchCoefficientHeight s : ℝ) ≤ Real.exp p)
    (hm : ((bchBracketSupport s).card : ℝ) ≤ p) :
    (bchCoordinateHeight s d H : ℝ) ≤ Real.exp ((p + 2) ^ (3 * s + 5)) := by
  have hlie := lieCoordinateHeight_le_exp d H s hp hd hH
  have hpbudget : p ≤ (p + 2) ^ (3 * s + 2) := le_power_budget hp (by omega)
  have hprod : ((bchCoefficientHeight s * lieCoordinateHeight d H s : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ (3 * s + 3)) := by
    push_cast
    calc
      _ ≤ Real.exp ((p + 2) ^ (3 * s + 2)) * Real.exp ((p + 2) ^ (3 * s + 2)) :=
        mul_le_mul (hc.trans (Real.exp_le_exp.mpr hpbudget)) hlie
          (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * (p + 2) ^ (3 * s + 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [show 3 * s + 3 = (3 * s + 2) + 1 by omega,
          pow_succ (p + 2) (3 * s + 2)]
        nlinarith [pow_nonneg (by linarith : 0 ≤ p + 2) (3 * s + 2)]
  have hcard : ((bchBracketSupport s).card : ℝ) ≤ (p + 2) ^ 1 := by
    rw [pow_one]
    linarith
  exact rational_sum_cost_le_exp (bchBracketSupport s).card
    (bchCoefficientHeight s * lieCoordinateHeight d H s) hp (3 * s + 3) 1 hprod hcard

theorem exists_bchCoordinateHeight_exp_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d H : ℕ) (p : ℝ), 0 ≤ p → (d : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (bchCoordinateHeight s d H : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  let C := bchCoefficientHeight s + (bchBracketSupport s).card + 3 * s + 7
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro d H p hp hd hH
  let q : ℝ := p + bchCoefficientHeight s + (bchBracketSupport s).card
  have hpq : p ≤ q := by
    dsimp [q]
    linarith [Nat.cast_nonneg (α := ℝ) (bchCoefficientHeight s),
      Nat.cast_nonneg (α := ℝ) (bchBracketSupport s).card]
  have hq : 0 ≤ q := hp.trans hpq
  have hc : (bchCoefficientHeight s : ℝ) ≤ Real.exp q := by
    have h := Real.add_one_le_exp q
    dsimp [q]
    dsimp [q] at h
    linarith [Nat.cast_nonneg (α := ℝ) (bchBracketSupport s).card]
  have hm : ((bchBracketSupport s).card : ℝ) ≤ q := by
    dsimp [q]
    linarith [Nat.cast_nonneg (α := ℝ) (bchCoefficientHeight s)]
  have hbound := bchCoordinateHeight_le_exp s d H hq (hd.trans hpq)
    (hH.trans (Real.exp_le_exp.mpr hpq)) hc hm
  apply hbound.trans
  apply Real.exp_le_exp.mpr
  have hbase : q + 2 ≤ p + C := by
    dsimp [q, C]
    push_cast
    nlinarith
  calc
    (q + 2) ^ (3 * s + 5) ≤ (p + C) ^ (3 * s + 5) :=
      pow_le_pow_left₀ (by linarith) hbase _
    _ ≤ (p + C) ^ C := pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open MvPolynomial Module

variable {ι X R L : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L]

theorem lie_coordinate_formula_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (a b : L) (k : ι) :
    e.repr ⁅a, b⁆ k =
      ∑ ij : ι × ι, algebraMap ℚ R (c ij.1 ij.2 k) * e.repr a ij.1 * e.repr b ij.2 := by
  classical
  conv_lhs => rw [← e.sum_repr a, ← e.sum_repr b]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coordinateRightBracket_eval_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (f : X → L) (p : ι → MvPolynomial (X × ι) ℚ) (a : L)
    (hp : ∀ i, aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (p i) = e.repr a i)
    (x : X) (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
      (coordinateRightBracket c x p k) = e.repr ⁅a, f x⁆ k := by
  simp only [coordinateRightBracket, map_sum, map_mul, aeval_C, aeval_X, hp]
  exact (lie_coordinate_formula_over e c hc a (f x) k).symm

variable [LieAlgebra ℚ L]

theorem coordinateBracketList_eval_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (f : X → L) (xs : List X) (p : ι → MvPolynomial (X × ι) ℚ) (a : L)
    (hp : ∀ i, aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (p i) = e.repr a i)
    (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
        (coordinateBracketList c xs p k) = e.repr (rightBracketList f xs a) k := by
  induction xs generalizing p a with
  | nil => exact hp k
  | cons x xs ih =>
    exact ih (coordinateRightBracket c x p) ⁅a, f x⁆
      (coordinateRightBracket_eval_over e c hc f p a hp x)

theorem dynkinCoordinatePolynomial_eval_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (f : X → L) (w : FreeSemigroup X) (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (dynkinCoordinatePolynomial c w k) =
      e.repr (dynkinWord f w) k := by
  apply coordinateBracketList_eval_over e c hc
  intro i
  simp only [aeval_X]

variable [IsScalarTower ℚ R L]

theorem bchCoordinatePolynomial_eval_over (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (s : ℕ) (a b : L) (k : ι) :
    aeval (fun xi : Fin 2 × ι => e.repr (![a, b] xi.1) xi.2)
      (bchCoordinatePolynomial c s k) = e.repr (lieBCH s a b) k := by
  change _ = e.coord k (lieBCH s a b)
  rw [lieBCH_bracket_formula]
  simp only [bchCoordinatePolynomial, map_sum, map_mul, aeval_C,
    dynkinCoordinatePolynomial_eval_over e c hc,
    LinearMap.map_smul_of_tower, Algebra.smul_def, Basis.coord_apply]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3
variable {X L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem map_freeLie_lift (φ : L →ₗ⁅ℚ⁆ M) (f : X → L) (p : FreeLieAlgebra ℚ X) :
    φ (FreeLieAlgebra.lift ℚ f p) = FreeLieAlgebra.lift ℚ (fun x => φ (f x)) p := by
  have h : φ.comp (FreeLieAlgebra.lift ℚ f) = FreeLieAlgebra.lift ℚ (fun x => φ (f x)) := by
    apply FreeLieAlgebra.hom_ext
    intro x
    simp
  exact DFunLike.congr_fun h p

theorem map_lieBCH (φ : L →ₗ⁅ℚ⁆ M) (s : ℕ) (a b : L) :
    φ (lieBCH s a b) = lieBCH s (φ a) (φ b) := by
  have hf : (fun x : Fin 2 => φ (![a, b] x)) = ![φ a, φ b] := by
    funext x
    fin_cases x <;> rfl
  simpa only [lieBCH, hf] using map_freeLie_lift φ ![a, b] (bchLiePolynomial s)

local instance r1AssociativeLieRing7 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

noncomputable def scaledFreeLieEval (s : ℕ) :
    FreeLieAlgebra ℚ X →ₗ⁅ℚ⁆ TruncatedSeries (FreeAlgebra ℚ X) s :=
  FreeLieAlgebra.lift ℚ (scaledFreeGenerator s)

@[simp] theorem scaledFreeLieEval_of (s : ℕ) (x : X) :
    scaledFreeLieEval s (FreeLieAlgebra.of ℚ x) = scaledFreeGenerator s x :=
  FreeLieAlgebra.lift_of_apply _ _

theorem scaledFreeLieEval_eq (s : ℕ) (p : FreeLieAlgebra ℚ X) :
    scaledFreeLieEval s p = truncatedSeriesMk s (freeScaleSeries (freeLieAssociativeExpansion p)) := by
  have h : FreeAlgebra.lift ℚ (scaledFreeGenerator (X := X) s) =
      (truncatedSeriesMk s).comp freeScaleSeries := by
    apply FreeAlgebra.hom_ext
    funext x
    simp [scaledFreeGenerator]
  change FreeLieAlgebra.lift ℚ (scaledFreeGenerator s) p = _
  rw [← freeLieAssociativeExpansion_eval, h]
  rfl

theorem lie_lift_eq_of_scaledFreeLieEval_eq (f : X → L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {p q : FreeLieAlgebra ℚ X}
    (h : scaledFreeLieEval s p = scaledFreeLieEval s q) :
    FreeLieAlgebra.lift ℚ f p = FreeLieAlgebra.lift ℚ f q := by
  apply lie_lift_eq_of_scaled_series_eq f hnil
  simpa only [scaledFreeLieEval_eq] using h

end Erdos3

end

section

namespace Erdos3
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
local instance r1AssociativeLieRing8 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

theorem scaledFreeGenerator_mem_layer (s : ℕ) {X : Type*} (x : X) :
    scaledFreeGenerator s x ∈ (truncatedSeriesFiltration (A := FreeAlgebra ℚ X) s).layer 1 :=
  truncatedSeriesLayer_one.mpr (scaledFreeGenerator_positive s x)

theorem lieBCH_assoc (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (a b c : L) :
    lieBCH s (lieBCH s a b) c = lieBCH s a (lieBCH s b c) := by
  let x : Fin 3 → FreeLieAlgebra ℚ (Fin 3) := FreeLieAlgebra.of ℚ
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 3)) s
  have hx (i : Fin 3) : scaledFreeGenerator s i ∈ F.layer 1 := scaledFreeGenerator_mem_layer s i
  have h : scaledFreeLieEval s (lieBCH s (lieBCH s (x 0) (x 1)) (x 2)) =
      scaledFreeLieEval s (lieBCH s (x 0) (lieBCH s (x 1) (x 2))) := by
    simp only [map_lieBCH, x, scaledFreeLieEval_of]
    rw [F.lieBCH_eq (hx 0) (hx 1), F.lieBCH_eq (hx 1) (hx 2),
      F.lieBCH_eq (F.bch_mem le_rfl (hx 0) (hx 1)) (hx 2),
      F.lieBCH_eq (hx 0) (F.bch_mem le_rfl (hx 1) (hx 2))]
    exact nilpotentBCH_assoc (F.layerAlgebra 1) F.positive_nilpotent (hx 0) (hx 1) (hx 2)
  have he := lie_lift_eq_of_scaledFreeLieEval_eq ![a, b, c] hnil h
  simpa only [map_lieBCH, x, FreeLieAlgebra.lift_of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons] using he

theorem lieBCH_zero_left (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (a : L) :
    lieBCH s 0 a = a := by
  let x : FreeLieAlgebra ℚ (Fin 1) := FreeLieAlgebra.of ℚ 0
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 1)) s
  have hx : scaledFreeGenerator s (0 : Fin 1) ∈ F.layer 1 := scaledFreeGenerator_mem_layer s 0
  have h : scaledFreeLieEval s (lieBCH s 0 x) = scaledFreeLieEval s x := by
    simp only [map_lieBCH, map_zero, x, scaledFreeLieEval_of]
    rw [F.lieBCH_eq (F.layer 1).zero_mem hx]
    exact nilpotentBCH_zero_left (F.isNilpotent_of_mem le_rfl hx)
  have he := lie_lift_eq_of_scaledFreeLieEval_eq (fun _ : Fin 1 => a) hnil h
  simpa only [map_lieBCH, map_zero, x, FreeLieAlgebra.lift_of_apply] using he

theorem lieBCH_neg_left (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (a : L) :
    lieBCH s (-a) a = 0 := by
  let x : FreeLieAlgebra ℚ (Fin 1) := FreeLieAlgebra.of ℚ 0
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 1)) s
  have hx : scaledFreeGenerator s (0 : Fin 1) ∈ F.layer 1 := scaledFreeGenerator_mem_layer s 0
  have h : scaledFreeLieEval s (lieBCH s (-x) x) = scaledFreeLieEval s 0 := by
    simp only [map_lieBCH, map_neg, map_zero, x, scaledFreeLieEval_of]
    rw [F.lieBCH_eq ((F.layer 1).neg_mem hx) hx]
    exact nilpotentBCH_neg_left (F.isNilpotent_of_mem le_rfl hx)
  have he := lie_lift_eq_of_scaledFreeLieEval_eq (fun _ : Fin 1 => a) hnil h
  simpa only [map_lieBCH, map_neg, map_zero, x, FreeLieAlgebra.lift_of_apply] using he

structure NilpotentLieBCHGroup (L : Type*) [LieRing L] [LieAlgebra ℚ L] (s : ℕ)
    (_hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) where
  coord : L

namespace NilpotentLieBCHGroup
variable {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem ext {a b : NilpotentLieBCHGroup L s hnil} (h : a.coord = b.coord) : a = b := by
  cases a
  cases b
  cases h
  rfl

noncomputable instance : Mul (NilpotentLieBCHGroup L s hnil) where
  mul a b := ⟨lieBCH s a.coord b.coord⟩

instance : One (NilpotentLieBCHGroup L s hnil) where
  one := ⟨0⟩

instance : Inv (NilpotentLieBCHGroup L s hnil) where
  inv a := ⟨-a.coord⟩

@[simp] theorem coord_mul (a b : NilpotentLieBCHGroup L s hnil) :
    (a * b).coord = lieBCH s a.coord b.coord := rfl
@[simp] theorem coord_one : (1 : NilpotentLieBCHGroup L s hnil).coord = 0 := rfl
@[simp] theorem coord_inv (a : NilpotentLieBCHGroup L s hnil) : (a⁻¹).coord = -a.coord := rfl

noncomputable instance : Group (NilpotentLieBCHGroup L s hnil) :=
  Group.ofLeftAxioms
    (fun a b c => ext (lieBCH_assoc hnil a.coord b.coord c.coord))
    (fun a => ext (lieBCH_zero_left hnil a.coord))
    (fun a => ext (lieBCH_neg_left hnil a.coord))

noncomputable def map {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥} (φ : L →ₗ⁅ℚ⁆ M) :
    NilpotentLieBCHGroup L s hnil →* NilpotentLieBCHGroup M s hM where
  toFun a := ⟨φ a.coord⟩
  map_one' := ext (map_zero φ)
  map_mul' a b := ext (map_lieBCH φ s a.coord b.coord)

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

variable {X L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

noncomputable def lieBCHList (s : ℕ) (f : X → L) : List X → L
  | [] => 0
  | x :: xs => lieBCH s (f x) (lieBCHList s f xs)

theorem map_lieBCHList (φ : L →ₗ⁅ℚ⁆ M) (s : ℕ) (f : X → L) (xs : List X) :
    φ (lieBCHList s f xs) = lieBCHList s (fun x => φ (f x)) xs := by
  induction xs with
  | nil => exact map_zero φ
  | cons x xs ih => simp only [lieBCHList, map_lieBCH, ih]

theorem lieBCHList_group_prod (s : ℕ) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (f : X → L) (xs : List X) :
    ((xs.map (fun x => (⟨f x⟩ : NilpotentLieBCHGroup L s hnil))).prod).coord =
      lieBCHList s f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, NilpotentLieBCHGroup.coord_mul, lieBCHList, ih]

noncomputable def bchProductLiePolynomial (s : ℕ) (xs : List X) : FreeLieAlgebra ℚ X :=
  freeLieTruncation s (lieBCHList s (FreeLieAlgebra.of ℚ) xs)

theorem bchProductLiePolynomial_eval (s : ℕ)
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (f : X → L) (xs : List X) :
    FreeLieAlgebra.lift ℚ f (bchProductLiePolynomial s xs) = lieBCHList s f xs := by
  rw [bchProductLiePolynomial, lift_freeLieTruncation f hnil, map_lieBCHList]
  congr 1
  funext x
  exact FreeLieAlgebra.lift_of_apply _ _

theorem bchProductLiePolynomial_support_length (s : ℕ) (xs : List X)
    {w : FreeSemigroup X} (hw : w ∈ (freeLieWordExpansion (bchProductLiePolynomial s xs)).coeff.support) :
    w.length ≤ s := freeLieTruncation_support_length s _ hw

end Erdos3

end

section

namespace Erdos3
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem lieBCH_mem (K : LieSubalgebra ℚ L) (s : ℕ) {a b : L}
    (ha : a ∈ K) (hb : b ∈ K) : lieBCH s a b ∈ K := by
  have h := map_lieBCH K.incl s (⟨a, ha⟩ : K) (⟨b, hb⟩ : K)
  change ((lieBCH s (⟨a, ha⟩ : K) (⟨b, hb⟩ : K) : K) : L) = lieBCH s a b at h
  rw [← h]
  exact (lieBCH s (⟨a, ha⟩ : K) (⟨b, hb⟩ : K)).property

namespace NilpotentLieBCHGroup
variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

def subgroup (K : LieSubalgebra ℚ L) : Subgroup (NilpotentLieBCHGroup L s hnil) where
  carrier := {a | a.coord ∈ K}
  one_mem' := K.zero_mem
  mul_mem' ha hb := lieBCH_mem K s ha hb
  inv_mem' ha := K.neg_mem ha

end NilpotentLieBCHGroup

def lieQuotientMap (I : LieIdeal ℚ L) : L →ₗ⁅ℚ⁆ L ⧸ I :=
  { I.toSubmodule.mkQ with map_lie' := by intro a b; rfl }

theorem lieQuotientMap_surjective (I : LieIdeal ℚ L) : Function.Surjective (lieQuotientMap I) :=
  Submodule.mkQ_surjective _

@[simp] theorem lieQuotientMap_eq_zero (I : LieIdeal ℚ L) (a : L) :
    lieQuotientMap I a = 0 ↔ a ∈ I := Submodule.Quotient.mk_eq_zero _

theorem lie_quotient_lowerCentralSeries_eq_bot {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (I : LieIdeal ℚ L) :
    LieModule.lowerCentralSeries ℚ (L ⧸ I) (L ⧸ I) s = ⊥ := by
  rw [← LieIdeal.lowerCentralSeries_map_eq s (lieQuotientMap_surjective I), hnil]
  simp

end Erdos3

end

section

namespace Erdos3

variable {X A : Type*} [Ring A] [Algebra ℚ A]
local instance r1AssociativeLieRing9 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

noncomputable def bchProductPolynomial (s : ℕ) (xs : List X) : FreeAlgebra ℚ X :=
  finiteLog (s + 1)
    ((xs.map (fun x => finiteExp (s + 1) (FreeAlgebra.ι ℚ x))).prod - 1)

theorem bchProductPolynomial_eval (s : ℕ) (f : X → A) (xs : List X) :
    FreeAlgebra.lift ℚ f (bchProductPolynomial s xs) =
      finiteLog (s + 1) ((xs.map (fun x => finiteExp (s + 1) (f x))).prod - 1) := by
  simp only [bchProductPolynomial, map_finiteLog, map_sub, map_one,
    map_list_prod, List.map_map, Function.comp_def, map_finiteExp, FreeAlgebra.lift_ι_apply]

namespace NilpotentAlgebraFiltration

variable {s : ℕ} (F : NilpotentAlgebraFiltration A s) (f : X → A)

theorem lieBCHList_mem (hf : ∀ x, f x ∈ F.layer 1) (xs : List X) :
    lieBCHList s f xs ∈ F.layer 1 := by
  induction xs with
  | nil => exact (F.layer 1).zero_mem
  | cons x xs ih =>
    rw [lieBCHList, F.lieBCH_eq (hf x) ih]
    exact F.bch_mem le_rfl (hf x) ih

theorem exp_lieBCHList (hf : ∀ x, f x ∈ F.layer 1) (xs : List X) :
    IsNilpotent.exp (lieBCHList s f xs) = (xs.map (fun x => IsNilpotent.exp (f x))).prod := by
  induction xs with
  | nil => exact IsNilpotent.exp_zero
  | cons x xs ih =>
    rw [lieBCHList, F.lieBCH_eq (hf x) (F.lieBCHList_mem f hf xs),
      exp_nilpotentBCH (F.layerAlgebra 1) F.positive_nilpotent (hf x) (F.lieBCHList_mem f hf xs),
      ih, List.map_cons, List.prod_cons]

theorem bchProductPolynomial_formula (hf : ∀ x, f x ∈ F.layer 1) (xs : List X) :
    FreeAlgebra.lift ℚ f (bchProductPolynomial s xs) = lieBCHList s f xs := by
  have hx := F.lieBCHList_mem f hf xs
  have hn := F.isNilpotent_of_mem le_rfl hx
  have hprod : (xs.map (fun x => finiteExp (s + 1) (f x))).prod =
      IsNilpotent.exp (lieBCHList s f xs) := by
    rw [F.exp_lieBCHList f hf xs]
    congr 1
    apply List.map_congr_left
    intro x _
    exact finiteExp_eq_exp (F.pow_eq_zero le_rfl (hf x))
  rw [bchProductPolynomial_eval, hprod,
    finiteLog_eq_log (F.pow_eq_zero le_rfl (F.exp_sub_one_mem_layer hx hn)),
    nilpotentLog_exp_sub_one hn]

end NilpotentAlgebraFiltration

theorem bchProductLiePolynomial_associativeExpansion (s : ℕ) (xs : List X) :
    freeLieAssociativeExpansion (bchProductLiePolynomial s xs) =
      freeTruncation s (bchProductPolynomial s xs) := by
  rw [bchProductLiePolynomial, freeLieTruncation_associativeExpansion]
  apply freeTruncation_eq_of_scaled_series_eq
  rw [← scaledFreeLieEval_eq, map_lieBCHList]
  have hf : (fun x : X => scaledFreeLieEval s (FreeLieAlgebra.of ℚ x)) = scaledFreeGenerator s := by
    funext x
    exact scaledFreeLieEval_of s x
  rw [hf]
  have h := (truncatedSeriesFiltration (A := FreeAlgebra ℚ X) s).bchProductPolynomial_formula
    (scaledFreeGenerator s) (scaledFreeGenerator_mem_layer s) xs
  rw [← h]
  have he : FreeAlgebra.lift ℚ (scaledFreeGenerator (X := X) s) =
      (truncatedSeriesMk s).comp freeScaleSeries := by
    apply FreeAlgebra.hom_ext
    funext x
    simp [scaledFreeGenerator]
  rw [he]
  rfl

end Erdos3

end

section

namespace Erdos3

namespace NilpotentAlgebraFiltration
variable {A : Type*} [Ring A] [Algebra ℚ A] {s t : ℕ}

def extend (F : NilpotentAlgebraFiltration A s) (hst : s ≤ t) : NilpotentAlgebraFiltration A t where
  layer := F.layer
  antitone := F.antitone
  zero_eq_top := F.zero_eq_top
  mul_mem := F.mul_mem
  terminal := le_antisymm (by
    rw [← F.terminal]
    exact F.antitone (Nat.add_le_add_right hst 1)) bot_le

end NilpotentAlgebraFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
local instance r1AssociativeLieRing10 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

theorem lieBCH_eq_add_of_isLieAbelian [IsLieAbelian L] {s : ℕ} (hs : 1 ≤ s) (a b : L) :
    lieBCH s a b = a + b := by
  let x : Fin 2 → FreeLieAlgebra ℚ (Fin 2) := FreeLieAlgebra.of ℚ
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 2)) 1
  have hx (i : Fin 2) : scaledFreeGenerator 1 i ∈ F.layer 1 := scaledFreeGenerator_mem_layer 1 i
  have hmul (i j : Fin 2) : scaledFreeGenerator 1 i * scaledFreeGenerator 1 j = 0 := by
    have h := F.mul_mem (hx i) (hx j)
    simpa only [F.terminal, Submodule.mem_bot] using h
  have hc : Commute (scaledFreeGenerator 1 (0 : Fin 2)) (scaledFreeGenerator 1 (1 : Fin 2)) := by
    change _ * _ = _ * _
    rw [hmul 0 1, hmul 1 0]
  have h : scaledFreeLieEval 1 (lieBCH s (x 0) (x 1)) = scaledFreeLieEval 1 (x 0 + x 1) := by
    simp only [map_lieBCH, map_add, x, scaledFreeLieEval_of]
    rw [(F.extend hs).lieBCH_eq (hx 0) (hx 1)]
    exact nilpotentBCH_eq_add_of_commute (F.isNilpotent_of_mem le_rfl (hx 0))
      (F.isNilpotent_of_mem le_rfl (hx 1)) hc
  have hn : LieModule.lowerCentralSeries ℚ L L 1 = ⊥ := by
    simp [LieModule.lowerCentralSeries_succ]
  have he := lie_lift_eq_of_scaledFreeLieEval_eq ![a, b] hn h
  simpa only [map_lieBCH, map_add, x, FreeLieAlgebra.lift_of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem lieBCH_eq_add_of_lie_eq_zero_pos {s : ℕ} (hs : 1 ≤ s) {a b : L}
    (hab : ⁅a, b⁆ = 0) : lieBCH s a b = a + b := by
  let K := LieSubalgebra.lieSpan ℚ L ({a, b} : Set L)
  have ha : a ∈ K := LieSubalgebra.subset_lieSpan (by simp)
  have hb : b ∈ K := LieSubalgebra.subset_lieSpan (by simp)
  have : IsLieAbelian K := by
    apply LieSubalgebra.isLieAbelian_lieSpan_iff.mpr
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact lie_self _
    · exact hab
    · rw [← lie_skew, hab, neg_zero]
    · exact lie_self _
  have h := congrArg K.incl (lieBCH_eq_add_of_isLieAbelian hs (⟨a, ha⟩ : K) (⟨b, hb⟩ : K))
  simp only [map_lieBCH, map_add] at h
  change lieBCH s a b = a + b at h
  exact h

theorem lieBCH_eq_add_of_lie_eq_zero {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) {a b : L}
    (hab : ⁅a, b⁆ = 0) : lieBCH s a b = a + b := by
  by_cases hs : 1 ≤ s
  · exact lieBCH_eq_add_of_lie_eq_zero_pos hs hab
  · have hs0 : s = 0 := by omega
    subst s
    have he (z : L) : z = 0 := by
      have hz : z ∈ LieModule.lowerCentralSeries ℚ L L 0 := by simp
      simpa only [hnil, LieSubmodule.mem_bot] using hz
    rw [he a, he b, zero_add, lieBCH_zero_left hnil]

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial

noncomputable def bchBoxCoordinateBound (s d H : ℕ) (B : ℝ) : ℝ :=
  (((s + 1) * (2 * d + 1) ^ s : ℕ) : ℝ) * bchCoordinateHeight s d H * (2 * d) * s *
    B ^ (s * (2 * d + 1))

theorem bchBoxCoordinateBound_nonneg (s d H : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ bchBoxCoordinateBound s d H B := by
  unfold bchBoxCoordinateBound
  positivity

theorem lieBCH_sub_coordinates_bound {ι L : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H s : ℕ}
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (x y : L) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hx : ∀ i, |e.repr x i| ≤ B) (hy : ∀ i, |e.repr y i| ≤ B)
    (hxy : ∀ i, |e.repr x i - e.repr y i| ≤ δ) (k : ι) :
    |e.repr (lieBCH s x (-y)) k| ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * δ := by
  classical
  let P := bchCoordinatePolynomial c s k
  let v : Fin 2 × ι → ℝ := fun z => e.repr (![x, -y] z.1) z.2
  let w : Fin 2 × ι → ℝ := fun z => e.repr (![y, -y] z.1) z.2
  have hdegree : P.totalDegree ≤ s := bchCoordinatePolynomial_totalDegree c s k
  have hv (z : Fin 2 × ι) : |v z| ≤ B := by
    rcases z with ⟨j, i⟩
    fin_cases j
    · exact hx i
    · simpa [v] using hy i
  have hw (z : Fin 2 × ι) : |w z| ≤ B := by
    rcases z with ⟨j, i⟩
    fin_cases j
    · exact hy i
    · simpa [w] using hy i
  have hvw (z : Fin 2 × ι) : |v z - w z| ≤ δ := by
    rcases z with ⟨j, i⟩
    fin_cases j
    · exact hxy i
    · simpa [v, w] using hδ
  have hcoeff (m) : |((P.coeff m : ℚ) : ℝ)| ≤ bchCoordinateHeight s (Fintype.card ι) H :=
    (bchCoordinatePolynomial_height c hc s k m).abs_real_le
  have h := abs_aeval_sub_aeval_box_bound P v w (Nat.cast_nonneg _) hB hδ hcoeff hv hw hvw hdegree
  have hyneg : lieBCH s y (-y) = 0 := by
    have hg := congrArg NilpotentLieBCHGroup.coord
      (mul_inv_cancel (⟨y⟩ : NilpotentLieBCHGroup L s hnil))
    exact hg
  have hevalv : aeval v P = e.repr (lieBCH s x (-y)) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s x (-y) k
  have hevalw : aeval w P = e.repr (lieBCH s y (-y)) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s y (-y) k
  rw [hevalv, hevalw, hyneg, map_zero, Finsupp.zero_apply, sub_zero] at h
  have hcard := polynomial_support_card_le P hdegree
  apply h.trans
  dsimp only [bchBoxCoordinateBound]
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact_mod_cast hcard

end Erdos3

end

section

namespace Erdos3

open MvPolynomial Module

variable {X : Type*}

noncomputable def bchProductWordCoefficients (s : ℕ) (xs : List X) : FreeSemigroup X →₀ ℚ :=
  (freeLieWordExpansion (bchProductLiePolynomial s xs)).coeff

noncomputable def bchProductBracketSupport (s : ℕ) (xs : List X) : Finset (FreeSemigroup X) :=
  (bchProductWordCoefficients s xs).support

noncomputable def bchProductBracketCoefficient (s : ℕ) (xs : List X) (w : FreeSemigroup X) : ℚ :=
  bchProductWordCoefficients s xs w / w.length

theorem bchProductBracketSupport_length (s : ℕ) (xs : List X) {w : FreeSemigroup X}
    (hw : w ∈ bchProductBracketSupport s xs) : w.length ≤ s :=
  bchProductLiePolynomial_support_length s xs hw

theorem bchProductWordCoefficients_eq (s : ℕ) (xs : List X) (w : FreeSemigroup X) :
    bchProductWordCoefficients s xs w =
      if w.length ≤ s then freeWordCoefficients (bchProductPolynomial s xs) w.toFreeMonoid else 0 := by
  rw [bchProductWordCoefficients, ← freeWordCoefficients_embedding,
    wordPolynomialEmbedding_freeLieExpansion, bchProductLiePolynomial_associativeExpansion,
    freeWordCoefficients_truncation, freeSemigroup_toFreeMonoid_length]

theorem lieBCHList_bracket_formula {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (s : ℕ) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (f : X → L) (xs : List X) :
    lieBCHList s f xs = ∑ w ∈ bchProductBracketSupport s xs,
      bchProductBracketCoefficient s xs w • dynkinWord f w := by
  rw [← bchProductLiePolynomial_eval s hnil f xs, ← dynkinProjection_lift]
  change (bchProductWordCoefficients s xs).sum
    (fun w r => r • ((w.length : ℚ)⁻¹ • dynkinWord f w)) = _
  simp only [Finsupp.sum, bchProductBracketSupport, bchProductBracketCoefficient,
    smul_smul, div_eq_mul_inv]

variable {ι : Type*} [Fintype ι]

noncomputable def bchProductCoordinatePolynomial (c : ι → ι → ι → ℚ) (s : ℕ)
    (xs : List X) (k : ι) : MvPolynomial (X × ι) ℚ :=
  ∑ w ∈ bchProductBracketSupport s xs,
    C (bchProductBracketCoefficient s xs w) * dynkinCoordinatePolynomial c w k

theorem bchProductCoordinatePolynomial_totalDegree (c : ι → ι → ι → ℚ) (s : ℕ)
    (xs : List X) (k : ι) :
    (bchProductCoordinatePolynomial c s xs k).totalDegree ≤ s := by
  apply totalDegree_finsetSum_le
  intro w hw
  have h := totalDegree_mul (C (bchProductBracketCoefficient s xs w)) (dynkinCoordinatePolynomial c w k)
  rw [totalDegree_C, zero_add] at h
  exact h.trans ((dynkinCoordinatePolynomial_totalDegree c w k).trans
    (bchProductBracketSupport_length s xs hw))

theorem bchProductCoordinatePolynomial_support_card [Fintype X]
    (c : ι → ι → ι → ℚ) (s : ℕ) (xs : List X) (k : ι) :
    (bchProductCoordinatePolynomial c s xs k).support.card ≤
      (s + 1) * (Fintype.card X * Fintype.card ι + 1) ^ s := by
  simpa only [Fintype.card_prod] using polynomial_support_card_le
    (bchProductCoordinatePolynomial c s xs k) (bchProductCoordinatePolynomial_totalDegree c s xs k)

theorem bchProductCoordinatePolynomial_eval_over {R L : Type*} [CommRing R] [Algebra ℚ R]
    [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
    (e : Basis ι R L) (c : ι → ι → ι → ℚ)
    (hc : ∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k)
    (s : ℕ) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (f : X → L) (xs : List X) (k : ι) :
    aeval (fun xi : X × ι => e.repr (f xi.1) xi.2)
      (bchProductCoordinatePolynomial c s xs k) = e.repr (lieBCHList s f xs) k := by
  change _ = e.coord k (lieBCHList s f xs)
  rw [lieBCHList_bracket_formula s hnil]
  simp only [bchProductCoordinatePolynomial, map_sum, map_mul, aeval_C,
    dynkinCoordinatePolynomial_eval_over e c hc,
    LinearMap.map_smul_of_tower, Algebra.smul_def, Basis.coord_apply]

end Erdos3

end

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem dynkinWord_eq_zero_of_abelian [IsLieAbelian L] (f : X → L)
    (w : FreeSemigroup X) (hw : w.tail ≠ []) : dynkinWord f w = 0 := by
  unfold dynkinWord
  cases h : w.tail with
  | nil => exact False.elim (hw h)
  | cons x xs =>
      simp only [rightBracketList_cons, Module.End.mul_apply, rightBracket_apply,
        trivial_lie_zero, map_zero]

theorem bch_linear_words_sum {s : ℕ} (hs : 1 ≤ s) (a b : L) :
    ∑ w ∈ (bchBracketSupport s).filter (fun w => w.tail = []),
      bchBracketCoefficient s w • dynkinWord ![a, b] w = a + b := by
  classical
  let : LieRing (ℚ × ℚ) := LieRing.ofAssociativeRing
  let : IsLieAbelian (ℚ × ℚ) :=
    ⟨fun x y => by rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]⟩
  let φ : (ℚ × ℚ) →ₗ[ℚ] L :=
    (LinearMap.fst ℚ ℚ ℚ).smulRight a + (LinearMap.snd ℚ ℚ ℚ).smulRight b
  let x : ℚ × ℚ := (1, 0)
  let y : ℚ × ℚ := (0, 1)
  have hxy (i : Fin 2) : φ (![x, y] i) = ![a, b] i := by
    fin_cases i <;> simp [φ, x, y]
  have hterm (w : FreeSemigroup (Fin 2)) :
      φ (dynkinWord ![x, y] w) = if w.tail = [] then dynkinWord ![a, b] w else 0 := by
    by_cases hw : w.tail = []
    · simp only [hw, if_pos, dynkinWord, rightBracketList_nil, Module.End.one_apply]
      exact hxy w.head
    · rw [dynkinWord_eq_zero_of_abelian _ _ hw, map_zero, if_neg hw]
  have h := congrArg φ (lieBCH_eq_add_of_isLieAbelian hs x y)
  rw [lieBCH_bracket_formula] at h
  simp only [map_sum, map_smul, hterm, smul_ite, smul_zero] at h
  simpa only [Finset.sum_filter, map_add, hxy 0, hxy 1, φ, x, y,
    LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    one_smul, zero_smul, add_zero, zero_add] using h

theorem lieBCH_eq_add_nonlinear_sum {s : ℕ} (hs : 1 ≤ s) (a b : L) :
    lieBCH s a b = a + b +
      ∑ w ∈ (bchBracketSupport s).filter (fun w => w.tail ≠ []),
        bchBracketCoefficient s w • dynkinWord ![a, b] w := by
  classical
  rw [lieBCH_bracket_formula, ← bch_linear_words_sum hs a b]
  exact (Finset.sum_filter_add_sum_filter_not (bchBracketSupport s)
    (fun w => w.tail = []) (fun w => bchBracketCoefficient s w • dynkinWord ![a, b] w)).symm

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {X : Type*} [Fintype X]

theorem freeWordSet_card_le (t : Finset (FreeMonoid X)) (s : ℕ)
    (ht : ∀ w ∈ t, w.length ≤ s) :
    t.card ≤ (s + 1) * (Fintype.card X + 1) ^ s := by
  classical
  let code : t → (Σ n : Fin (s + 1), Fin n.val → X) := fun w =>
    ⟨⟨w.val.toList.length, Nat.lt_succ_of_le (ht w w.property)⟩, w.val.toList.get⟩
  have hinj : Function.Injective code := by
    intro u v huv
    have hl := congrArg (fun z : Σ n : Fin (s + 1), Fin n.val → X => List.ofFn z.2) huv
    change List.ofFn u.val.toList.get = List.ofFn v.val.toList.get at hl
    rw [List.ofFn_get, List.ofFn_get] at hl
    exact Subtype.ext (congrArg FreeMonoid.ofList hl)
  have hcard := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at hcard
  calc
    t.card ≤ ∑ n : Fin (s + 1), Fintype.card X ^ n.val := hcard
    _ ≤ ∑ _n : Fin (s + 1), (Fintype.card X + 1) ^ s := by
      apply Finset.sum_le_sum
      intro n _
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ n.isLt))
    _ = _ := by simp

theorem bchProductBracketSupport_card_le (s : ℕ) (xs : List X) :
    (bchProductBracketSupport s xs).card ≤ (s + 1) * (Fintype.card X + 1) ^ s := by
  classical
  let t := (bchProductBracketSupport s xs).image FreeSemigroup.toFreeMonoid
  have h := freeWordSet_card_le t s (by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    simpa only [freeSemigroup_toFreeMonoid_length] using bchProductBracketSupport_length s xs hv)
  simpa only [t, Finset.card_image_of_injective _ FreeSemigroup.toFreeMonoid_injective] using h

end Erdos3

end

end OAI
end

section
/- Mathlib d13f23b723b8, LinearAlgebra/TensorProduct/Defs.lean.
The tmul-zero case in the published induction principle follows from the
zero tensor identity. Apply the registry induction principle to the remaining cases.
Released under the Apache License 2.0. -/

open scoped TensorProduct

namespace TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

protected theorem inductionOn {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa only [zero_tmul] using tmul (0 : M) (0 : N)) tmul add

end TensorProduct
end

section
namespace OAI

section

namespace Erdos3

theorem abs_div_sub_div_bound {a b u v r D M E : ℝ} (hr : 0 < r)
    (hu : r ≤ u) (hv : r ≤ v) (hD : 0 ≤ D) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hab : |a - b| ≤ D) (hb : |b| ≤ M) (huv : |u - v| ≤ E) :
    |a / u - b / v| ≤ D / r + M * E / (r * r) := by
  have hu0 : 0 < u := hr.trans_le hu
  have hv0 : 0 < v := hr.trans_le hv
  have heq : a / u - b / v = (a - b) / u + b * (v - u) / (u * v) := by
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ |(a - b) / u| + |b * (v - u) / (u * v)| := abs_add_le _ _
    _ = |a - b| / u + |b| * |u - v| / (u * v) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm v u]
    _ ≤ D / r + M * E / (r * r) :=
      add_le_add (div_le_div₀ hD hab hr hu)
        (div_le_div₀ (mul_nonneg hM hE) (mul_le_mul hb huv (abs_nonneg _) hM)
          (mul_pos hr hr) (mul_le_mul hu hv hr.le hu0.le))

end Erdos3

end

section

namespace Erdos3

open scoped NNReal Manifold ContDiff

variable {ι X : Type*} [Fintype ι]

noncomputable def normalizedCutoffs (f : ι → X → ℝ) (i : ι) (x : X) : ℝ :=
  f i x / ∑ j, f j x

theorem cutoffCover_sum_ge_one (f : ι → X → ℝ) (hpos : ∀ i x, 0 ≤ f i x)
    (hcover : ∀ x, ∃ i, f i x = 1) (x : X) : 1 ≤ ∑ i, f i x := by
  obtain ⟨i, hi⟩ := hcover x
  rw [← hi]
  exact Finset.single_le_sum (fun j _ => hpos j x) (Finset.mem_univ i)

theorem normalizedCutoffs_range (f : ι → X → ℝ) (hpos : ∀ i x, 0 ≤ f i x)
    (hcover : ∀ x, ∃ i, f i x = 1) (i : ι) (x : X) :
    0 ≤ normalizedCutoffs f i x ∧ normalizedCutoffs f i x ≤ 1 := by
  have hs := cutoffCover_sum_ge_one f hpos hcover x
  refine ⟨div_nonneg (hpos i x) (by linarith), ?_⟩
  apply (div_le_one (by linarith : (0 : ℝ) < ∑ j, f j x)).mpr
  exact Finset.single_le_sum (fun j _ => hpos j x) (Finset.mem_univ i)

theorem sum_normalizedCutoffs (f : ι → X → ℝ) (hpos : ∀ i x, 0 ≤ f i x)
    (hcover : ∀ x, ∃ i, f i x = 1) (x : X) : ∑ i, normalizedCutoffs f i x = 1 := by
  simp only [normalizedCutoffs, ← Finset.sum_div]
  exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (cutoffCover_sum_ge_one f hpos hcover x)))

theorem tsupport_normalizedCutoffs_subset [TopologicalSpace X]
    (f : ι → X → ℝ) (i : ι) : tsupport (normalizedCutoffs f i) ⊆ tsupport (f i) := by
  apply closure_mono
  intro x hx hzero
  exact hx (by simp only [normalizedCutoffs, hzero, zero_div])

theorem lipschitz_normalizedCutoffs [PseudoMetricSpace X]
    (f : ι → X → ℝ) (K : ℝ≥0) (hLip : ∀ i, LipschitzWith K (f i))
    (hrange : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (hcover : ∀ x, ∃ i, f i x = 1) (i : ι) :
    LipschitzWith ((Fintype.card ι + 1) * K) (normalizedCutoffs f i) := by
  have hpos := fun i x => (hrange i x).1
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hdiff (j) : |f j x - f j y| ≤ (K : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using (hLip j).dist_le_mul x y
  have hsum : |(∑ j, f j x) - ∑ j, f j y| ≤ (Fintype.card ι : ℝ) * K * dist x y := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |f j x - f j y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, (K : ℝ) * dist x y := Finset.sum_le_sum (fun j _ => hdiff j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h := abs_div_sub_div_bound (r := 1) (by norm_num)
    (cutoffCover_sum_ge_one f hpos hcover x) (cutoffCover_sum_ge_one f hpos hcover y)
    (by positivity) (M := 1) (by norm_num) (by positivity) (hdiff i)
    (by rw [abs_of_nonneg (hrange i y).1]; exact (hrange i y).2) hsum
  rw [Real.dist_eq]
  apply h.trans_eq
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  ring

theorem contMDiff_normalizedCutoffs_comp
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (f : ι → X → ℝ) (q : M → X)
    (hsmooth : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun g => f i (q g)))
    (hpos : ∀ i x, 0 ≤ f i x) (hcover : ∀ x, ∃ i, f i x = 1) (i : ι) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun g => normalizedCutoffs f i (q g)) := by
  apply (hsmooth i).div₀ (ContMDiff.sum (fun j _ => hsmooth j))
  intro g
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (cutoffCover_sum_ge_one f hpos hcover (q g)))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

noncomputable def boxCoverMeshCount (B : ℝ) (K : ℝ≥0) (ε : ℝ) : ℕ :=
  ⌈2 * B * K / ε⌉₊ + 1

theorem boxCoverMeshCount_pos (B : ℝ) (K : ℝ≥0) (ε : ℝ) : 0 < boxCoverMeshCount B K ε := by
  unfold boxCoverMeshCount
  omega

theorem boxCoverMeshCount_error {B ε : ℝ} (K : ℝ≥0) (hε : 0 < ε) :
    K * (2 * B / boxCoverMeshCount B K ε) ≤ ε := by
  have hN : (0 : ℝ) < boxCoverMeshCount B K ε := by exact_mod_cast boxCoverMeshCount_pos B K ε
  have hceil : 2 * B * K / ε ≤ (boxCoverMeshCount B K ε : ℝ) := by
    exact (Nat.le_ceil _).trans (by unfold boxCoverMeshCount; push_cast; linarith)
  have hm := (div_le_iff₀ hε).mp hceil
  rw [← mul_div_assoc, div_le_iff₀ hN]
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem boxCoverMeshCount_add_one_le_exp {B ε p : ℝ} (K : ℝ≥0)
    (hB0 : 0 ≤ B) (hε : 0 < ε) (hp : 0 ≤ p)
    (hB : B ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p) (hεinv : 1 / ε ≤ Real.exp p) :
    ((boxCoverMeshCount B K ε + 1 : ℕ) : ℝ) ≤ Real.exp (3 * p + 4) := by
  have hprod : 2 * B * K / ε ≤ 2 * Real.exp (3 * p) := by
    calc
      _ = 2 * (B * K * (1 / ε)) := by ring
      _ ≤ 2 * (Real.exp p * Real.exp p * Real.exp p) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * B * K / ε)).le
  have hone : 1 ≤ Real.exp (3 * p) := Real.one_le_exp (by linarith)
  have hfive : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ 5 * Real.exp (3 * p) := by
      unfold boxCoverMeshCount
      push_cast
      linarith
    _ ≤ Real.exp 4 * Real.exp (3 * p) := mul_le_mul_of_nonneg_right hfive (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem boxCoverCount_le_exp (C d : ℕ) (hC : 2 ≤ C) (K : ℝ≥0) {B ε p : ℝ}
    (hB0 : 0 ≤ B) (hε : 0 < ε) (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p)
    (hB : B ≤ Real.exp ((p + C) ^ C)) (hK : (K : ℝ) ≤ Real.exp ((p + C) ^ C))
    (hεinv : 1 / ε ≤ Real.exp ((p + C) ^ C)) :
    (((boxCoverMeshCount B K ε + 1) ^ d : ℕ) : ℝ) ≤
      Real.exp ((p + (C + 5)) ^ (C + 5)) := by
  let t : ℝ := p + (C + 5 : ℕ)
  have ht : 5 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  have ht1 : 1 ≤ t := by linarith
  have hpt : p ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  have hq : (p + C) ^ C ≤ t ^ C :=
    pow_le_pow_left₀ (by positivity) (by dsimp [t]; push_cast; linarith) C
  have hfactor : 3 * (p + C) ^ C + 4 ≤ t ^ (C + 2) := by
    have hpow : 1 ≤ t ^ C := one_le_pow₀ ht1
    have hsquare : 7 ≤ t ^ 2 := by nlinarith
    calc
      _ ≤ 7 * t ^ C := by linarith
      _ ≤ t ^ 2 * t ^ C := mul_le_mul_of_nonneg_right hsquare (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hmesh := boxCoverMeshCount_add_one_le_exp K hB0 hε (by positivity) hB hK hεinv
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (3 * (p + C) ^ C + 4)) ^ d := pow_le_pow_left₀ (by positivity) hmesh d
    _ = Real.exp ((d : ℝ) * (3 * (p + C) ^ C + 4)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (t * t ^ (C + 2)) := Real.exp_le_exp.mpr
      (mul_le_mul (hd.trans hpt) hfactor (by positivity) (by linarith))
    _ = Real.exp (t ^ (C + 3)) := by rw [show C + 3 = (C + 2) + 1 by omega, pow_succ' t (C + 2)]
    _ ≤ Real.exp (t ^ (C + 5)) := Real.exp_le_exp.mpr (pow_le_pow_right₀ ht1 (by omega))
    _ = _ := by simp [t]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem shifted_power_self_mono {p : ℝ} (hp : 0 ≤ p) {C D : ℕ} (hC : 1 ≤ C) (hCD : C ≤ D) :
    (p + C) ^ C ≤ (p + D) ^ D := by
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hC.trans hCD
  apply (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr hCD)) C).trans
  exact pow_le_pow_right₀ (by linarith) hCD

theorem metricPartition_constant_le_exp (n : ℕ) (r : ℝ≥0) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ Real.exp p) (hr : 1 / (r : ℝ) ≤ Real.exp p) :
    (((2 * n + 1 : ℝ≥0) / r : ℝ≥0) : ℝ) ≤ Real.exp (2 * p + 2) := by
  have hnum : 2 * (n : ℝ) + 1 ≤ 3 * Real.exp p := by
    linarith [Real.one_le_exp_iff.mpr hp]
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  change (2 * (n : ℝ) + 1) / r ≤ _
  calc
    _ = (2 * (n : ℝ) + 1) * (1 / r) := by ring
    _ ≤ (3 * Real.exp p) * Real.exp p :=
      mul_le_mul hnum hr (by positivity) (by positivity)
    _ = 3 * Real.exp (2 * p) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp 2 * Real.exp (2 * p) := mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem metricPartition_constant_power_budget (C n : ℕ) (hC : 2 ≤ C) (r : ℝ≥0) {p : ℝ}
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ Real.exp ((p + C) ^ C))
    (hr : 1 / (r : ℝ) ≤ Real.exp ((p + C) ^ C)) :
    (((2 * n + 1 : ℝ≥0) / r : ℝ≥0) : ℝ) ≤ Real.exp ((p + (C + 3)) ^ (C + 3)) := by
  apply (metricPartition_constant_le_exp n r (by positivity) hn hr).trans
  apply Real.exp_le_exp.mpr
  let t : ℝ := p + (C + 3 : ℕ)
  have ht : 5 ≤ t := by
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    push_cast
    linarith
  have hpow : 1 ≤ t ^ C := one_le_pow₀ (by linarith)
  have hq : (p + C) ^ C ≤ t ^ C :=
    pow_le_pow_left₀ (by positivity) (by dsimp [t]; push_cast; linarith) C
  calc
    _ ≤ 4 * t ^ C := by linarith
    _ ≤ t * t ^ C := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = t ^ (C + 1) := (pow_succ' t C).symm
    _ ≤ t ^ (C + 3) := pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := by simp [t]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {G : Type*} [Group G]

theorem exists_representative_factors_of_reductions (Γ : Subgroup G)
    (H : ℕ → Subgroup G) (s : ℕ) (P : G → Prop)
    (hzero : H 0 = ⊤) (hterminal : H s = ⊥)
    (hstep : ∀ i < s, ∀ g ∈ H i,
      ∃ r, P r ∧ ∃ w ∈ Γ, r⁻¹ * g * w⁻¹ ∈ H (i + 1)) :
    ∀ g : G, ∃ rs : List G, rs.length = s ∧ (∀ r ∈ rs, P r) ∧
      ∃ γ ∈ Γ, g = rs.prod * γ := by
  have haux (n : ℕ) : ∀ i, i + n = s → ∀ g ∈ H i,
      ∃ rs : List G, rs.length = n ∧ (∀ r ∈ rs, P r) ∧
        ∃ γ ∈ Γ, g = rs.prod * γ := by
    induction n with
    | zero =>
      intro i hi g hg
      have his : i = s := by omega
      subst i
      have hg1 : g = 1 := by simpa only [hterminal, Subgroup.mem_bot] using hg
      exact ⟨[], rfl, by simp, 1, Γ.one_mem, by simpa using hg1⟩
    | succ n ih =>
      intro i hi g hg
      obtain ⟨r, hr, w, hw, hrem⟩ := hstep i (by omega) g hg
      obtain ⟨rs, hlen, hP, γ, hγ, heq⟩ := ih (i + 1) (by omega) _ hrem
      refine ⟨r :: rs, by simp [hlen], ?_, γ * w, Γ.mul_mem hγ hw, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hr
        · exact hP a ha
      · calc
          g = r * (r⁻¹ * g * w⁻¹) * w := by group
          _ = (r :: rs).prod * (γ * w) := by rw [heq, List.prod_cons]; group
  intro g
  exact haux s 0 (by omega) g (by simp [hzero])

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped ENNReal NNReal

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]

theorem dist_le_dist_mul_of_separated_ball (Γ : Subgroup G) (z : G) (R : ℝ)
    (hsep : ∀ γ ∈ Γ, γ ≠ 1 → 4 * R ≤ dist z (z * γ))
    {x y : G} (hx : dist x z ≤ R) (hy : dist y z ≤ R) (γ : Γ) :
    dist x y ≤ dist x (y * γ) := by
  by_cases hγ : (γ : G) = 1
  · simp only [hγ, mul_one, le_refl]
  · have hs := hsep γ γ.property hγ
    have hchain : dist z (z * γ) ≤ dist z x + dist x (y * γ) + dist (y * γ) (z * γ) :=
      (dist_triangle z x (z * γ)).trans (by linarith [dist_triangle x (y * γ) (z * γ)])
    rw [dist_mul_right] at hchain
    have hxy := dist_triangle x z y
    rw [dist_comm z x] at hchain
    rw [dist_comm z y] at hxy
    linarith

theorem rightCosetEDist_eq_edist_of_separated_ball (Γ : Subgroup G) (z : G) (R : ℝ)
    (hsep : ∀ γ ∈ Γ, γ ≠ 1 → 4 * R ≤ dist z (z * γ))
    {x y : G} (hx : dist x z ≤ R) (hy : dist y z ≤ R) :
    rightCosetEDist Γ x y = edist x y := by
  apply le_antisymm (rightCosetEDist_le Γ x y)
  apply le_iInf
  intro γ
  simp only [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_le_dist_mul_of_separated_ball Γ z R hsep hx hy γ)

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem separated_ball_of_lipschitz_left (Γ : Subgroup G) {δ R : ℝ} {C : ℝ≥0}
    (hC : 0 < C) (hgap : ∀ γ ∈ Γ, γ ≠ 1 → δ ≤ dist 1 γ)
    (hR : 4 * R * C ≤ δ) (z : G) (hleft : LipschitzWith C (fun x => z⁻¹ * x)) :
    ∀ γ ∈ Γ, γ ≠ 1 → 4 * R ≤ dist z (z * γ) := by
  intro γ hγ hne
  have hLip : dist 1 γ ≤ (C : ℝ) * dist z (z * γ) := by
    simpa only [inv_mul_cancel, inv_mul_cancel_left] using hleft.dist_le_mul z (z * γ)
  have hC' : (0 : ℝ) < C := hC
  have hg := hgap γ hγ hne
  nlinarith

variable [IsTopologicalGroup G]

theorem quotient_dist_eq_of_separated_ball (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G))
    (z : G) (R : ℝ) (hsep : ∀ γ ∈ Γ, γ ≠ 1 → 4 * R ≤ dist z (z * γ)) :
    letI := rightCosetMetricSpace Γ hΓ
    ∀ {x y : G}, dist x z ≤ R → dist y z ≤ R →
      dist (QuotientGroup.mk x : G ⧸ Γ) (QuotientGroup.mk y) = dist x y := by
  let := rightCosetMetricSpace Γ hΓ
  intro x y hx hy
  have h : edist (QuotientGroup.mk x : G ⧸ Γ) (QuotientGroup.mk y) = edist x y :=
    rightCosetEDist_eq_edist_of_separated_ball Γ z R hsep hx hy
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal h

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : N, ENorm (TangentSpace J x)]

theorem pathELength_comp_le_of_mfderiv_norm_le {φ : M → N}
    (hφ : ContMDiff I J 1 φ)
    (hbound : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J φ x v‖ₑ ≤ ‖v‖ₑ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (a b : ℝ) :
    pathELength J (φ ∘ γ) a b ≤ pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_mono
  intro t
  exact (congrArg (fun v : TangentSpace J (φ (γ t)) => ‖v‖ₑ)
    (mfderiv_comp_apply t (hφ.mdifferentiableAt one_ne_zero)
      (hγ.mdifferentiableAt one_ne_zero) 1)).trans_le (hbound (γ t) _)

variable [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  [∀ x : N, ENormSMulClass ℝ (TangentSpace J x)]

theorem riemannianEDist_le_of_mfderiv_norm_le {φ : M → N}
    (hφ : ContMDiff I J 1 φ)
    (hbound : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J φ x v‖ₑ ≤ ‖v‖ₑ)
    (x y : M) : riemannianEDist J (φ x) (φ y) ≤ riemannianEDist I x y := by
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hends : riemannianEDist J (φ x) (φ y) ≤ pathELength J (φ ∘ γ) 0 1 :=
    riemannianEDist_le_pathELength (hφ.comp hγ).contMDiffOn
      (by simp only [Function.comp_apply, hγ0])
      (by simp only [Function.comp_apply, hγ1]) zero_le_one
  exact (hends.trans (pathELength_comp_le_of_mfderiv_norm_le hφ hbound hγ 0 1)).trans_lt hlen

end Erdos3

end

section

namespace Erdos3

open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal Bundle

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : N, ENorm (TangentSpace J x)]

theorem pathELength_comp_le_mul_of_mfderiv_bound {φ : M → N} {C : ℝ≥0}
    (hφ : ContMDiff I J 1 φ)
    (hbound : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J φ x v‖ₑ ≤ C * ‖v‖ₑ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (a b : ℝ) :
    pathELength J (φ ∘ γ) a b ≤ C * pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
    ← lintegral_const_mul' (C : ℝ≥0∞) _ (by simp)]
  apply lintegral_mono
  intro t
  exact (congrArg (fun v : TangentSpace J (φ (γ t)) => ‖v‖ₑ)
    (mfderiv_comp_apply t (hφ.mdifferentiableAt one_ne_zero)
      (hγ.mdifferentiableAt one_ne_zero) 1)).trans_le (hbound (γ t) _)

variable [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  [∀ x : N, ENormSMulClass ℝ (TangentSpace J x)]

theorem riemannianEDist_le_mul_of_mfderiv_bound {φ : M → N} {C : ℝ≥0}
    (hC : 0 < C) (hφ : ContMDiff I J 1 φ)
    (hbound : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J φ x v‖ₑ ≤ C * ‖v‖ₑ)
    (x y : M) : riemannianEDist J (φ x) (φ y) ≤ C * riemannianEDist I x y := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCt : (C : ℝ≥0∞) ≠ ⊤ := by simp
  apply le_of_forall_gt
  intro r hr
  have hinput : riemannianEDist I x y < r / C := by
    apply (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hCt)).mpr
    simpa only [mul_comm] using hr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hinput zero_lt_one
  have hends : riemannianEDist J (φ x) (φ y) ≤ pathELength J (φ ∘ γ) 0 1 :=
    riemannianEDist_le_pathELength (hφ.comp hγ).contMDiffOn
      (by simp only [Function.comp_apply, hγ0])
      (by simp only [Function.comp_apply, hγ1]) zero_le_one
  have hmul : (C : ℝ≥0∞) * pathELength I γ 0 1 < r := by
    simpa only [mul_comm] using
      (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hCt)).mp hlen
  exact (hends.trans (pathELength_comp_le_mul_of_mfderiv_bound hφ hbound hγ 0 1)).trans_lt hmul

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped Manifold

def tangentModelVector {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {x : M} (v : TangentSpace I x) : E := v

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal Bundle Topology

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)]

theorem coordinate_edist_le_mul_pathELength {f : M → F} {C : ℝ≥0}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ t ∈ Icc a b, ∀ v : TangentSpace I (γ t),
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f (γ t) v)‖ₑ ≤ C * ‖v‖ₑ) :
    edist (f (γ a)) (f (γ b)) ≤ C * pathELength I γ a b := by
  have hsmooth : ContDiff ℝ 1 (f ∘ γ) := (hf.comp hγ).contDiff
  calc
    _ = ‖(f ∘ γ) b - (f ∘ γ) a‖ₑ := by rw [edist_comm, edist_eq_enorm_sub]; rfl
    _ ≤ ∫⁻ t in Icc a b, ‖deriv (f ∘ γ) t‖ₑ :=
      enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hsmooth.contDiffOn hab
    _ ≤ ∫⁻ t in Icc a b, C * ‖mfderiv 𝓘(ℝ) I γ t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hchain := mfderiv_comp_apply t (hf.mdifferentiableAt one_ne_zero)
        (hγ.mdifferentiableAt one_ne_zero) 1
      rw [mfderiv_eq_fderiv] at hchain
      change deriv (f ∘ γ) t = tangentModelVector
        (mfderiv I 𝓘(ℝ, F) f (γ t) (mfderiv 𝓘(ℝ) I γ t 1)) at hchain
      rw [hchain]
      exact hbound t ht _
    _ = C * pathELength I γ a b := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, pathELength_eq_lintegral_mfderiv_Icc]

theorem coordinate_path_stays_in_closedBall {f : M → F} {C r : ℝ≥0}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hbound : ∀ x, f x ∈ Metric.closedBall (f (γ 0)) r → ∀ v : TangentSpace I x,
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f x v)‖ₑ ≤ C * ‖v‖ₑ)
    (hshort : (C : ℝ≥0∞) * pathELength I γ 0 1 < r) :
    ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ∈ Metric.closedBall (f (γ 0)) r := by
  let A := {t : ℝ | f (γ t) ∈ Metric.closedBall (f (γ 0)) r}
  have hA : IsClosed (A ∩ Icc 0 1) :=
    ((Metric.isClosed_closedBall).preimage (hf.continuous.comp hγ.continuous)).inter isClosed_Icc
  have hzero : (0 : ℝ) ∈ A := Metric.mem_closedBall_self r.coe_nonneg
  apply hA.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hzero
  intro t ht hAt
  have hvariation := coordinate_edist_le_mul_pathELength hf hγ ht.1
    (fun u hu => hbound (γ u) (hAt hu))
  have hlength : (C : ℝ≥0∞) * pathELength I γ 0 t ≤ C * pathELength I γ 0 1 := by
    gcongr
    exact ht.2.le
  have hlt : edist (f (γ 0)) (f (γ t)) < r := hvariation.trans_lt
    (hlength.trans_lt hshort)
  have hball : f (γ t) ∈ Metric.ball (f (γ 0)) r := by
    rw [← Metric.eball_coe, Metric.mem_eball, edist_comm]
    exact hlt
  have hnhds : {u | f (γ u) ∈ Metric.ball (f (γ 0)) r} ∈ 𝓝 t :=
    (Metric.isOpen_ball.preimage (hf.continuous.comp hγ.continuous)).mem_nhds hball
  exact Filter.mem_of_superset (nhdsWithin_le_nhds hnhds)
    (fun u hu => Metric.ball_subset_closedBall hu)

theorem coordinate_edist_le_of_short_path {f : M → F} {C r : ℝ≥0}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hbound : ∀ x, f x ∈ Metric.closedBall (f (γ 0)) r → ∀ v : TangentSpace I x,
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f x v)‖ₑ ≤ C * ‖v‖ₑ)
    (hshort : (C : ℝ≥0∞) * pathELength I γ 0 1 < r) :
    edist (f (γ 0)) (f (γ 1)) ≤ C * pathELength I γ 0 1 :=
  coordinate_edist_le_mul_pathELength hf hγ zero_le_one
    (fun t ht => hbound (γ t) (coordinate_path_stays_in_closedBall hf hγ hbound hshort t ht))

end Erdos3

end

section

namespace Erdos3

open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal Bundle Topology

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]

theorem coordinate_edist_le_of_riemannianEDist_lt {f : M → F} {C r : ℝ≥0}
    (hC : 0 < C) (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (x y : M)
    (hbound : ∀ z, f z ∈ Metric.closedBall (f x) r → ∀ v : TangentSpace I z,
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f z v)‖ₑ ≤ C * ‖v‖ₑ)
    (hnear : (C : ℝ≥0∞) * riemannianEDist I x y < r) :
    edist (f x) (f y) ≤ C * riemannianEDist I x y := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCt : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  apply le_of_forall_gt
  intro q hq
  have hmin : (C : ℝ≥0∞) * riemannianEDist I x y < min q r := lt_min hq hnear
  have hinput : riemannianEDist I x y < min q r / C := by
    apply (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hCt)).mpr
    simpa only [mul_comm] using hmin
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hinput zero_lt_one
  have hmul : (C : ℝ≥0∞) * pathELength I γ 0 1 < min q r := by
    simpa only [mul_comm] using
      (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hCt)).mp hlen
  have hb : ∀ z, f z ∈ Metric.closedBall (f (γ 0)) r → ∀ v : TangentSpace I z,
      ‖tangentModelVector (mfderiv I 𝓘(ℝ, F) f z v)‖ₑ ≤ C * ‖v‖ₑ := by
    simpa only [hγ0] using hbound
  have hv := coordinate_edist_le_of_short_path hf hγ hb (hmul.trans_le (min_le_right q r))
  rw [hγ0, hγ1] at hv
  exact hv.trans_lt (hmul.trans_le (min_le_left q r))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def coordinateL2Norm (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

theorem coordinateL2Norm_nonneg (v : ι → ℝ) : 0 ≤ coordinateL2Norm v := Real.sqrt_nonneg _

theorem coordinateL2Norm_le_card_bound (v : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i, |v i| ≤ B) : coordinateL2Norm v ≤ (Fintype.card ι + 1) * B := by
  unfold coordinateL2Norm
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hsum : (∑ i, v i ^ 2) ≤ (Fintype.card ι : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ =>
        sq_le_sq.mpr ((hv i).trans_eq (abs_of_nonneg hB).symm)
      _ = _ := by simp
  apply hsum.trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι), sq_nonneg (Fintype.card ι : ℝ)]

theorem coordinateL2Norm_matrix_le (A : κ → ι → ℝ) (v : ι → ℝ) :
    coordinateL2Norm (fun k => ∑ i, A k i * v i) ≤
      Real.sqrt (∑ k, ∑ i, A k i ^ 2) * coordinateL2Norm v := by
  have h : (∑ k, (∑ i, A k i * v i) ^ 2) ≤
      (∑ k, ∑ i, A k i ^ 2) * ∑ i, v i ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A k) v)
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) _)

theorem coordinateL2Norm_matrix_entry_bound (A : κ → ι → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hA : ∀ k i, |A k i| ≤ B) (v : ι → ℝ) :
    coordinateL2Norm (fun k => ∑ i, A k i * v i) ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) * (B + 1) * coordinateL2Norm v := by
  have hsum : (∑ k, ∑ i, A k i ^ 2) ≤
      (Fintype.card κ : ℝ) * Fintype.card ι * B ^ 2 := by
    calc
      (∑ k, ∑ i, A k i ^ 2) ≤ ∑ _k : κ, ∑ _i : ι, B ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro i _
        exact sq_le_sq.mpr ((hA k i).trans_eq (abs_of_nonneg hB).symm)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ (Fintype.card κ : ℝ) := Nat.cast_nonneg _
  have hdim : (Fintype.card κ : ℝ) * Fintype.card ι ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) ^ 2 := by nlinarith [sq_nonneg ((Fintype.card κ : ℝ) - Fintype.card ι)]
  have hsq : B ^ 2 ≤ (B + 1) ^ 2 := by nlinarith
  have hroot : Real.sqrt (∑ k, ∑ i, A k i ^ 2) ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) * (B + 1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hsum.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul hdim hsq (sq_nonneg _) (sq_nonneg _)
  exact (coordinateL2Norm_matrix_le A v).trans
    (mul_le_mul_of_nonneg_right hroot (coordinateL2Norm_nonneg v))

end Erdos3

end

section

namespace Erdos3

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [Fintype κ] in
theorem coordinateLinearMap_apply_sum (A : (ι → ℝ) →L[ℝ] (κ → ℝ)) (v : ι → ℝ) (k : κ) :
    A v k = ∑ i, A (Pi.single i 1) k * v i := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, LinearMap.sum_single_apply]
  calc
    A v k = A (∑ i, v i • Pi.single i (1 : ℝ)) k := congrArg (fun w => A w k) hv
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem coordinateLinearMap_L2_bound (A : (ι → ℝ) →L[ℝ] (κ → ℝ)) (B : ℝ)
    (hB : 0 ≤ B) (hA : ∀ k i, |A (Pi.single i 1) k| ≤ B) (v : ι → ℝ) :
    coordinateL2Norm (A v) ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) * (B + 1) * coordinateL2Norm v := by
  have heq : A v = fun k => ∑ i, A (Pi.single i 1) k * v i :=
    funext (coordinateLinearMap_apply_sum A v)
  rw [heq]
  exact coordinateL2Norm_matrix_entry_bound (fun k i => A (Pi.single i 1) k) B hB hA v

end Erdos3

end

section

namespace Erdos3

theorem abs_coordinate_le_coordinateL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ coordinateL2Norm v := by
  have hsq : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hsum : 0 ≤ ∑ j, (v j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (v j)
  have hroot := Real.sq_sqrt hsum
  have hnonneg := coordinateL2Norm_nonneg v
  unfold coordinateL2Norm at *
  nlinarith [sq_abs (v i), abs_nonneg (v i)]

theorem norm_le_coordinateL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ coordinateL2Norm v := by
  apply (pi_norm_le_iff_of_nonneg (coordinateL2Norm_nonneg v)).mpr
  intro i
  simpa only [Real.norm_eq_abs] using abs_coordinate_le_coordinateL2Norm v i

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module
open scoped ContDiff

variable {ι X E L : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LieRing L] [LieAlgebra ℝ L] {n : ℕ∞ω}

theorem lie_coordinate_formula_real (e : Basis ι ℝ L) (a b : L) (k : ι) :
    e.repr ⁅a, b⁆ k =
      ∑ i, ∑ j, e.repr a i * e.repr b j * e.repr ⁅e i, e j⁆ k := by
  classical
  conv_lhs => rw [← e.sum_repr a, ← e.sum_repr b]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem contDiff_lie_coordinates (e : Basis ι ℝ L) (f g : E → L)
    (hf : ∀ i, ContDiff ℝ n (fun x => e.repr (f x) i))
    (hg : ∀ i, ContDiff ℝ n (fun x => e.repr (g x) i)) (k : ι) :
    ContDiff ℝ n (fun x => e.repr ⁅f x, g x⁆ k) := by
  have heq : (fun x => e.repr ⁅f x, g x⁆ k) =
      (fun x => ∑ i, ∑ j, e.repr (f x) i * e.repr (g x) j * e.repr ⁅e i, e j⁆ k) :=
    funext (fun x => lie_coordinate_formula_real e (f x) (g x) k)
  rw [heq]
  exact ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
    ((hf i).mul (hg j)).mul contDiff_const))

variable [LieAlgebra ℚ L]

theorem contDiff_rightBracketList_coordinates (e : Basis ι ℝ L) (f : X → E → L)
    (hf : ∀ x i, ContDiff ℝ n (fun y => e.repr (f x y) i)) (xs : List X)
    (a : E → L) (ha : ∀ i, ContDiff ℝ n (fun y => e.repr (a y) i)) (k : ι) :
    ContDiff ℝ n (fun y => e.repr (rightBracketList (fun x => f x y) xs (a y)) k) := by
  induction xs generalizing a with
  | nil => exact ha k
  | cons x xs ih =>
    exact ih (fun y => ⁅a y, f x y⁆) (contDiff_lie_coordinates e a (f x) ha (hf x))

theorem contDiff_dynkinWord_coordinates (e : Basis ι ℝ L) (f : X → E → L)
    (hf : ∀ x i, ContDiff ℝ n (fun y => e.repr (f x y) i))
    (w : FreeSemigroup X) (k : ι) :
    ContDiff ℝ n (fun y => e.repr (dynkinWord (fun x => f x y) w) k) :=
  contDiff_rightBracketList_coordinates e f hf w.tail (f w.head) (hf w.head) k

variable [IsScalarTower ℚ ℝ L]

theorem contDiff_lieBCH_coordinates (e : Basis ι ℝ L) (s : ℕ) (f g : E → L)
    (hf : ∀ i, ContDiff ℝ n (fun x => e.repr (f x) i))
    (hg : ∀ i, ContDiff ℝ n (fun x => e.repr (g x) i)) (k : ι) :
    ContDiff ℝ n (fun x => e.repr (lieBCH s (f x) (g x)) k) := by
  change ContDiff ℝ n (fun x => e.coord k (lieBCH s (f x) (g x)))
  simp only [lieBCH_bracket_formula, map_sum, LinearMap.map_smul_of_tower,
    Algebra.smul_def, Basis.coord_apply]
  apply ContDiff.sum
  intro w _
  apply contDiff_const.mul
  exact contDiff_dynkinWord_coordinates e (fun i x => ![f x, g x] i)
    (by intro i k; fin_cases i; exact hf k; exact hg k) w k

theorem contDiff_coordinateBCH (e : Basis ι ℝ L) (s : ℕ) :
    ContDiff ℝ n (fun z : (ι → ℝ) × (ι → ℝ) =>
      e.equivFun (lieBCH s (e.equivFun.symm z.1) (e.equivFun.symm z.2))) := by
  apply contDiff_pi.mpr
  intro k
  apply contDiff_lieBCH_coordinates e s
  · intro i
    change ContDiff ℝ n (fun z : (ι → ℝ) × (ι → ℝ) =>
      e.equivFun (e.equivFun.symm z.1) i)
    simp only [LinearEquiv.apply_symm_apply]
    exact (contDiff_apply ℝ ℝ i).comp contDiff_fst
  · intro i
    change ContDiff ℝ n (fun z : (ι → ℝ) × (ι → ℝ) =>
      e.equivFun (e.equivFun.symm z.2) i)
    simp only [LinearEquiv.apply_symm_apply]
    exact (contDiff_apply ℝ ℝ i).comp contDiff_snd

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def transportedLieConstants (c : ι → ι → ι → ℚ)
    (P : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) (i j k : κ) : ℚ :=
  ∑ abc : ι × (ι × ι), P k abc.1 * c abc.2.1 abc.2.2 abc.1 * S abc.2.1 i * S abc.2.2 j

omit [Fintype κ] in
theorem transportedLieConstants_height (c : ι → ι → ι → ℚ)
    (P : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) {Hc HP HS : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) Hc)
    (hP : ∀ i j, RationalHeightLE (P i j) HP)
    (hS : ∀ i j, RationalHeightLE (S i j) HS) (i j k : κ) :
    RationalHeightLE (transportedLieConstants c P S i j k)
      ((Fintype.card ι ^ 3 + 1) * (HP * Hc * HS * HS) ^ (Fintype.card ι ^ 3)) := by
  classical
  have h := rationalHeightLE_sum
    (fun abc : ι × (ι × ι) => P k abc.1 * c abc.2.1 abc.2.2 abc.1 * S abc.2.1 i * S abc.2.2 j)
    (fun abc => (((hP k abc.1).mul (hc abc.2.1 abc.2.2 abc.1)).mul (hS abc.2.1 i)).mul (hS abc.2.2 j))
  simpa only [transportedLieConstants, Fintype.card_prod, pow_succ, pow_zero, one_mul, mul_assoc] using h

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

omit [Fintype κ] in
theorem transportedLieConstants_formula (e : Basis ι ℚ L) (P : Matrix κ ι ℚ)
    (S : Matrix ι κ ℚ) (a b : L) (i j k : κ)
    (ha : ∀ u, e.repr a u = S u i) (hb : ∀ u, e.repr b u = S u j) :
    (P *ᵥ e.repr ⁅a, b⁆) k = transportedLieConstants (lieStructureConstants e) P S i j k := by
  classical
  simp only [Matrix.mulVec, dotProduct, transportedLieConstants, lie_coordinate_formula,
    ha, hb, Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem basisMatrix_mulVec (b : Basis κ ℚ M) (e : Basis ι ℚ L) (φ : M →ₗ[ℚ] L)
    (x : κ → ℚ) :
    LinearMap.toMatrix b e φ *ᵥ x = e.equivFun (φ (b.equivFun.symm x)) := by
  have h := LinearMap.toMatrix_mulVec_repr b e φ (b.equivFun.symm x)
  simpa only [← b.equivFun_apply, LinearEquiv.apply_symm_apply, ← e.equivFun_apply] using h

omit [DecidableEq ι] in
theorem basisMatrix_injective (b : Basis κ ℚ M) (e : Basis ι ℚ L) (φ : M →ₗ[ℚ] L)
    (hφ : Function.Injective φ) : Function.Injective (LinearMap.toMatrix b e φ).mulVec := by
  intro x y hxy
  rw [basisMatrix_mulVec, basisMatrix_mulVec] at hxy
  exact b.equivFun.symm.injective (hφ (e.equivFun.injective hxy))

omit [DecidableEq ι] in

theorem lieStructureConstants_embedding (b : Basis κ ℚ M) (e : Basis ι ℚ L)
    (φ : M →ₗ⁅ℚ⁆ L) (P : Matrix κ ι ℚ)
    (hP : P * LinearMap.toMatrix b e φ.toLinearMap = 1) (i j k : κ) :
    lieStructureConstants b i j k = transportedLieConstants (lieStructureConstants e)
      P (LinearMap.toMatrix b e φ.toLinearMap) i j k := by
  have hretract (x : M) : P *ᵥ e.repr (φ x) = b.repr x := by
    change P *ᵥ e.repr (φ.toLinearMap x) = b.repr x
    rw [← LinearMap.toMatrix_mulVec_repr b e φ.toLinearMap x, Matrix.mulVec_mulVec,
      hP, Matrix.one_mulVec]
  rw [lieStructureConstants, ← congrFun (hretract ⁅b i, b j⁆) k, LieHom.map_lie]
  apply transportedLieConstants_formula
  · intro u
    exact (LinearMap.toMatrix_apply b e φ.toLinearMap u i).symm
  · intro u
    exact (LinearMap.toMatrix_apply b e φ.toLinearMap u j).symm

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

def rationalLieStructureHeight (d H : ℕ) : ℕ :=
  (d ^ 3 + 1) * (H ^ 4) ^ (d ^ 3)

theorem rationalLieStructureHeight_le_exp (d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (a : ℕ) (hH : (H : ℝ) ≤ Real.exp ((p + 2) ^ a)) :
    (rationalLieStructureHeight d H : ℝ) ≤ Real.exp ((p + 2) ^ (a + 6)) := by
  have hterm : ((H ^ 4 : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (a + 2)) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (Real.exp ((p + 2) ^ a)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH 4
      _ = Real.exp (4 * (p + 2) ^ a) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [pow_add]
        have hsq : (4 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (p + 2) ^ a)
  have hcard : ((d ^ 3 : ℕ) : ℝ) ≤ (p + 2) ^ 3 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg d) (hd.trans (by linarith)) _
  exact rational_sum_cost_le_exp (d ^ 3) (H ^ 4) hp (a + 2) 3 hterm hcard

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem transportedLieConstants_height_uniform (c : ι → ι → ι → ℚ)
    (P : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (hP : ∀ i j, RationalHeightLE (P i j) H)
    (hS : ∀ i j, RationalHeightLE (S i j) H) (i j k : κ) :
    RationalHeightLE (transportedLieConstants c P S i j k) (rationalLieStructureHeight (Fintype.card ι) H) := by
  have h := transportedLieConstants_height c P S hc hP hS i j k
  simpa only [rationalLieStructureHeight, pow_succ, pow_zero, one_mul] using h

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [DecidableEq ι] [DecidableEq κ]

theorem exists_bounded_lie_embedding_retraction (b : Basis κ ℚ M) (e : Basis ι ℚ L)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ) {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hB : ∀ i j, RationalHeightLE (LinearMap.toMatrix b e φ.toLinearMap i j) H) :
    ∃ P : Matrix κ ι ℚ, P * LinearMap.toMatrix b e φ.toLinearMap = 1 ∧
      (∀ i j, RationalHeightLE (P i j) (rationalSolveHeight (Fintype.card κ) H)) ∧
      ∀ i j k, RationalHeightLE (lieStructureConstants b i j k)
        (rationalLieStructureHeight (Fintype.card ι) (max H (rationalSolveHeight (Fintype.card κ) H))) := by
  have hli := Matrix.mulVec_injective_iff.mp (basisMatrix_injective b e φ.toLinearMap hφ)
  obtain ⟨P, hP, hPH⟩ := exists_bounded_rational_left_inverse (LinearMap.toMatrix b e φ.toLinearMap) hli hH hB
  refine ⟨P, hP, hPH, ?_⟩
  intro i j k
  rw [lieStructureConstants_embedding b e φ P hP]
  exact transportedLieConstants_height_uniform _ _ _
    (fun u v w => (hc u v w).mono (le_max_left _ _))
    (fun u v => (hPH u v).mono (le_max_right _ _))
    (fun u v => (hB u v).mono (le_max_left _ _)) i j k

theorem rationalLieStructureHeight_inverse_budget (d r H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hr : (r : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (rationalLieStructureHeight d (max H (rationalSolveHeight r H)) : ℝ) ≤
      Real.exp ((p + 2) ^ 11) := by
  apply rationalLieStructureHeight_le_exp d _ hp hd 5
  rw [Nat.cast_max]
  apply max_le
  · exact hH.trans (Real.exp_le_exp.mpr (le_power_budget hp (by decide : 1 ≤ 5)))
  · exact rationalSolveHeight_le_budget r H hp hr hH

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
namespace NilpotentLieBCHGroup
variable {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def quotientHom (I : LieIdeal ℚ L) :
    NilpotentLieBCHGroup L s hnil →*
      NilpotentLieBCHGroup (L ⧸ I) s (lie_quotient_lowerCentralSeries_eq_bot hnil I) :=
  map (lieQuotientMap I)

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

include hnil

theorem lieBCH_sub_add_mem (I : LieIdeal ℚ L) (a b : L) (hab : ⁅a, b⁆ ∈ I) :
    lieBCH s a b - (a + b) ∈ I := by
  apply (lieQuotientMap_eq_zero I _).mp
  have hbracket : ⁅lieQuotientMap I a, lieQuotientMap I b⁆ = 0 := by
    rw [← LieHom.map_lie]
    exact (lieQuotientMap_eq_zero I _).mpr hab
  rw [map_sub, map_add, map_lieBCH,
    lieBCH_eq_add_of_lie_eq_zero (lie_quotient_lowerCentralSeries_eq_bot hnil I) hbracket, sub_self]

namespace NilpotentLieBCHGroup

theorem additive_remainder_mem (I : LieIdeal ℚ L) (r w : L) (hrw : ⁅r, w⁆ ∈ I) :
    (((⟨r⟩ : NilpotentLieBCHGroup L s hnil)⁻¹ * ⟨r + w⟩ * (⟨w⟩ : NilpotentLieBCHGroup L s hnil)⁻¹).coord) ∈ I := by
  have hsum : quotientHom I (⟨r + w⟩ : NilpotentLieBCHGroup L s hnil) =
      quotientHom I (⟨r⟩ : NilpotentLieBCHGroup L s hnil) * quotientHom I (⟨w⟩ : NilpotentLieBCHGroup L s hnil) := by
    apply ext
    change lieQuotientMap I (r + w) = lieBCH s (lieQuotientMap I r) (lieQuotientMap I w)
    rw [map_add]
    apply (lieBCH_eq_add_of_lie_eq_zero (lie_quotient_lowerCentralSeries_eq_bot hnil I) ?_).symm
    rw [← LieHom.map_lie]
    exact (lieQuotientMap_eq_zero I _).mpr hrw
  apply (lieQuotientMap_eq_zero I _).mp
  have h : quotientHom I
      ((⟨r⟩ : NilpotentLieBCHGroup L s hnil)⁻¹ * ⟨r + w⟩ * (⟨w⟩ : NilpotentLieBCHGroup L s hnil)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, hsum]
    simp only [inv_mul_cancel_left, mul_inv_cancel]
  exact congrArg coord h

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem coord_pow (g : NilpotentLieBCHGroup L s hnil) (n : ℕ) :
    (g ^ n).coord = n • g.coord := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coord_mul, ih,
      lieBCH_eq_add_of_lie_eq_zero hnil (by simp [nsmul_lie]), succ_nsmul]

theorem coord_zpow (g : NilpotentLieBCHGroup L s hnil) (n : ℤ) :
    (g ^ n).coord = n • g.coord := by
  cases n with
  | ofNat n =>
    change (g ^ (n : ℤ)).coord = (n : ℤ) • g.coord
    simpa only [zpow_natCast, natCast_zsmul] using coord_pow g n
  | negSucc n =>
    simp only [zpow_negSucc, coord_inv, coord_pow, negSucc_zsmul]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3
variable (L : Type*) [LieRing L] [LieAlgebra ℚ L]

structure NilpotentLieFiltration (s : ℕ) where
  layer : ℕ → Submodule ℚ L
  antitone : Antitone layer
  one_eq_top : layer 1 = ⊤
  lie_mem : ∀ {i j : ℕ} {a b : L}, a ∈ layer i → b ∈ layer j → ⁅a, b⁆ ∈ layer (i + j)
  terminal : layer (s + 1) = ⊥

namespace NilpotentLieFiltration
variable {L} {s : ℕ} (F : NilpotentLieFiltration L s)
include F

def layerIdeal (i : ℕ) : LieIdeal ℚ L :=
  { F.layer i with
    lie_mem := by
      intro x y hy
      have hx : x ∈ F.layer 1 := by simp [F.one_eq_top]
      exact F.antitone (Nat.le_add_left i 1) (F.lie_mem hx hy) }

theorem lowerCentralSeries_le (n : ℕ) :
    LieModule.lowerCentralSeries ℚ L L n ≤ F.layerIdeal (n + 1) := by
  induction n with
  | zero =>
    intro a _
    change a ∈ F.layer 1
    simp [F.one_eq_top]
  | succ n ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro a _ b hb
    have ha : a ∈ F.layer 1 := by simp [F.one_eq_top]
    have h := F.lie_mem ha (ih hb)
    change ⁅a, b⁆ ∈ F.layer (n + 1 + 1)
    simpa only [Nat.add_comm 1 (n + 1)] using h

theorem lowerCentralSeries_eq_bot : LieModule.lowerCentralSeries ℚ L L s = ⊥ := by
  apply bot_unique
  intro a ha
  have h := F.lowerCentralSeries_le s ha
  change a ∈ F.layer (s + 1) at h
  change a = 0
  simpa only [F.terminal, Submodule.mem_bot] using h

abbrev Group := NilpotentLieBCHGroup L s F.lowerCentralSeries_eq_bot

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

def bchSubgroupCoordinates (e : Basis ι ℚ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) :
    Set (ι → ℚ) := {x | (⟨e.equivFun.symm x⟩ : NilpotentLieBCHGroup L s hL) ∈ Γ}

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in

theorem bchSubgroupCoordinates_comap (b : Basis κ ℚ M) (e : Basis ι ℚ L)
    (φ : M →ₗ⁅ℚ⁆ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) :
    bchSubgroupCoordinates b (Γ.comap (NilpotentLieBCHGroup.map (hnil := hM) φ)) =
      (LinearMap.toMatrix b e φ.toLinearMap).mulVec ⁻¹' bchSubgroupCoordinates e Γ := by
  ext x
  change ((⟨φ (b.equivFun.symm x)⟩ : NilpotentLieBCHGroup L s hL) ∈ Γ) ↔
    ((⟨e.equivFun.symm (LinearMap.toMatrix b e φ.toLinearMap *ᵥ x)⟩ :
      NilpotentLieBCHGroup L s hL) ∈ Γ)
  rw [basisMatrix_mulVec, LinearEquiv.symm_apply_apply]
  rfl

theorem exists_bchSubgroup_comap_grid_exp_bound (b : Basis κ ℚ M) (e : Basis ι ℚ L)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Function.Injective φ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) {H l : ℕ} (hHpos : 1 ≤ H) (hlpos : 0 < l)
    (hB : ∀ i j, RationalHeightLE (LinearMap.toMatrix b e φ.toLinearMap i j) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hr : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b
        (Γ.comap (NilpotentLieBCHGroup.map (hnil := hM) φ)) ∧
      bchSubgroupCoordinates b (Γ.comap (NilpotentLieBCHGroup.map (hnil := hM) φ)) ⊆ denominatorGrid N := by
  rw [bchSubgroupCoordinates_comap b e φ Γ]
  exact exists_preimage_grid_exp_bound (LinearMap.toMatrix b e φ.toLinearMap)
    (Matrix.mulVec_injective_iff.mp (basisMatrix_injective b e φ.toLinearMap hφ))
    hHpos hlpos hB _ hinner houter hp hd hr hH hl

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped ContDiff NNReal

theorem exists_smooth_scalar_cutoff :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, |x| ≤ 1 / 2 → χ x = 1) ∧
      (∀ x, 3 / 4 ≤ |x| → χ x = 0) ∧ LipschitzWith A χ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hsmooth : ContDiff ℝ 1 f := f.contDiff
  obtain ⟨A, hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport f.hasCompactSupport hsmooth one_ne_zero
  refine ⟨A + 1, by simp, f, f.contDiff, fun x => ⟨f.nonneg, f.le_one⟩, ?_, ?_, ?_⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hx
  · intro x hx
    apply f.zero_of_le_dist
    simpa only [Real.dist_eq, sub_zero] using hx
  · exact hA.weaken (by simp)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Set
open scoped NNReal

noncomputable def chartCutoff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ e.target then ψ (e.symm x) else 0

theorem chartCutoff_apply {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) {v : E} (hv : v ∈ e.source) :
    chartCutoff e ψ (e v) = ψ v := by
  simp only [chartCutoff, if_pos (e.map_source hv), e.left_inv hv]

theorem chartCutoff_range {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) (hψ : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) (x : X) :
    0 ≤ chartCutoff e ψ x ∧ chartCutoff e ψ x ≤ 1 := by
  classical
  by_cases hx : x ∈ e.target
  · simpa only [chartCutoff, if_pos hx] using hψ (e.symm x)
  · simp only [chartCutoff, if_neg hx, le_refl, zero_le_one, and_self]

theorem tsupport_chartCutoff_subset {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) {S : Set E}
    (hS : IsCompact S) (hsource : S ⊆ e.source) (hsupport : Function.support ψ ⊆ S) :
    tsupport (chartCutoff e ψ) ⊆ e '' S := by
  classical
  apply closure_minimal ?_ (hS.image_of_continuousOn (e.continuousOn.mono hsource)).isClosed
  intro x hx
  have hxt : x ∈ e.target := by
    by_contra h
    exact hx (by simp only [chartCutoff, if_neg h])
  refine ⟨e.symm x, hsupport ?_, e.right_inv hxt⟩
  simpa only [Function.mem_support, chartCutoff, if_pos hxt] using hx

theorem hasCompactSupport_chartCutoff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) {S : Set E}
    (hS : IsCompact S) (hsource : S ⊆ e.source) (hsupport : Function.support ψ ⊆ S) :
    HasCompactSupport (chartCutoff e ψ) :=
  (hS.image_of_continuousOn (e.continuousOn.mono hsource)).of_isClosed_subset
    isClosed_closure (tsupport_chartCutoff_subset e ψ hS hsource hsupport)

theorem lipschitz_chartCutoff {E X : Type*} [MetricSpace E] [MetricSpace X]
    (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) (A K δ : ℝ≥0) (hδ : 0 < δ)
    (hψ : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) (hLip : LipschitzWith A ψ)
    (hInv : LipschitzOnWith K e.symm e.target)
    (hgap : ∀ x ∈ e.target, ψ (e.symm x) ≠ 0 → ∀ y ∉ e.target, (δ : ℝ) ≤ dist x y) :
    LipschitzWith (A * K + 1 / δ) (chartCutoff e ψ) := by
  classical
  have hδ' : (0 : ℝ) < δ := hδ
  have hcross (x) (hx : x ∈ e.target) (y) (hy : y ∉ e.target) :
      dist (ψ (e.symm x)) 0 ≤ ((A * K + 1 / δ : ℝ≥0) : ℝ) * dist x y := by
    by_cases hz : ψ (e.symm x) = 0
    · rw [hz, dist_self]
      positivity
    · have hd := hgap x hx hz y hy
      calc
        _ = ψ (e.symm x) := by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψ _).1]
        _ ≤ 1 := (hψ _).2
        _ ≤ (1 / (δ : ℝ)) * dist x y := by
          have hd' := (div_le_div_iff_of_pos_right hδ').mpr hd
          simpa only [div_self (ne_of_gt hδ'), one_div_mul_eq_div] using hd'
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right ?_ dist_nonneg
          simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one]
          exact le_add_of_nonneg_left (mul_nonneg A.coe_nonneg K.coe_nonneg)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ e.target <;> by_cases hy : y ∈ e.target
  · simp only [chartCutoff, if_pos hx, if_pos hy]
    calc
      _ ≤ (A : ℝ) * dist (e.symm x) (e.symm y) := hLip.dist_le_mul _ _
      _ ≤ (A : ℝ) * ((K : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hInv.dist_le_mul x hx y hy) A.coe_nonneg
      _ ≤ _ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one]
        nlinarith [mul_nonneg (one_div_nonneg.mpr δ.coe_nonneg) (dist_nonneg (x := x) (y := y))]
  · simpa only [chartCutoff, if_pos hx, if_neg hy] using hcross x hx y hy
  · simpa only [chartCutoff, if_neg hx, if_pos hy, dist_comm] using hcross y hy x hx
  · simp only [chartCutoff, if_neg hx, if_neg hy, dist_self]
    positivity

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal ContDiff

noncomputable def coordinateBoxCutoff {ι : Type*} [Fintype ι]
    (χ : ℝ → ℝ) (r : ℝ) (v : ι → ℝ) : ℝ := ∏ i, χ (v i / r)

theorem coordinateBoxCutoff_range {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (r : ℝ) (v : ι → ℝ) :
    0 ≤ coordinateBoxCutoff χ r v ∧ coordinateBoxCutoff χ r v ≤ 1 := by
  exact ⟨Finset.prod_nonneg (fun i _ => (hχ _).1),
    Finset.prod_le_one (fun index _ => (hχ _).1) (fun index _ => (hχ _).2)⟩

theorem coordinateBoxCutoff_eq_one {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ∀ x, |x| ≤ 1 / 2 → χ x = 1) {r : ℝ} (hr : 0 < r)
    (v : ι → ℝ) (hv : ∀ i, |v i| ≤ r / 2) : coordinateBoxCutoff χ r v = 1 := by
  apply Finset.prod_eq_one
  intro i _
  apply hχ
  rw [abs_div, abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  linarith [hv i]

theorem coordinateBoxCutoff_eq_zero {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ∀ x, 3 / 4 ≤ |x| → χ x = 0) {r : ℝ} (hr : 0 < r)
    (v : ι → ℝ) (hv : ∃ i, 3 * r / 4 ≤ |v i|) : coordinateBoxCutoff χ r v = 0 := by
  classical
  obtain ⟨i, hi⟩ := hv
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply hχ
  rw [abs_div, abs_of_pos hr]
  apply (le_div_iff₀ hr).mpr
  linarith

theorem contDiff_coordinateBoxCutoff {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (r : ℝ) : ContDiff ℝ ∞ (coordinateBoxCutoff (ι := ι) χ r) := by
  unfold coordinateBoxCutoff
  apply contDiff_prod
  intro i _
  exact hχ.comp ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.div_const r)

theorem hasCompactSupport_coordinateBoxCutoff {ι : Type*} [Fintype ι] (χ : ℝ → ℝ)
    (hχ : ∀ x, 3 / 4 ≤ |x| → χ x = 0) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (coordinateBoxCutoff (ι := ι) χ r) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ι → ℝ) (3 * r / 4))
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3 * r / 4)).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_contra! hi
  exact hv (coordinateBoxCutoff_eq_zero χ hχ hr v ⟨i, hi.le⟩)

theorem lipschitz_coordinateBoxCutoff {ι : Type*} [Fintype ι] (χ : ℝ → ℝ) (A r : ℝ≥0)
    (hr : 0 < r) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hLip : LipschitzWith A χ) :
    LipschitzWith (Fintype.card ι * A / r) (coordinateBoxCutoff (ι := ι) χ r) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  have hr' : (0 : ℝ) < r := hr
  have hcoord (i) : |v i - w i| ≤ dist v w := by
    simpa only [Real.dist_eq] using dist_le_pi_dist v w i
  have hd (i) : |χ (v i / r) - χ (w i / r)| ≤ ((A : ℝ) / r) * dist v w := by
    have h := hLip.dist_le_mul (v i / r) (w i / r)
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr'] at h
    apply h.trans
    calc
      (A : ℝ) * (|v i - w i| / r) = ((A : ℝ) / r) * |v i - w i| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcoord i) (by positivity)
  have hprod := abs_finset_prod_sub_prod_le Finset.univ (fun i => χ (v i / r))
    (fun i => χ (w i / r)) (B := 1) (δ := ((A : ℝ) / r) * dist v w) le_rfl (by positivity)
    (fun i _ => by rw [abs_of_nonneg (hχ _).1]; exact (hχ _).2)
    (fun i _ => by rw [abs_of_nonneg (hχ _).1]; exact (hχ _).2) (fun i _ => hd i)
  rw [Real.dist_eq]
  apply hprod.trans_eq
  simp only [Finset.card_univ, one_pow, mul_one, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
  ring

theorem exists_smooth_box_cutoffs :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ {ι : Type*} [Fintype ι] (r : ℝ≥0), 0 < r →
      ∃ ψ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) ∧
        (∀ v, (∀ i, |v i| ≤ (r : ℝ) / 2) → ψ v = 1) ∧
        (∀ v, (∃ i, 3 * (r : ℝ) / 4 ≤ |v i|) → ψ v = 0) ∧
        LipschitzWith (Fintype.card ι * A / r) ψ := by
  obtain ⟨A, hA, χ, hsmooth, hχ, hone, hzero, hLip⟩ := exists_smooth_scalar_cutoff
  refine ⟨A, hA, ?_⟩
  intro ι _ r hr
  exact ⟨coordinateBoxCutoff χ r, contDiff_coordinateBoxCutoff χ hsmooth r,
    hasCompactSupport_coordinateBoxCutoff χ hzero hr,
    coordinateBoxCutoff_range χ hχ r, coordinateBoxCutoff_eq_one χ hone hr,
    coordinateBoxCutoff_eq_zero χ hzero hr, lipschitz_coordinateBoxCutoff χ A r hr hχ hLip⟩

end Erdos3

end

section

namespace Erdos3

open Set

theorem support_subset_box_of_cutoff {ι : Type*} [Fintype ι] (ψ : (ι → ℝ) → ℝ)
    {r : ℝ} (hr : 0 < r) (hzero : ∀ v, (∃ i, 3 * r / 4 ≤ |v i|) → ψ v = 0) :
    Function.support ψ ⊆ Metric.closedBall 0 (3 * r / 4) := by
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 3 * r / 4)).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_contra! hi
  exact hv (hzero v ⟨i, hi.le⟩)

theorem closedBox_subset_chart_source {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (φ : OpenPartialHomeomorph (ι → ℝ) X) {r : ℝ} (hr : 0 < r)
    (hsource : φ.source = {v | ∀ i, |v i| < r}) :
    Metric.closedBall 0 (3 * r / 4) ⊆ φ.source := by
  intro v hv
  rw [hsource]
  intro i
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hi := (norm_le_pi_norm v i).trans hv
  rw [Real.norm_eq_abs] at hi
  linarith

theorem boxChartCutoff_support {ι X : Type*} [Fintype ι] [TopologicalSpace X] [T2Space X]
    (φ : OpenPartialHomeomorph (ι → ℝ) X) (ψ : (ι → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (hsource : φ.source = {v | ∀ i, |v i| < r})
    (hzero : ∀ v, (∃ i, 3 * r / 4 ≤ |v i|) → ψ v = 0) :
    HasCompactSupport (chartCutoff φ ψ) ∧ tsupport (chartCutoff φ ψ) ⊆ φ.target := by
  have hS := closedBox_subset_chart_source φ hr hsource
  have hsupport := support_subset_box_of_cutoff ψ hr hzero
  refine ⟨hasCompactSupport_chartCutoff φ ψ (isCompact_closedBall _ _) hS hsupport, ?_⟩
  intro x hx
  obtain ⟨v, hv, rfl⟩ := tsupport_chartCutoff_subset φ ψ (isCompact_closedBall _ _) hS hsupport hx
  exact φ.map_source (hS hv)

theorem boxChartCutoff_eq_one {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (φ : OpenPartialHomeomorph (ι → ℝ) X) (ψ : (ι → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (hsource : φ.source = {v | ∀ i, |v i| < r})
    (hone : ∀ v, (∀ i, |v i| ≤ r / 2) → ψ v = 1) (v : ι → ℝ)
    (hv : ∀ i, |v i| ≤ r / 2) : chartCutoff φ ψ (φ v) = 1 := by
  rw [chartCutoff_apply φ ψ (by rw [hsource]; intro i; linarith [hv i])]
  exact hone v hv

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ R S V : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]

noncomputable def eval₂ (x : σ → S) : VectorPolynomial σ R V →ₗ[R] V :=
  TensorProduct.lift ((Algebra.lsmul R R V).toLinearMap.comp (MvPolynomial.aeval x).toLinearMap)

@[simp] theorem eval₂_tmul (x : σ → S) (p : MvPolynomial σ R) (v : V) :
    eval₂ x (p ⊗ₜ[R] v) = MvPolynomial.aeval x p • v := rfl

@[simp] theorem eval₂_monomial (x : σ → S) (α : σ →₀ ℕ) (v : V) :
    eval₂ x (monomial (R := R) α v) = (α.prod fun i n => x i ^ n) • v := by
  simp [monomial, MvPolynomial.aeval_monomial]

theorem eval₂_algebraMap (x : σ → R) (p : VectorPolynomial σ R V) :
    eval₂ (fun i => algebraMap R S (x i)) p = eval x p := by
  have heval (q : MvPolynomial σ R) :
      MvPolynomial.aeval (fun i => algebraMap R S (x i)) q =
        algebraMap R S (MvPolynomial.aeval x q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul q v => simp only [eval₂_tmul, eval_tmul, heval, IsScalarTower.algebraMap_smul]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem coordinate_eval₂ (f : V →ₗ[S] S) (x : σ → S) (p : VectorPolynomial σ R V) :
    f (eval₂ x p) = MvPolynomial.eval x (coordinate f.toAddMonoidHom p) := by
  classical
  rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, coordinate_sum, coordinate_monomial,
    eval₂_monomial, MvPolynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
  rfl

end Erdos3.VectorPolynomial

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

@[simp] theorem lie_monomial (α β : σ →₀ ℕ) (a b : L) :
    ⁅monomial (R := R) α a, monomial (R := R) β b⁆ = monomial (R := R) (α + β) ⁅a, b⁆ := by
  simp only [monomial, LieAlgebra.ExtendScalars.bracket_tmul,
    MvPolynomial.monomial_mul, one_mul]

noncomputable def evalLie (x : σ → R) : VectorPolynomial σ R L →ₗ⁅R⁆ L where
  toLinearMap := eval x
  map_lie' {p q} := by
    change eval x ⁅p, q⁆ = ⁅eval x p, eval x q⁆
    induction p using TensorProduct.inductionOn with
    | tmul a v =>
      induction q using TensorProduct.inductionOn with
      | tmul b w =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, eval_tmul, map_mul,
          smul_lie, lie_smul, smul_smul, mul_comm]
      | add p q hp hq => rw [LieRing.lie_add, map_add, hp, hq, map_add, LieRing.lie_add]
    | add p q hp hq => rw [LieRing.add_lie, map_add, hp, hq, map_add, LieRing.add_lie]

section Rational

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem lowerCentralSeries_eq_bot {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    LieModule.lowerCentralSeries ℚ (VectorPolynomial σ ℚ L) (VectorPolynomial σ ℚ L) s = ⊥ := by
  have hpoly : LieModule.lowerCentralSeries (MvPolynomial σ ℚ)
      (VectorPolynomial σ ℚ L) (VectorPolynomial σ ℚ L) s = ⊥ := by
    rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, hnil, LieSubmodule.baseChange_bot]
  apply SetLike.coe_injective
  change (LieModule.lowerCentralSeries ℚ (VectorPolynomial σ ℚ L)
    (VectorPolynomial σ ℚ L) s : Set (VectorPolynomial σ ℚ L)) = {0}
  rw [LieModule.coe_lowerCentralSeries_eq_int,
    ← LieModule.coe_lowerCentralSeries_eq_int (MvPolynomial σ ℚ)
      (VectorPolynomial σ ℚ L) (VectorPolynomial σ ℚ L) s, hpoly]
  rfl

end Rational
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ R S L : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [LieRing L] [LieAlgebra R L] [LieAlgebra S L] [IsScalarTower R S L]

noncomputable def eval₂Lie (x : σ → S) : VectorPolynomial σ R L →ₗ⁅R⁆ L where
  toLinearMap := eval₂ x
  map_lie' {p q} := by
    change eval₂ x ⁅p, q⁆ = ⁅eval₂ x p, eval₂ x q⁆
    induction p using TensorProduct.inductionOn with
    | tmul a v =>
      induction q using TensorProduct.inductionOn with
      | tmul b w =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, eval₂_tmul, map_mul,
          smul_lie, lie_smul, smul_smul, mul_comm]
      | add p q hp hq => rw [LieRing.lie_add, map_add, hp, hq, map_add, LieRing.lie_add]
    | add p q hp hq => rw [LieRing.add_lie, map_add, hp, hq, map_add, LieRing.add_lie]

end Erdos3.VectorPolynomial

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def rationalLieInclusion : L →ₗ⁅ℚ⁆ (ℝ ⊗[ℚ] L) where
  toLinearMap := TensorProduct.mk ℚ ℝ L 1
  map_lie' {x y} := by simp [LieAlgebra.ExtendScalars.bracket_tmul]

@[simp]
theorem rationalLieInclusion_apply (x : L) : rationalLieInclusion x = (1 : ℝ) ⊗ₜ[ℚ] x := rfl

theorem rationalLieInclusion_coordinates (e : Basis ι ℚ L) (x : L) (i : ι) :
    (e.baseChange ℝ).repr (rationalLieInclusion x) i = (e.repr x i : ℝ) := by
  simp [Basis.baseChange_repr_tmul, Algebra.smul_def]

theorem realLieBasis_structure (e : Basis ι ℚ L) (i j k : ι) :
    (e.baseChange ℝ).repr ⁅e.baseChange ℝ i, e.baseChange ℝ j⁆ k =
      (lieStructureConstants e i j k : ℝ) := by
  simp [Basis.baseChange_apply, LieAlgebra.ExtendScalars.bracket_tmul,
    Basis.baseChange_repr_tmul, Algebra.smul_def, lieStructureConstants]

theorem realification_lowerCentralSeries_eq_bot {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) :
    LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s = ⊥ := by
  have hreal : LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s = ⊥ := by
    rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, hnil, LieSubmodule.baseChange_bot]
  apply SetLike.coe_injective
  change (LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s : Set (ℝ ⊗[ℚ] L)) = {0}
  rw [LieModule.coe_lowerCentralSeries_eq_int,
    ← LieModule.coe_lowerCentralSeries_eq_int ℝ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s, hreal]
  rfl

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def realificationHom :
    NilpotentLieBCHGroup L s hnil →*
      NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) :=
  map rationalLieInclusion

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def realLayer (i : ℕ) : LieIdeal ℝ (ℝ ⊗[ℚ] L) := (F.layerIdeal i).baseChange ℝ

theorem realLayer_antitone : Antitone F.realLayer := by
  intro i j hij
  exact Submodule.baseChange_mono ℝ (F.antitone hij)

theorem realLayer_one : F.realLayer 1 = ⊤ := by
  have h : F.layerIdeal 1 = ⊤ := by
    ext a
    change a ∈ F.layer 1 ↔ a ∈ (⊤ : Submodule ℚ L)
    rw [F.one_eq_top]
  simp only [realLayer, h, LieSubmodule.baseChange_top]

theorem realLayer_terminal : F.realLayer (s + 1) = ⊥ := by
  have h : F.layerIdeal (s + 1) = ⊥ := by
    ext a
    change a ∈ F.layer (s + 1) ↔ a ∈ (⊥ : Submodule ℚ L)
    rw [F.terminal]
  simp only [realLayer, h, LieSubmodule.baseChange_bot]

theorem lie_realLayer_le (i j : ℕ) : ⁅F.realLayer i, F.realLayer j⁆ ≤ F.realLayer (i + j) := by
  have h : ⁅F.layerIdeal i, F.layerIdeal j⁆ ≤ F.layerIdeal (i + j) := by
    rw [LieSubmodule.lie_le_iff]
    exact fun a ha b hb => F.lie_mem ha hb
  rw [realLayer, realLayer, ← LieSubmodule.lie_baseChange]
  exact Submodule.baseChange_mono ℝ h

theorem realLayer_lie_mem {i j : ℕ} {a b : ℝ ⊗[ℚ] L}
    (ha : a ∈ F.realLayer i) (hb : b ∈ F.realLayer j) : ⁅a, b⁆ ∈ F.realLayer (i + j) :=
  F.lie_realLayer_le i j (LieSubmodule.lie_mem_lie ha hb)

noncomputable def realification : NilpotentLieFiltration (ℝ ⊗[ℚ] L) s where
  layer i := (F.realLayer i).toSubmodule.restrictScalars ℚ
  antitone := F.realLayer_antitone
  one_eq_top := by rw [F.realLayer_one]; rfl
  lie_mem := F.realLayer_lie_mem
  terminal := by rw [F.realLayer_terminal]; rfl

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem real_span_rational_family (P : Submodule ℚ L) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = P) :
    Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (v j))) = P.baseChange ℝ := by
  rw [← hspan, Submodule.baseChange_span, ← Set.range_comp]
  rfl

theorem realification_layer_eq_span (n : ℕ) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = (LieModule.lowerCentralSeries ℚ L L n).toSubmodule) :
    (LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n : Set (ℝ ⊗[ℚ] L)) =
      (Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (v j))) : Set (ℝ ⊗[ℚ] L)) := by
  calc
    _ = (LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n : Set (ℝ ⊗[ℚ] L)) := by
      rw [LieModule.coe_lowerCentralSeries_eq_int ℚ,
        LieModule.coe_lowerCentralSeries_eq_int ℝ]
    _ = ((LieModule.lowerCentralSeries ℚ L L n).baseChange ℝ : Set (ℝ ⊗[ℚ] L)) := by
      rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange]
    _ = ((LieModule.lowerCentralSeries ℚ L L n).toSubmodule.baseChange ℝ : Set (ℝ ⊗[ℚ] L)) := rfl
    _ = _ := congrArg (fun P : Submodule ℝ (ℝ ⊗[ℚ] L) => (P : Set (ℝ ⊗[ℚ] L)))
      (real_span_rational_family _ v hspan).symm

theorem rationalLieInclusion_integer_combination [Fintype κ] (v : κ → L) (z : κ → ℤ) (m : ℕ) :
    rationalLieInclusion (∑ j, ((z j : ℚ) * (m : ℚ)) • v j) =
      ∑ j, ((z j : ℝ) * (m : ℝ)) • rationalLieInclusion (v j) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  rw [← algebraMap_smul ℝ ((z j : ℚ) * (m : ℚ))]
  simp only [map_mul, map_intCast, map_natCast]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥} [TopologicalSpace L]

instance : TopologicalSpace (NilpotentLieBCHGroup L s hnil) :=
  TopologicalSpace.induced coord inferInstance

theorem continuous_coord : Continuous (coord : NilpotentLieBCHGroup L s hnil → L) :=
  continuous_induced_dom

theorem continuous_mk : Continuous (fun x : L => (⟨x⟩ : NilpotentLieBCHGroup L s hnil)) :=
  continuous_induced_rng.mpr continuous_id

def coordHomeomorph : NilpotentLieBCHGroup L s hnil ≃ₜ L where
  toFun := coord
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_coord
  continuous_invFun := continuous_mk

instance [ContractibleSpace L] : ContractibleSpace (NilpotentLieBCHGroup L s hnil) :=
  (coordHomeomorph (hnil := hnil)).contractibleSpace

theorem isTopologicalGroup_of_continuous_lie [IsTopologicalAddGroup L] [ContinuousConstSMul ℚ L]
    (hlie : Continuous (fun z : L × L => ⁅z.1, z.2⁆)) :
    IsTopologicalGroup (NilpotentLieBCHGroup L s hnil) where
  continuous_mul := by
    change Continuous (fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
      (⟨lieBCH s z.1.coord z.2.coord⟩ : NilpotentLieBCHGroup L s hnil))
    have hcoords : Continuous
        (fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
          (z.1.coord, z.2.coord)) :=
      (continuous_coord.comp continuous_fst).prodMk (continuous_coord.comp continuous_snd)
    have hbch : Continuous
        (fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
          lieBCH s z.1.coord z.2.coord) :=
      Continuous.comp
        (g := fun z : L × L => lieBCH s z.1 z.2)
        (f := fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
          (z.1.coord, z.2.coord))
        (continuous_lieBCH (L := L) hlie s) hcoords
    exact (continuous_mk (hnil := hnil)).comp hbch
  continuous_inv := by
    change Continuous (fun z : NilpotentLieBCHGroup L s hnil =>
      (⟨-z.coord⟩ : NilpotentLieBCHGroup L s hnil))
    exact (continuous_mk (hnil := hnil)).comp (continuous_coord (hnil := hnil)).neg

section Real

variable [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]

instance : IsTopologicalGroup (NilpotentLieBCHGroup L s hnil) := by
  let : ContinuousConstSMul ℚ L := ⟨fun q => by
    simpa only [algebraMap_smul] using
      (continuous_const_smul (algebraMap ℚ ℝ q) : Continuous (fun x : L => algebraMap ℚ ℝ q • x))⟩
  exact isTopologicalGroup_of_continuous_lie continuous_lie_finiteDimensional

end Real

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Topology

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def basisHomeomorph (e : Basis ι ℝ L) :
    NilpotentLieBCHGroup L s hnil ≃ₜ (ι → ℝ) :=
  (coordHomeomorph (hnil := hnil)).trans e.equivFunL.toHomeomorph

@[simp]
theorem basisHomeomorph_apply (e : Basis ι ℝ L) (g : NilpotentLieBCHGroup L s hnil) :
    basisHomeomorph e g = e.equivFun g.coord := rfl

theorem closed_discrete_subgroup_of_grid (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l) :
    IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)) ∧
      IsDiscrete (Γ : Set (NilpotentLieBCHGroup L s hnil)) := by
  let f := basisHomeomorph (hnil := hnil) e
  have hsub : (Γ : Set (NilpotentLieBCHGroup L s hnil)) ⊆ f ⁻¹' realDenominatorGrid l :=
    fun g hg => hgrid g hg
  have hd : IsDiscrete (f ⁻¹' realDenominatorGrid l) :=
    (isDiscrete_realDenominatorGrid l hl).preimage f.continuous.continuousOn f.injective
  have hc : IsClosed (f ⁻¹' realDenominatorGrid l) :=
    (isClosed_realDenominatorGrid l).preimage f.continuous
  exact ⟨isClosed_of_subset_discrete_closed hsub hd hc, hd.mono hsub⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable abbrev basisChartedSpace (e : Basis ι ℝ L) :
    ChartedSpace (ι → ℝ) (NilpotentLieBCHGroup L s hnil) :=
  (basisHomeomorph (hnil := hnil) e).isOpenEmbedding.singletonChartedSpace

variable (e : Basis ι ℝ L)

theorem isManifold_basis (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    IsManifold 𝓘(ℝ, ι → ℝ) n (NilpotentLieBCHGroup L s hnil) :=
  (basisHomeomorph e).isOpenEmbedding.isManifold_singleton

theorem contMDiff_basisHomeomorph (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n (basisHomeomorph (hnil := hnil) e) :=
  contMDiff_isOpenEmbedding (basisHomeomorph e).isOpenEmbedding

theorem contMDiff_basisHomeomorph_symm (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n (basisHomeomorph (hnil := hnil) e).symm := by
  let := basisChartedSpace (hnil := hnil) e
  apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph e).isOpenEmbedding
  have heq : (basisHomeomorph (hnil := hnil) e) ∘ (basisHomeomorph e).symm = id :=
    funext (fun x => (basisHomeomorph e).apply_symm_apply x)
  rw [heq]
  exact contMDiff_id

variable [IsScalarTower ℚ ℝ L]

theorem lieGroup_basis (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    LieGroup 𝓘(ℝ, ι → ℝ) n (NilpotentLieBCHGroup L s hnil) := by
  let := basisChartedSpace (hnil := hnil) e
  refine
    { __ := isManifold_basis (hnil := hnil) e n
      contMDiff_mul := ?_
      contMDiff_inv := ?_ }
  · apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph e).isOpenEmbedding
    have hcoords : ContMDiff (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ι → ℝ))
        𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) n
        (fun z : NilpotentLieBCHGroup L s hnil × NilpotentLieBCHGroup L s hnil =>
          (basisHomeomorph e z.1, basisHomeomorph e z.2)) :=
      ((contMDiff_basisHomeomorph e n).comp contMDiff_fst).prodMk_space
        ((contMDiff_basisHomeomorph e n).comp contMDiff_snd)
    have hbch := (contDiff_coordinateBCH (n := n) e s).contMDiff.comp hcoords
    apply hbch.congr
    intro z
    simp only [Function.comp_apply, basisHomeomorph_apply, LinearEquiv.symm_apply_apply]
    rfl
  · apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph e).isOpenEmbedding
    have hneg := (contDiff_neg (𝕜 := ℝ) (F := ι → ℝ) (n := n)).contMDiff.comp
      (contMDiff_basisHomeomorph (hnil := hnil) e n)
    have heq : (basisHomeomorph (hnil := hnil) e) ∘ (fun z => z⁻¹) =
        (fun z => -z) ∘ (basisHomeomorph e) := by
      funext z i
      change e.equivFun (-z.coord) i = -(e.equivFun z.coord i)
      simp only [map_neg, Pi.neg_apply]
    rw [heq]
    exact hneg

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]


omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] in

theorem realification_layer_reduction_in_cell {κ : Type*} [Fintype κ] (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) (n : ℕ) (v : κ → L)
    (hspan : Submodule.span ℚ (Set.range v) = (LieModule.lowerCentralSeries ℚ L L n).toSubmodule) :
    ∀ g : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)), g.coord ∈ LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n →
      ∃ r ∈ (fun x : (ℝ ⊗[ℚ] L) => (⟨x⟩ : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)))) ''
        boundedSpanCell (fun j => rationalLieInclusion (v j)) (rationalSpanGridStep e v l : ℝ),
      ∃ w ∈ Γ.map NilpotentLieBCHGroup.realificationHom,
        (r⁻¹ * g * w⁻¹).coord ∈ LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) (n + 1) := by
  classical
  let m := rationalSpanGridStep e v l
  have hm : 0 < m := rationalSpanGridStep_pos e v l hl
  let vR : κ → (ℝ ⊗[ℚ] L) := fun j => rationalLieInclusion (v j)
  intro g hg
  have hspanreal : (LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n : Set (ℝ ⊗[ℚ] L)) =
      (Submodule.span ℝ (Set.range vR) : Set (ℝ ⊗[ℚ] L)) := realification_layer_eq_span n v hspan
  have hgspan : g.coord ∈ Submodule.span ℝ (Set.range vR) :=
    (Set.ext_iff.mp hspanreal g.coord).mp hg
  obtain ⟨r, hr, z, hdecomp⟩ := exists_bounded_span_remainder vR (m : ℝ)
    (by exact_mod_cast hm) g.coord hgspan
  let wQ : L := ∑ j, ((z j : ℚ) * (m : ℚ)) • v j
  have hwQ : (⟨wQ⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ := by
    have h := hinner (rationalSpanGridStep_combination e v l z)
    change (⟨e.equivFun.symm (e.equivFun wQ)⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ at h
    simpa only [LinearEquiv.symm_apply_apply] using h
  have hdecomp' : g.coord = r + rationalLieInclusion wQ := by
    change g.coord = r + rationalLieInclusion (∑ j, ((z j : ℚ) * (m : ℚ)) • v j)
    rw [rationalLieInclusion_integer_combination v z m]
    exact hdecomp
  have hrLayer : r ∈ LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n :=
    (Set.ext_iff.mp hspanreal r).mpr (boundedSpanCell_subset_span vR (m : ℝ) hr)
  have hwLayer : rationalLieInclusion wQ ∈ LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n := by
    have h := (LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n).sub_mem hg hrLayer
    rwa [hdecomp', add_sub_cancel_left] at h
  have hbracket : ⁅r, rationalLieInclusion wQ⁆ ∈ LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) (n + 1) := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (by simp) hwLayer
  refine ⟨⟨r⟩, ⟨r, hr, rfl⟩, NilpotentLieBCHGroup.realificationHom ⟨wQ⟩,
    Subgroup.mem_map.mpr ⟨⟨wQ⟩, hwQ, rfl⟩, ?_⟩
  have hg' : g = (⟨r + rationalLieInclusion wQ⟩ : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) := NilpotentLieBCHGroup.ext hdecomp'
  rw [hg']
  exact NilpotentLieBCHGroup.additive_remainder_mem (realification_lowerCentralSeries_eq_bot hnil)
    (LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) (n + 1)) r (rationalLieInclusion wQ) hbracket

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem realificationHom_coordinates (e : Basis ι ℚ L) (g : NilpotentLieBCHGroup L s hnil) :
    (e.baseChange ℝ).equivFun (realificationHom g).coord = fun i => (e.repr g.coord i : ℝ) := by
  funext i
  exact rationalLieInclusion_coordinates e g.coord i

theorem realification_subgroup_grid (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∀ g ∈ Γ.map realificationHom,
      (e.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid l := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
  rw [realificationHom_coordinates, real_cast_mem_denominatorGrid_iff]
  apply hgrid
  change (⟨e.equivFun.symm (e.equivFun a.coord)⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ
  simpa only [LinearEquiv.symm_apply_apply] using ha

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem realification_subgroup_closed_discrete (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    IsClosed (Γ.map realificationHom : Set
      (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) ∧
    IsDiscrete (Γ.map realificationHom : Set
      (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) :=
  closed_discrete_subgroup_of_grid (e.baseChange ℝ) (Γ.map realificationHom) l hl
    (realification_subgroup_grid e Γ l hgrid)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Set Manifold
open scoped Manifold ContDiff Topology

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem eventuallyEq_quotient_chartInverse
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z : NilpotentLieBCHGroup L s hnil) (φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (g : NilpotentLieBCHGroup L s hnil) (hg : (QuotientGroup.mk g : _ ⧸ Γ) ∈ φ.target) :
    ∃ γ : Γ, (fun h : NilpotentLieBCHGroup L s hnil => φ.symm (QuotientGroup.mk h)) =ᶠ[𝓝 g]
      (fun h => basisHomeomorph e (z⁻¹ * (h * (γ : NilpotentLieBCHGroup L s hnil)))) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let v := φ.symm (QuotientGroup.mk g)
  let a := z * (basisHomeomorph e).symm v
  have ha : (QuotientGroup.mk a : _ ⧸ Γ) = QuotientGroup.mk g :=
    (hφ v).symm.trans (φ.right_inv hg)
  let γ : Γ := ⟨g⁻¹ * a, QuotientGroup.eq.mp ha.symm⟩
  have hga : g * (γ : NilpotentLieBCHGroup L s hnil) = a := by
    simp only [γ, mul_inv_cancel_left]
  let f := fun h : NilpotentLieBCHGroup L s hnil =>
    basisHomeomorph e (z⁻¹ * (h * (γ : NilpotentLieBCHGroup L s hnil)))
  have hf : Continuous f := (basisHomeomorph e).continuous.comp
    (continuous_const.mul (continuous_id.mul continuous_const))
  have hfg : f g = v := by
    dsimp only [f]
    rw [hga]
    simp only [a, inv_mul_cancel_left, Homeomorph.apply_symm_apply]
  have hnear : ∀ᶠ h in 𝓝 g, f h ∈ φ.source :=
    hf.continuousAt (φ.open_source.mem_nhds (hfg ▸ φ.map_target hg))
  refine ⟨γ, ?_⟩
  filter_upwards [hnear] with h hh
  have hφf : φ (f h) = (QuotientGroup.mk h : _ ⧸ Γ) := by
    rw [hφ]
    dsimp only [f]
    rw [Homeomorph.symm_apply_apply, mul_inv_cancel_left]
    exact quotient_mk_mul_mem Γ h γ
  change φ.symm (QuotientGroup.mk h) = f h
  rw [← hφf, φ.left_inv hh]

theorem contMDiffAt_quotient_chartInverse
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z : NilpotentLieBCHGroup L s hnil) (φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (n : ℕ∞ω) (g : NilpotentLieBCHGroup L s hnil) (hg : (QuotientGroup.mk g : _ ⧸ Γ) ∈ φ.target) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (fun h : NilpotentLieBCHGroup L s hnil => φ.symm (QuotientGroup.mk h)) g := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  obtain ⟨γ, hγ⟩ := eventuallyEq_quotient_chartInverse e Γ z φ hφ g hg
  have hsmooth : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (fun h : NilpotentLieBCHGroup L s hnil =>
        basisHomeomorph e (z⁻¹ * (h * (γ : NilpotentLieBCHGroup L s hnil)))) :=
    (contMDiff_basisHomeomorph e n).comp (contMDiff_const.mul (contMDiff_id.mul contMDiff_const))
  exact hsmooth.contMDiffAt.congr_of_eventuallyEq hγ

theorem contDiffOn_quotient_chart_transition
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z w : NilpotentLieBCHGroup L s hnil) (φ ψ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (hψ : ∀ v, ψ v = QuotientGroup.mk (w * (basisHomeomorph e).symm v)) (n : ℕ∞ω) :
    ContDiffOn ℝ n (φ.trans ψ.symm) (φ.trans ψ.symm).source := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  intro v hv
  have htarget : (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ) ∈ ψ.target := by
    rw [← hφ]
    exact hv.2
  have hi := contMDiffAt_quotient_chartInverse e Γ w ψ hψ n
    (z * (basisHomeomorph e).symm v) htarget
  have hz : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (fun u : ι → ℝ => z * (basisHomeomorph e).symm u) :=
    contMDiff_const.mul (contMDiff_basisHomeomorph_symm e n)
  have ht := (hi.comp v hz.contMDiffAt).contDiffAt.contDiffWithinAt (s := (φ.trans ψ.symm).source)
  simpa only [Function.comp_def, OpenPartialHomeomorph.coe_trans, hφ] using ht

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_realification_topology_of_grid (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∃ τ : TopologicalSpace (ℝ ⊗[ℚ] L),
      letI := τ
      IsTopologicalAddGroup (ℝ ⊗[ℚ] L) ∧ ContinuousSMul ℝ (ℝ ⊗[ℚ] L) ∧ T2Space (ℝ ⊗[ℚ] L) ∧
      IsTopologicalGroup (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ∧
      ConnectedSpace (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ∧
      SimplyConnectedSpace (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ∧
      IsClosed (Γ.map NilpotentLieBCHGroup.realificationHom : Set
        (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) ∧
      IsDiscrete (Γ.map NilpotentLieBCHGroup.realificationHom : Set
        (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) := by
  let τ := moduleTopology ℝ (ℝ ⊗[ℚ] L)
  let : TopologicalSpace (ℝ ⊗[ℚ] L) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] L) := IsModuleTopology.topologicalAddGroup ℝ _
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (e.baseChange ℝ).finiteDimensional_of_finite
  have hcoord : Continuous (e.baseChange ℝ).equivFun :=
    IsModuleTopology.continuous_of_linearMap (e.baseChange ℝ).equivFun.toLinearMap
  let : T2Space (ℝ ⊗[ℚ] L) :=
    T2Space.of_injective_continuous (e.baseChange ℝ).equivFun.injective hcoord
  refine ⟨τ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl hgrid

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Set Manifold
open scoped Manifold ContDiff Topology

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem contMDiff_quotient_chartCutoff
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z : NilpotentLieBCHGroup L s hnil)
    (φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (ψ : (ι → ℝ) → ℝ) (hsmooth : ContDiff ℝ ∞ ψ)
    (hsupport : tsupport (chartCutoff φ ψ) ⊆ φ.target) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun g : NilpotentLieBCHGroup L s hnil => chartCutoff φ ψ (QuotientGroup.mk g)) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := basisChartedSpace (hnil := hnil) e
  apply contMDiff_of_tsupport
  intro g hg
  have hgt : (QuotientGroup.mk g : _ ⧸ Γ) ∈ φ.target :=
    hsupport (tsupport_comp_subset_preimage (chartCutoff φ ψ) QuotientGroup.continuous_mk hg)
  have hi := contMDiffAt_quotient_chartInverse e Γ z φ hφ ∞ g hgt
  have hnear : ∀ᶠ h in 𝓝 g, (QuotientGroup.mk h : _ ⧸ Γ) ∈ φ.target :=
    QuotientGroup.continuous_mk.continuousAt (φ.open_target.mem_nhds hgt)
  apply (hsmooth.contMDiff.contMDiffAt.comp g hi).congr_of_eventuallyEq
  filter_upwards [hnear] with h hh
  exact dif_pos hh

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ}

local instance r1AssociativeLieRing11 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

theorem lieBCH_eq_of_step_le (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hst : s ≤ t) (a b : L) : lieBCH t a b = lieBCH s a b := by
  let x : Fin 2 → FreeLieAlgebra ℚ (Fin 2) := FreeLieAlgebra.of ℚ
  let F := truncatedSeriesFiltration (A := FreeAlgebra ℚ (Fin 2)) s
  have hx (i : Fin 2) : scaledFreeGenerator s i ∈ F.layer 1 := scaledFreeGenerator_mem_layer s i
  have h : scaledFreeLieEval s (lieBCH t (x 0) (x 1)) =
      scaledFreeLieEval s (lieBCH s (x 0) (x 1)) := by
    simp only [map_lieBCH, x, scaledFreeLieEval_of]
    rw [(F.extend hst).lieBCH_eq (hx 0) (hx 1), F.lieBCH_eq (hx 0) (hx 1)]
  have he := lie_lift_eq_of_scaledFreeLieEval_eq ![a, b] hnil h
  simpa only [map_lieBCH, x, FreeLieAlgebra.lift_of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem lieBCH_eq_of_nilpotent_steps (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥) (a b : L) : lieBCH s a b = lieBCH t a b := by
  rcases le_total s t with hst | hts
  · exact (lieBCH_eq_of_step_le hs hst a b).symm
  · exact lieBCH_eq_of_step_le ht hts a b

theorem map_lieBCH_of_nilpotent_steps (φ : L →ₗ⁅ℚ⁆ M)
    (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ M M t = ⊥) (a b : L) :
    φ (lieBCH s a b) = lieBCH t (φ a) (φ b) := by
  rcases le_total s t with hst | hts
  · rw [← lieBCH_eq_of_step_le hs hst, map_lieBCH]
  · rw [map_lieBCH, lieBCH_eq_of_step_le ht hts]

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L M N : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N] {s t u : ℕ}
  {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}
  {hN : LieModule.lowerCentralSeries ℚ N N u = ⊥}

noncomputable def mapOfSteps (φ : L →ₗ⁅ℚ⁆ M) :
    NilpotentLieBCHGroup L s hL →* NilpotentLieBCHGroup M t hM where
  toFun g := ⟨φ g.coord⟩
  map_one' := ext (map_zero φ)
  map_mul' g h := ext (map_lieBCH_of_nilpotent_steps φ hL hM g.coord h.coord)

noncomputable def changeStep (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥) :
    NilpotentLieBCHGroup L s hs ≃* NilpotentLieBCHGroup L t ht where
  toFun g := ⟨g.coord⟩
  invFun g := ⟨g.coord⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := ext (lieBCH_eq_of_nilpotent_steps hs ht g.coord h.coord)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

noncomputable def rightTranslate (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) : ι → ℝ :=
  basisHomeomorph e ((basisHomeomorph e).symm x * g)

@[simp] theorem rightTranslate_coordinates (g h : NilpotentLieBCHGroup L s hnil) :
    rightTranslate e h (basisHomeomorph e g) = basisHomeomorph e (g * h) := by
  simp only [rightTranslate, Homeomorph.symm_apply_apply]

@[simp] theorem rightTranslate_one : rightTranslate (hnil := hnil) e 1 = id := by
  funext x
  simp only [rightTranslate, mul_one, Homeomorph.apply_symm_apply, id_eq]

theorem rightTranslate_comp (g h : NilpotentLieBCHGroup L s hnil) :
    rightTranslate e h ∘ rightTranslate e g = rightTranslate e (g * h) := by
  funext x
  simp only [Function.comp_apply, rightTranslate, Homeomorph.symm_apply_apply, mul_assoc]

variable [IsScalarTower ℚ ℝ L]

theorem contDiff_rightTranslate (g : NilpotentLieBCHGroup L s hnil) (n : ℕ∞ω) :
    ContDiff ℝ n (rightTranslate e g) := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  exact ((contMDiff_basisHomeomorph e n).comp
    ((contMDiff_basisHomeomorph_symm e n).mul contMDiff_const)).contDiff

theorem rightTranslate_fderiv_leftInverse (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) :
    (fderiv ℝ (rightTranslate e g⁻¹) (rightTranslate e g x)).comp
      (fderiv ℝ (rightTranslate e g) x) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  have hg := (contDiff_rightTranslate e g 1).differentiable (by decide)
  have hi := (contDiff_rightTranslate e g⁻¹ 1).differentiable (by decide)
  rw [← fderiv_comp x hi.differentiableAt hg.differentiableAt,
    rightTranslate_comp, mul_inv_cancel, rightTranslate_one, fderiv_id]

theorem rightTranslate_fderiv_injective (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) :
    Function.Injective (fderiv ℝ (rightTranslate e g) x) := by
  intro v w hvw
  have h := congrArg (fderiv ℝ (rightTranslate e g⁻¹) (rightTranslate e g x)) hvw
  simpa only [← ContinuousLinearMap.comp_apply, rightTranslate_fderiv_leftInverse,
    ContinuousLinearMap.id_apply] using h

noncomputable def rightVelocity (g : NilpotentLieBCHGroup L s hnil) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  fderiv ℝ (rightTranslate e g⁻¹) (basisHomeomorph e g)

theorem rightVelocity_injective (g : NilpotentLieBCHGroup L s hnil) :
    Function.Injective (rightVelocity e g) :=
  rightTranslate_fderiv_injective e g⁻¹ (basisHomeomorph e g)

theorem rightVelocity_mul (g h : NilpotentLieBCHGroup L s hnil) :
    (rightVelocity e (g * h)).comp (fderiv ℝ (rightTranslate e h) (basisHomeomorph e g)) =
      rightVelocity e g := by
  have hh := (contDiff_rightTranslate e h 1).differentiable (by decide)
  have hi := (contDiff_rightTranslate e (g * h)⁻¹ 1).differentiable (by decide)
  unfold rightVelocity
  rw [← rightTranslate_coordinates e g h, ← fderiv_comp _ hi.differentiableAt hh.differentiableAt,
    rightTranslate_comp]
  simp only [mul_inv_rev, mul_inv_cancel_left]

theorem contDiff_rightVelocity :
    ContDiff ℝ ∞ (fun x : ι → ℝ => rightVelocity (hnil := hnil) e ((basisHomeomorph e).symm x)) := by
  have h : ContDiff ℝ ∞ (fun p : (ι → ℝ) × (ι → ℝ) =>
      e.equivFun (lieBCH s (e.equivFun.symm p.2) (e.equivFun.symm (-p.1)))) :=
    ContDiff.comp
      (g := fun z : (ι → ℝ) × (ι → ℝ) =>
        e.equivFun (lieBCH s (e.equivFun.symm z.1) (e.equivFun.symm z.2)))
      (f := fun p : (ι → ℝ) × (ι → ℝ) => (p.2, -p.1))
      (contDiff_coordinateBCH (n := ∞) e s) (contDiff_snd.prodMk contDiff_fst.neg)
  have hd : ContDiff ℝ ∞ (fun x : ι → ℝ =>
      fderiv ℝ (fun y => e.equivFun (lieBCH s (e.equivFun.symm y) (e.equivFun.symm (-x)))) x) :=
    h.fderiv contDiff_id (by simp)
  convert hd using 1
  funext x
  unfold rightVelocity
  rw [Homeomorph.apply_symm_apply]
  apply congrArg (fun f : (ι → ℝ) → (ι → ℝ) => fderiv ℝ f x)
  funext y
  change e.equivFun (lieBCH s (e.equivFun.symm y) (-e.equivFun.symm x)) = _
  rw [map_neg]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped ContDiff

noncomputable def coordinateDotForm {ι : Type*} [Fintype ι] :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj i)

@[simp] theorem coordinateDotForm_apply {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    coordinateDotForm v w = ∑ i, v i * w i := by
  simp [coordinateDotForm]

theorem contDiff_bilinearComp_self {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
    (B : F →L[ℝ] F →L[ℝ] ℝ) (T : E → F →L[ℝ] F) (hT : ContDiff ℝ n T) :
    ContDiff ℝ n (fun x => B.bilinearComp (T x) (T x)) := by
  have hflip : ContDiff ℝ n (fun A : F →L[ℝ] F →L[ℝ] ℝ => A.flip) :=
    (show IsBoundedLinearMap ℝ (fun A : F →L[ℝ] F →L[ℝ] ℝ => A.flip) from
      { map_add := ContinuousLinearMap.flip_add
        map_smul := ContinuousLinearMap.flip_smul
        bound := ⟨1, zero_lt_one, fun A => by simp only [one_mul, ContinuousLinearMap.opNorm_flip, le_refl]⟩ }).contDiff
  exact hflip.comp ((hflip.comp (contDiff_const.clm_comp hT)).clm_comp hT)

end Erdos3

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

noncomputable def rightInnerForm (g : NilpotentLieBCHGroup L s hnil) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  coordinateDotForm.bilinearComp (rightVelocity e g) (rightVelocity e g)

theorem rightInnerForm_apply (g : NilpotentLieBCHGroup L s hnil) (v w : ι → ℝ) :
    rightInnerForm e g v w = ∑ i, rightVelocity e g v i * rightVelocity e g w i := by
  simp only [rightInnerForm, ContinuousLinearMap.bilinearComp_apply, coordinateDotForm_apply]

theorem rightInnerForm_symm (g : NilpotentLieBCHGroup L s hnil) (v w : ι → ℝ) :
    rightInnerForm e g v w = rightInnerForm e g w v := by
  simp only [rightInnerForm_apply, mul_comm]

variable [IsScalarTower ℚ ℝ L]

theorem rightInnerForm_pos (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) (hv : v ≠ 0) :
    0 < rightInnerForm e g v v := by
  have hne : rightVelocity e g v ≠ 0 := by
    intro h
    apply hv
    exact (rightVelocity_injective e g) (h.trans (map_zero _).symm)
  obtain ⟨i, hi⟩ : ∃ i, rightVelocity e g v i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  rw [rightInnerForm_apply]
  exact (Finset.sum_pos_iff_of_nonneg (fun j _ => mul_self_nonneg _)).mpr
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

theorem rightInnerForm_right_invariant (g h : NilpotentLieBCHGroup L s hnil) (v w : ι → ℝ) :
    rightInnerForm e (g * h)
      (fderiv ℝ (rightTranslate e h) (basisHomeomorph e g) v)
      (fderiv ℝ (rightTranslate e h) (basisHomeomorph e g) w) = rightInnerForm e g v w := by
  have hv := congrArg (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) => T v) (rightVelocity_mul e g h)
  have hw := congrArg (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) => T w) (rightVelocity_mul e g h)
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  simp only [rightInnerForm_apply, hv, hw]

theorem contDiff_rightInnerForm :
    ContDiff ℝ ∞ (fun x : ι → ℝ => rightInnerForm (hnil := hnil) e ((basisHomeomorph e).symm x)) :=
  contDiff_bilinearComp_self (E := ι → ℝ) (F := ι → ℝ) (n := ∞) coordinateDotForm
    (fun x => rightVelocity (hnil := hnil) e ((basisHomeomorph e).symm x))
    (contDiff_rightVelocity (hnil := hnil) e)

theorem rightInnerForm_isVonNBounded (g : NilpotentLieBCHGroup L s hnil) :
    Bornology.IsVonNBounded ℝ {v : ι → ℝ | rightInnerForm e g v v < 1} := by
  let A := fderiv ℝ (rightTranslate e g)
    (rightTranslate e g⁻¹ (basisHomeomorph e g))
  have hleft : A.comp (rightVelocity e g) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
    simpa only [inv_inv, A, rightVelocity] using
      rightTranslate_fderiv_leftInverse e g⁻¹ (basisHomeomorph e g)
  apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
  refine ⟨‖A‖, ?_⟩
  intro v hv
  change rightInnerForm e g v v < 1 at hv
  have hTv : ‖rightVelocity e g v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hi : rightVelocity e g v i * rightVelocity e g v i ≤ rightInnerForm e g v v := by
      rw [rightInnerForm_apply]
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> nlinarith
  have heq : A (rightVelocity e g v) = v := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) => T v) hleft
  calc
    ‖v‖ = ‖A (rightVelocity e g v)‖ := congrArg norm heq.symm
    _ ≤ ‖A‖ * ‖rightVelocity e g v‖ := A.le_opNorm _
    _ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg _) hTv

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module MvPolynomial
open scoped NNReal Topology

theorem lieBCH_right_coordinates_sub_bound {ι L : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H s : ℕ}
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (x y z : L) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hx : ∀ i, |e.repr x i| ≤ B) (hy : ∀ i, |e.repr y i| ≤ B)
    (hz : ∀ i, |e.repr z i| ≤ B) (hxy : ∀ i, |e.repr x i - e.repr y i| ≤ δ) (k : ι) :
    |e.repr (lieBCH s x z) k - e.repr (lieBCH s y z) k| ≤
      bchBoxCoordinateBound s (Fintype.card ι) H B * δ := by
  classical
  let P := bchCoordinatePolynomial c s k
  let v : Fin 2 × ι → ℝ := fun i => e.repr (![x, z] i.1) i.2
  let w : Fin 2 × ι → ℝ := fun i => e.repr (![y, z] i.1) i.2
  have hdegree : P.totalDegree ≤ s := bchCoordinatePolynomial_totalDegree c s k
  have hv (i : Fin 2 × ι) : |v i| ≤ B := by
    rcases i with ⟨j, i⟩
    fin_cases j
    · exact hx i
    · exact hz i
  have hw (i : Fin 2 × ι) : |w i| ≤ B := by
    rcases i with ⟨j, i⟩
    fin_cases j
    · exact hy i
    · exact hz i
  have hvw (i : Fin 2 × ι) : |v i - w i| ≤ δ := by
    rcases i with ⟨j, i⟩
    fin_cases j
    · exact hxy i
    · simpa [v, w] using hδ
  have hcoeff (m) : |((P.coeff m : ℚ) : ℝ)| ≤ bchCoordinateHeight s (Fintype.card ι) H :=
    (bchCoordinatePolynomial_height c hc s k m).abs_real_le
  have h := abs_aeval_sub_aeval_box_bound P v w (Nat.cast_nonneg _) hB hδ hcoeff hv hw hvw hdegree
  have hevalv : aeval v P = e.repr (lieBCH s x z) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s x z k
  have hevalw : aeval w P = e.repr (lieBCH s y z) k :=
    bchCoordinatePolynomial_eval_over e c hstructure s y z k
  rw [hevalv, hevalw] at h
  have hcard := polynomial_support_card_le P hdegree
  apply h.trans
  dsimp only [bchBoxCoordinateBound]
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact_mod_cast hcard

namespace NilpotentLieBCHGroup

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem lipschitzOn_rightTranslate_box (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g : NilpotentLieBCHGroup L s hnil) (B : ℝ) (hB : 1 ≤ B)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) :
    LipschitzOnWith ⟨bchBoxCoordinateBound s (Fintype.card ι) H B,
      bchBoxCoordinateBound_nonneg _ _ _ (by linarith)⟩
      (rightTranslate e g) {v | ∀ i, |v i| ≤ B} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  change ∀ i, |v i| ≤ B at hv
  change ∀ i, |w i| ≤ B at hw
  apply (dist_pi_le_iff (mul_nonneg
    (bchBoxCoordinateBound_nonneg _ _ _ (by linarith : 0 ≤ B)) dist_nonneg)).mpr
  intro k
  rw [Real.dist_eq]
  change |e.equivFun (lieBCH s (e.equivFun.symm v) g.coord) k -
    e.equivFun (lieBCH s (e.equivFun.symm w) g.coord) k| ≤ _
  simp only [Basis.equivFun_apply]
  apply lieBCH_right_coordinates_sub_bound e c hstructure hc _ _ _ hB dist_nonneg
  · simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hv
  · simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hw
  · exact hg
  · intro i
    simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Real.dist_eq] using
      dist_le_pi_dist v w i

theorem norm_fderiv_rightTranslate_zero_le (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g : NilpotentLieBCHGroup L s hnil) (B : ℝ) (hB : 1 ≤ B)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) :
    ‖fderiv ℝ (rightTranslate e g) 0‖ ≤ bchBoxCoordinateBound s (Fintype.card ι) H B := by
  apply norm_fderiv_le_of_lipschitzOn ℝ ?_ (lipschitzOn_rightTranslate_box e c hstructure hc g B hB hg)
  apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ι → ℝ) (by linarith : 0 < B))
  intro v hv i
  have hi := norm_le_pi_norm v i
  rw [Metric.mem_ball, dist_zero_right] at hv
  exact (show |v i| ≤ ‖v‖ by simpa only [Real.norm_eq_abs] using hi).trans hv.le

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Bundle
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

noncomputable def rightRiemannianMetric :
    letI := basisChartedSpace (hnil := hnil) e
    RiemannianMetric (fun g : NilpotentLieBCHGroup L s hnil => TangentSpace 𝓘(ℝ, ι → ℝ) g) := by
  letI := basisChartedSpace (hnil := hnil) e
  refine
    { inner := fun g => ?_
      symm := ?_
      pos := ?_
      continuousAt := ?_
      isVonNBounded := ?_ }
  · exact rightInnerForm e g
  · intro g v w
    exact rightInnerForm_symm e g v w
  · intro g v hv
    exact rightInnerForm_pos e g v hv
  · intro g
    exact ((rightInnerForm e g).continuous.clm_apply continuous_id).continuousAt
  · intro g
    exact rightInnerForm_isVonNBounded e g

omit [IsScalarTower ℚ ℝ L] in
theorem basisChart_mem_source (x y : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    y ∈ (chartAt (ι → ℝ) x).source := by
  let := basisChartedSpace (hnil := hnil) e
  change y ∈ ((basisHomeomorph e).isOpenEmbedding.toOpenPartialHomeomorph (basisHomeomorph e)).source
  simp

omit [IsScalarTower ℚ ℝ L] in
theorem basis_tangentCoordChange (x y z : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e 1
    tangentCoordChange 𝓘(ℝ, ι → ℝ) x y z = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  let := basisChartedSpace (hnil := hnil) e
  let := isManifold_basis (hnil := hnil) e 1
  apply ContinuousLinearMap.ext
  intro v
  change tangentCoordChange 𝓘(ℝ, ι → ℝ) x x z v = v
  apply tangentCoordChange_self
  rw [extChartAt_source]
  exact basisChart_mem_source e x z

omit [IsScalarTower ℚ ℝ L] in
theorem basis_tangent_symmL (x y : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e 1
    (trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).symmL ℝ y v = v := by
  let := basisChartedSpace (hnil := hnil) e
  let := isManifold_basis (hnil := hnil) e 1
  rw [TangentBundle.symmL_trivializationAt_eq_core (basisChart_mem_source e x y)]
  change tangentCoordChange 𝓘(ℝ, ι → ℝ) x y y v = v
  rw [basis_tangentCoordChange]
  rfl

theorem contMDiff_rightInnerForm :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) ∞
      (rightInnerForm (hnil := hnil) e) := by
  let := basisChartedSpace (hnil := hnil) e
  have h := (contDiff_rightInnerForm (hnil := hnil) e).contMDiff.comp
    (contMDiff_basisHomeomorph (hnil := hnil) e ∞)
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using h

noncomputable def rightSmoothRiemannianMetric :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e ∞
    ContMDiffRiemannianMetric 𝓘(ℝ, ι → ℝ) ∞ (ι → ℝ)
      (fun g : NilpotentLieBCHGroup L s hnil => TangentSpace 𝓘(ℝ, ι → ℝ) g) := by
  letI := basisChartedSpace (hnil := hnil) e
  letI := isManifold_basis (hnil := hnil) e ∞
  refine
    { __ := rightRiemannianMetric (hnil := hnil) e
      contMDiff := ?_ }
  intro x
  rw [contMDiffAt_section]
  convert (contMDiff_rightInnerForm (hnil := hnil) e).contMDiffAt (x := x) using 1; try rfl
  funext y
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    rightRiemannianMetric, Trivialization.continuousLinearMapAt_apply]
  have hy : y ∈ (trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).baseSet :=
    basisChart_mem_source e x y
  have hw : (trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).symm y w = w :=
    (Trivialization.symmL_apply (R := ℝ) _ hy w).symm.trans (basis_tangent_symmL e x y w)
  change rightInnerForm e y
    ((trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).symmL ℝ y v)
    ((trivializationAt (ι → ℝ) (TangentSpace 𝓘(ℝ, ι → ℝ)) x).symm y w) = rightInnerForm e y v w
  exact congrArg₂ (fun a b : ι → ℝ => rightInnerForm e y a b)
    (basis_tangent_symmL e x y v) hw

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Set
open scoped ENNReal Topology

theorem edist_ne_top_of_preconnected {X : Type*} [PseudoEMetricSpace X] [PreconnectedSpace X]
    (x y : X) : edist x y ≠ ⊤ := by
  have ho : IsOpen (Metric.eball x ⊤)ᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply Filter.mem_of_superset (Metric.eball_mem_nhds z zero_lt_one)
    intro w hw hfin
    apply hz
    change edist z x < ⊤
    have hzw : edist z w < ⊤ := by
      have hw' : edist w z < 1 := hw
      rw [edist_comm]
      exact hw'.trans (by simp)
    exact (edist_triangle z w x).trans_lt (ENNReal.add_lt_top.mpr ⟨hzw, hfin⟩)
  have hall : Metric.eball x ⊤ = univ :=
    (show IsClopen (Metric.eball x ⊤) from ⟨isOpen_compl_iff.mp ho, Metric.isOpen_eball⟩).eq_univ
      ⟨x, by simp⟩
  have hy : y ∈ Metric.eball x ⊤ := by rw [hall]; trivial
  have hxy : edist y x < ⊤ := hy
  exact (by simpa only [edist_comm] using hxy.ne)

end Erdos3

namespace Erdos3.NilpotentLieBCHGroup

open Module Bundle
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

noncomputable abbrev rightRiemannianBundle :
    letI := basisChartedSpace (hnil := hnil) e
    RiemannianBundle (fun g : NilpotentLieBCHGroup L s hnil => TangentSpace 𝓘(ℝ, ι → ℝ) g) := by
  letI := basisChartedSpace (hnil := hnil) e
  letI := isManifold_basis (hnil := hnil) e ∞
  exact ⟨(rightSmoothRiemannianMetric (hnil := hnil) e).toRiemannianMetric⟩

theorem rightRiemannianBundle_continuous :
    letI := basisChartedSpace (hnil := hnil) e
    letI := isManifold_basis (hnil := hnil) e ∞
    letI := rightRiemannianBundle (hnil := hnil) e
    IsContinuousRiemannianBundle (ι → ℝ)
      (fun g : NilpotentLieBCHGroup L s hnil => TangentSpace 𝓘(ℝ, ι → ℝ) g) := by
  let := basisChartedSpace (hnil := hnil) e
  let := isManifold_basis (hnil := hnil) e ∞
  let := rightRiemannianBundle (hnil := hnil) e
  exact ⟨(rightSmoothRiemannianMetric e).inner,
    (rightSmoothRiemannianMetric e).contMDiff.continuous, fun _ _ _ => rfl⟩

noncomputable abbrev rightEMetricSpace : EMetricSpace (NilpotentLieBCHGroup L s hnil) := by
  letI := basisChartedSpace (hnil := hnil) e
  letI := isManifold_basis (hnil := hnil) e ∞
  letI := rightRiemannianBundle (hnil := hnil) e
  letI := rightRiemannianBundle_continuous (hnil := hnil) e
  letI : T3Space (NilpotentLieBCHGroup L s hnil) := (basisHomeomorph e).isEmbedding.t3Space
  exact EMetricSpace.ofRiemannianMetric 𝓘(ℝ, ι → ℝ) (NilpotentLieBCHGroup L s hnil)

noncomputable abbrev rightMetricSpace : MetricSpace (NilpotentLieBCHGroup L s hnil) := by
  letI := rightEMetricSpace (hnil := hnil) e
  exact EMetricSpace.toMetricSpace edist_ne_top_of_preconnected

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Bundle Manifold
open scoped Manifold ContDiff Bundle

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

theorem basis_extChartAt_apply (g x : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    extChartAt 𝓘(ℝ, ι → ℝ) g x = basisHomeomorph e x := rfl

theorem basis_extChartAt_symm_apply (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    (extChartAt 𝓘(ℝ, ι → ℝ) g).symm x = (basisHomeomorph e).symm x := by
  let := basisChartedSpace (hnil := hnil) e
  have hs : (basisHomeomorph e).symm x ∈ (extChartAt 𝓘(ℝ, ι → ℝ) g).source := by
    rw [extChartAt_source]
    exact basisChart_mem_source e g _
  have h := (extChartAt 𝓘(ℝ, ι → ℝ) g).left_inv hs
  rw [basis_extChartAt_apply, Homeomorph.apply_symm_apply] at h
  exact h

variable [IsScalarTower ℚ ℝ L]

theorem mfderiv_mul_right_coordinates (g h : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v =
      fderiv ℝ (rightTranslate e h) (basisHomeomorph e g) v := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e 1
  have hm : MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g :=
    contMDiff_mul_right.mdifferentiableAt one_ne_zero
  rw [hm.mfderiv]
  simp only [writtenInExtChartAt, Function.comp_def, basis_extChartAt_apply,
    basis_extChartAt_symm_apply, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

theorem enorm_mfderiv_mul_right (g h : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g,
      ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v‖ₑ = ‖v‖ₑ := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  intro v
  have hn : ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    change rightInnerForm e (g * h)
      (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v)
      (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (fun x => x * h) g v) = rightInnerForm e g v v
    have hv := mfderiv_mul_right_coordinates e g h v
    exact (congrArg₂ (fun a b : ι → ℝ => rightInnerForm e (g * h) a b) hv hv).trans
      (rightInnerForm_right_invariant e g h v v)
  exact enorm_eq_iff_norm_eq.mpr hn

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Bundle Manifold
open scoped Manifold ContDiff Bundle

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L)

theorem riemannianEDist_mul_right_le (x y h : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    riemannianEDist 𝓘(ℝ, ι → ℝ) (x * h) (y * h) ≤ riemannianEDist 𝓘(ℝ, ι → ℝ) x y := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e 1
  exact riemannianEDist_le_of_mfderiv_norm_le contMDiff_mul_right
    (fun z v => (enorm_mfderiv_mul_right e z h v).le) x y

theorem riemannianEDist_mul_right (x y h : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    riemannianEDist 𝓘(ℝ, ι → ℝ) (x * h) (y * h) = riemannianEDist 𝓘(ℝ, ι → ℝ) x y := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  apply le_antisymm (riemannianEDist_mul_right_le e x y h)
  simpa only [mul_inv_cancel_right] using riemannianEDist_mul_right_le e (x * h) (y * h) h⁻¹

theorem rightMetricSpace_isometry_mul_right (h : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    Isometry (fun x => x * h) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightMetricSpace (hnil := hnil) e
  intro x y
  exact riemannianEDist_mul_right e x y h

theorem rightMetricSpace_isIsometricSMul :
    letI := rightMetricSpace (hnil := hnil) e
    IsIsometricSMul (NilpotentLieBCHGroup L s hnil)ᵐᵒᵖ (NilpotentLieBCHGroup L s hnil) := by
  let := rightMetricSpace (hnil := hnil) e
  exact ⟨fun h => rightMetricSpace_isometry_mul_right e h.unop⟩

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module

noncomputable def basisCoordinateMap {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]
    (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ[ℝ] M) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  LinearMap.toContinuousLinearMap
    (f.equivFun.toLinearMap.comp (φ.comp e.equivFun.symm.toLinearMap))

@[simp] theorem basisCoordinateMap_apply {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]
    (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ[ℝ] M) (x : ι → ℝ) :
    basisCoordinateMap e f φ x = f.equivFun (φ (e.equivFun.symm x)) := rfl

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]

def realLieHomToRat (φ : L →ₗ⁅ℝ⁆ M) : L →ₗ⁅ℚ⁆ M where
  toLinearMap := φ.toLinearMap.restrictScalars ℚ
  map_lie' {x y} := φ.map_lie x y

namespace NilpotentLieBCHGroup

variable {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

noncomputable def mapReal (φ : L →ₗ⁅ℝ⁆ M) :
    NilpotentLieBCHGroup L s hnil →* NilpotentLieBCHGroup M t hM :=
  mapOfSteps (realLieHomToRat φ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]

open scoped Manifold ContDiff

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ⁅ℝ⁆ M)

theorem mapReal_basisHomeomorph (g : NilpotentLieBCHGroup L s hnil) :
    basisHomeomorph f (mapReal (hM := hM) φ g) =
      basisCoordinateMap e f φ.toLinearMap (basisHomeomorph e g) := by
  change f.equivFun (φ g.coord) = f.equivFun (φ (e.equivFun.symm (e.equivFun g.coord)))
  rw [LinearEquiv.symm_apply_apply]

theorem mapReal_basisHomeomorph_symm (x : ι → ℝ) :
    mapReal (hnil := hnil) (hM := hM) φ ((basisHomeomorph e).symm x) =
      (basisHomeomorph f).symm (basisCoordinateMap e f φ.toLinearMap x) := by
  apply (basisHomeomorph f).injective
  rw [mapReal_basisHomeomorph e f, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem contMDiff_mapReal (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) n (mapReal (hnil := hnil) (hM := hM) φ) := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph f).isOpenEmbedding
  have hc := (basisCoordinateMap e f φ.toLinearMap).contDiff.contMDiff.comp
    (contMDiff_basisHomeomorph (hnil := hnil) e n)
  apply hc.congr
  intro g
  exact mapReal_basisHomeomorph e f φ g

theorem mfderiv_mapReal_coordinates (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) (mapReal (hnil := hnil) (hM := hM) φ) g v =
      basisCoordinateMap e f φ.toLinearMap v := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  have hm := (contMDiff_mapReal (hnil := hnil) (hM := hM) e f φ 1).mdifferentiableAt
    (x := g) one_ne_zero
  have heq : writtenInExtChartAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) g (mapReal (hM := hM) φ) =
      basisCoordinateMap e f φ.toLinearMap := by
    funext x
    simp only [writtenInExtChartAt, Function.comp_apply, basis_extChartAt_apply,
      basis_extChartAt_symm_apply, mapReal_basisHomeomorph e f, Homeomorph.apply_symm_apply]
  rw [hm.mfderiv, heq]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
    ContinuousLinearMap.fderiv]
  rfl

theorem basisCoordinateMap_rightTranslate (g : NilpotentLieBCHGroup L s hnil) (x : ι → ℝ) :
    basisCoordinateMap e f φ.toLinearMap (rightTranslate e g x) =
      rightTranslate f (mapReal (hM := hM) φ g) (basisCoordinateMap e f φ.toLinearMap x) := by
  change basisCoordinateMap e f φ.toLinearMap
    (basisHomeomorph e ((basisHomeomorph e).symm x * g)) = _
  rw [← mapReal_basisHomeomorph e f φ, map_mul, mapReal_basisHomeomorph_symm e f φ]
  rfl

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M)
  (φ : NilpotentLieBCHGroup L s hnil →* NilpotentLieBCHGroup M s hM)

noncomputable def homCoordinates (v : ι → ℝ) : κ → ℝ :=
  basisHomeomorph f (φ ((basisHomeomorph e).symm v))

theorem homCoordinates_apply (g : NilpotentLieBCHGroup L s hnil) :
    homCoordinates e f φ (basisHomeomorph e g) = basisHomeomorph f (φ g) := by
  simp only [homCoordinates, Homeomorph.symm_apply_apply]

theorem homCoordinates_rightTranslate (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    homCoordinates e f φ (rightTranslate e g v) =
      rightTranslate f (φ g) (homCoordinates e f φ v) := by
  simp only [homCoordinates, rightTranslate, Homeomorph.symm_apply_apply, map_mul]

theorem homCoordinates_continuous (hφ : Continuous φ) : Continuous (homCoordinates e f φ) :=
  (basisHomeomorph f).continuous.comp (hφ.comp (basisHomeomorph e).symm.continuous)

theorem basisHomeomorph_pow (g : NilpotentLieBCHGroup L s hnil) (n : ℕ) :
    basisHomeomorph e (g ^ n) = n • basisHomeomorph e g := by
  change e.equivFun (g ^ n).coord = n • e.equivFun g.coord
  rw [coord_pow, map_nsmul]

theorem basisHomeomorph_zpow (g : NilpotentLieBCHGroup L s hnil) (n : ℤ) :
    basisHomeomorph e (g ^ n) = n • basisHomeomorph e g := by
  change e.equivFun (g ^ n).coord = n • e.equivFun g.coord
  rw [coord_zpow, map_zsmul]

theorem homCoordinates_nsmul (n : ℕ) (v : ι → ℝ) :
    homCoordinates e f φ (n • v) = n • homCoordinates e f φ v := by
  have he : (basisHomeomorph (hnil := hnil) e).symm (n • v) =
      ((basisHomeomorph e).symm v) ^ n := by
    apply (basisHomeomorph e).injective
    simp only [Homeomorph.apply_symm_apply, basisHomeomorph_pow]
  simp only [homCoordinates, he, map_pow, basisHomeomorph_pow]

theorem homCoordinates_zsmul (n : ℤ) (v : ι → ℝ) :
    homCoordinates e f φ (n • v) = n • homCoordinates e f φ v := by
  have he : (basisHomeomorph (hnil := hnil) e).symm (n • v) =
      ((basisHomeomorph e).symm v) ^ n := by
    apply (basisHomeomorph e).injective
    simp only [Homeomorph.apply_symm_apply, basisHomeomorph_zpow]
  simp only [homCoordinates, he, map_zpow, basisHomeomorph_zpow]

theorem homCoordinates_natCast_smul (n : ℕ) (v : ι → ℝ) :
    homCoordinates e f φ ((n : ℝ) • v) = (n : ℝ) • homCoordinates e f φ v := by
  simpa only [Nat.cast_smul_eq_nsmul] using homCoordinates_nsmul e f φ n v

theorem homCoordinates_intCast_smul (n : ℤ) (v : ι → ℝ) :
    homCoordinates e f φ ((n : ℝ) • v) = (n : ℝ) • homCoordinates e f φ v := by
  simpa only [Int.cast_smul_eq_zsmul] using homCoordinates_zsmul e f φ n v

theorem homCoordinates_ratCast_smul (q : ℚ) (v : ι → ℝ) :
    homCoordinates e f φ ((q : ℝ) • v) = (q : ℝ) • homCoordinates e f φ v := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  apply smul_right_injective (κ → ℝ) hd
  dsimp only
  rw [← homCoordinates_natCast_smul, smul_smul, hq, homCoordinates_intCast_smul,
    smul_smul, hq]

theorem homCoordinates_smul (hφ : Continuous φ) (t : ℝ) (v : ι → ℝ) :
    homCoordinates e f φ (t • v) = t • homCoordinates e f φ v := by
  have heq : (fun t : ℝ => homCoordinates e f φ (t • v)) =
      fun t : ℝ => t • homCoordinates e f φ v :=
    (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).equalizer
      ((homCoordinates_continuous e f φ hφ).comp (continuous_id.smul continuous_const))
      (continuous_id.smul continuous_const)
      (funext fun q => homCoordinates_ratCast_smul e f φ q v)
  exact congrFun heq t

theorem homCoordinates_eq_fderiv (hφ : Continuous φ)
    (hd : DifferentiableAt ℝ (homCoordinates e f φ) 0) (v : ι → ℝ) :
    homCoordinates e f φ v = fderiv ℝ (homCoordinates e f φ) 0 v := by
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hD : HasFDerivAt (homCoordinates e f φ) (fderiv ℝ (homCoordinates e f φ) 0)
      ((0 : ℝ) • v) := by simpa using hd.hasFDerivAt
  have hcomp := hD.comp_hasDerivAt (0 : ℝ) hline
  have heq : homCoordinates e f φ ∘ (fun t : ℝ => t • v) =
      fun t : ℝ => t • homCoordinates e f φ v :=
    funext fun t => homCoordinates_smul e f φ hφ t v
  rw [heq] at hcomp
  have hlin : HasDerivAt (fun t : ℝ => t • homCoordinates e f φ v)
      (homCoordinates e f φ v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (homCoordinates e f φ v)
  exact hlin.unique hcomp

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (a : NilpotentLieBCHGroup L s hnil)

include e in
theorem continuous_conjugation : Continuous ((MulAut.conj a).toMonoidHom) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  exact (continuous_const.mul continuous_id).mul continuous_const

theorem contDiff_conjugationCoordinates (n : ℕ∞ω) :
    ContDiff ℝ n (homCoordinates e e (MulAut.conj a).toMonoidHom) := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  exact ((contMDiff_basisHomeomorph e n).comp
    ((contMDiff_const.mul (contMDiff_basisHomeomorph_symm e n)).mul contMDiff_const)).contDiff

noncomputable def conjugationLinearMap : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  fderiv ℝ (homCoordinates e e (MulAut.conj a).toMonoidHom) 0

theorem homCoordinates_conjugation_eq :
    homCoordinates e e (MulAut.conj a).toMonoidHom = conjugationLinearMap e a := by
  funext v
  exact homCoordinates_eq_fderiv e e (MulAut.conj a).toMonoidHom (continuous_conjugation e a)
    ((contDiff_conjugationCoordinates e a 1).differentiable one_ne_zero).differentiableAt v

theorem conjugationLinearMap_coordinates (x : NilpotentLieBCHGroup L s hnil) :
    conjugationLinearMap e a (basisHomeomorph e x) = basisHomeomorph e (a * x * a⁻¹) := by
  rw [← homCoordinates_conjugation_eq, homCoordinates_apply]
  rfl

theorem conjugationLinearMap_basis [DecidableEq ι] (i k : ι) :
    conjugationLinearMap e a (Pi.single i 1) k =
      e.repr (a * (⟨e i⟩ : NilpotentLieBCHGroup L s hnil) * a⁻¹).coord k := by
  have he : basisHomeomorph (hnil := hnil) e ⟨e i⟩ = Pi.single i 1 := by
    funext j
    simpa only [basisHomeomorph_apply, Pi.single_apply, eq_comm] using e.equivFun_self i j
  rw [← he, conjugationLinearMap_coordinates]
  rfl

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]

theorem basisCoordinateMap_apply_eq_sum (e : Basis ι ℝ L) (f : Basis κ ℝ M)
    (φ : L →ₗ[ℝ] M) (v : ι → ℝ) (k : κ) :
    basisCoordinateMap e f φ v k = ∑ i, f.repr (φ (e i)) k * v i := by
  rw [basisCoordinateMap_apply, Basis.equivFun_symm_apply]
  change f.repr (φ (∑ i, v i • e i)) k = _
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem basisCoordinateMap_L2_bound (e : Basis ι ℝ L) (f : Basis κ ℝ M)
    (φ : L →ₗ[ℝ] M) (B : ℝ) (hB : 0 ≤ B)
    (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B) (v : ι → ℝ) :
    coordinateL2Norm (basisCoordinateMap e f φ v) ≤
      ((Fintype.card κ : ℝ) + Fintype.card ι + 1) * (B + 1) * coordinateL2Norm v := by
  have heq : basisCoordinateMap e f φ v = fun k => ∑ i, f.repr (φ (e i)) k * v i :=
    funext (basisCoordinateMap_apply_eq_sum e f φ v)
  rw [heq]
  exact coordinateL2Norm_matrix_entry_bound (fun k i => f.repr (φ (e i)) k) B hB hφ v

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem eq_one_of_subgroup_grid_of_small_coordinates (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g ∈ Γ)
    (hsmall : ∀ i, |e.repr g.coord i| < 1 / (l : ℝ)) : g = 1 := by
  apply ext
  apply e.equivFun.injective
  simpa only [coord_one, map_zero] using
    eq_zero_of_mem_realDenominatorGrid_of_abs_lt hl (hgrid g hg) hsmall

variable [IsScalarTower ℚ ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

theorem quotient_coordinate_injOn_of_radius
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hsep : bchBoxCoordinateBound s (Fintype.card ι) H 1 * (2 * r) < 1 / (l : ℝ))
    (z : NilpotentLieBCHGroup L s hnil) :
    Set.InjOn (fun v : ι → ℝ => (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ))
      {v | ∀ i, |v i| ≤ r} := by
  intro x hx y hy hxy
  let u := (basisHomeomorph (hnil := hnil) e).symm x
  let v := (basisHomeomorph (hnil := hnil) e).symm y
  have hu : e.equivFun u.coord = x := (basisHomeomorph (hnil := hnil) e).apply_symm_apply x
  have hv : e.equivFun v.coord = y := (basisHomeomorph (hnil := hnil) e).apply_symm_apply y
  have hur (i) : |e.repr u.coord i| ≤ r := by simpa only [← hu, Basis.equivFun_apply] using hx i
  have hvr (i) : |e.repr v.coord i| ≤ r := by simpa only [← hv, Basis.equivFun_apply] using hy i
  have hmem : u⁻¹ * v ∈ Γ := by
    have h := QuotientGroup.eq.mp hxy
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h
  have hone : u⁻¹ * v = 1 := by
    apply eq_one_of_subgroup_grid_of_small_coordinates e Γ l hl hgrid _ hmem
    intro k
    have hbound := lieBCH_sub_coordinates_bound e c hstructure hc hnil (-u.coord) (-v.coord)
      (B := 1) (δ := 2 * r) le_rfl (by positivity)
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, abs_neg] using (hur i).trans hr1)
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, abs_neg] using (hvr i).trans hr1)
      (fun i => by
        simp only [map_neg, Finsupp.neg_apply, neg_sub_neg]
        exact (abs_sub _ _).trans (by linarith [hur i, hvr i])) k
    simpa only [coord_mul, coord_inv, neg_neg] using hbound.trans_lt hsep
  have huv : u = v := inv_mul_eq_one.mp hone
  exact hu.symm.trans ((congrArg (fun g => e.equivFun g.coord) huv).trans hv)

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped ContDiff

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

theorem rightVelocity_mapReal (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ⁅ℝ⁆ M)
    (g : NilpotentLieBCHGroup L s hnil) :
    (rightVelocity f (mapReal (hM := hM) φ g)).comp (basisCoordinateMap e f φ.toLinearMap) =
      (basisCoordinateMap e f φ.toLinearMap).comp (rightVelocity e g) := by
  let A := basisCoordinateMap e f φ.toLinearMap
  have hc : rightTranslate f (mapReal (hM := hM) φ g⁻¹) ∘ A = A ∘ rightTranslate e g⁻¹ := by
    funext x
    exact (basisCoordinateMap_rightTranslate e f φ g⁻¹ x).symm
  have hi := (contDiff_rightTranslate e g⁻¹ 1).differentiable (by decide)
  have ho := (contDiff_rightTranslate f (mapReal (hM := hM) φ g⁻¹) 1).differentiable (by decide)
  have hd := congrArg (fun F : (ι → ℝ) → (κ → ℝ) => fderiv ℝ F (basisHomeomorph e g)) hc
  rw [fderiv_comp _ ho.differentiableAt A.differentiableAt,
    fderiv_comp _ A.differentiableAt hi.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at hd
  dsimp only [A] at hd
  rw [← mapReal_basisHomeomorph e f φ, map_inv] at hd
  exact hd

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle NNReal ENNReal

section Norm

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem norm_tangent_eq_coordinateL2Norm (e : Basis ι ℝ L) (g : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g, ‖v‖ = coordinateL2Norm (rightVelocity e g v) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  intro v
  rw [norm_eq_sqrt_real_inner]
  change Real.sqrt (rightInnerForm e g v v) = _
  simpa only [coordinateL2Norm, pow_two] using
    congrArg Real.sqrt (rightInnerForm_apply e g v v)

end Norm

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ⁅ℝ⁆ M)

theorem norm_mfderiv_mapReal_le {C : ℝ}
    (hA : ∀ w, coordinateL2Norm (basisCoordinateMap e f φ.toLinearMap w) ≤ C * coordinateL2Norm w)
    (g : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    letI := rightRiemannianBundle (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hM) f
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g,
      ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) (mapReal (hM := hM) φ) g v‖ ≤ C * ‖v‖ := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hM) f
  intro v
  have hv := mfderiv_mapReal_coordinates (hM := hM) e f φ g v
  have hc := congrArg (fun T : (ι → ℝ) →L[ℝ] (κ → ℝ) => T v)
    (rightVelocity_mapReal (hM := hM) e f φ g)
  have hvel := (congrArg (fun w : κ → ℝ => rightVelocity f (mapReal (hM := hM) φ g) w) hv).trans hc
  calc
    ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) (mapReal (hM := hM) φ) g v‖ =
        coordinateL2Norm (rightVelocity f (mapReal (hM := hM) φ g)
          (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) (mapReal (hM := hM) φ) g v)) :=
      norm_tangent_eq_coordinateL2Norm f _ _
    _ = coordinateL2Norm (basisCoordinateMap e f φ.toLinearMap (rightVelocity e g v)) :=
      congrArg coordinateL2Norm hvel
    _ ≤ C * coordinateL2Norm (rightVelocity e g v) := hA _
    _ = C * ‖v‖ := congrArg (C * ·) (norm_tangent_eq_coordinateL2Norm e g v).symm

theorem lipschitz_mapReal_of_coordinate_bound {C : ℝ≥0} (hC : 0 < C)
    (hA : ∀ w, coordinateL2Norm (basisCoordinateMap e f φ.toLinearMap w) ≤ C * coordinateL2Norm w) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    LipschitzWith C (mapReal (hnil := hnil) (hM := hM) φ) := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hM) f
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  apply riemannianEDist_le_mul_of_mfderiv_bound hC (contMDiff_mapReal e f φ 1)
  intro g v
  have h := ENNReal.ofReal_le_ofReal (norm_mfderiv_mapReal_le (hM := hM) e f φ hA g v)
  simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ofReal_norm,
    ENNReal.ofReal_coe_nnreal] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle NNReal ENNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem rightTranslate_fderiv_zero_rightVelocity (e : Basis ι ℝ L)
    (g : NilpotentLieBCHGroup L s hnil) :
    (fderiv ℝ (rightTranslate e g) 0).comp (rightVelocity e g) =
      ContinuousLinearMap.id ℝ (ι → ℝ) := by
  have h := rightTranslate_fderiv_leftInverse e g⁻¹ (basisHomeomorph e g)
  rw [rightTranslate_coordinates, mul_inv_cancel] at h
  simpa only [inv_inv, rightTranslate_coordinates, mul_inv_cancel, basisHomeomorph_apply,
    coord_one, map_zero, rightVelocity] using h

theorem coordinate_norm_le_rightVelocity (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g : NilpotentLieBCHGroup L s hnil) (B : ℝ) (hB : 1 ≤ B)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) (v : ι → ℝ) :
    ‖v‖ ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * coordinateL2Norm (rightVelocity e g v) := by
  have h := congrArg (fun A : (ι → ℝ) →L[ℝ] (ι → ℝ) => A v)
    (rightTranslate_fderiv_zero_rightVelocity e g)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  calc
    ‖v‖ = ‖fderiv ℝ (rightTranslate e g) 0 (rightVelocity e g v)‖ := congrArg norm h.symm
    _ ≤ ‖fderiv ℝ (rightTranslate e g) 0‖ * ‖rightVelocity e g v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * coordinateL2Norm (rightVelocity e g v) :=
      mul_le_mul (norm_fderiv_rightTranslate_zero_le e c hstructure hc g B hB hg)
        (norm_le_coordinateL2Norm _) (norm_nonneg _) (bchBoxCoordinateBound_nonneg _ _ _ (by linarith))

omit [IsScalarTower ℚ ℝ L] in
theorem mfderiv_basisHomeomorph_coordinates (e : Basis ι ℝ L)
    (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (basisHomeomorph e) g v = v := by
  let := basisChartedSpace (hnil := hnil) e
  have hm := (contMDiff_basisHomeomorph (hnil := hnil) e 1).mdifferentiableAt (x := g) one_ne_zero
  have heq : writtenInExtChartAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) g (basisHomeomorph e) = id := by
    funext x
    simp only [writtenInExtChartAt, Function.comp_apply, basis_extChartAt_symm_apply,
      extChartAt_model_space_eq_id, Homeomorph.apply_symm_apply, id_eq]
    rfl
  rw [hm.mfderiv, heq]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, fderiv_id]
  rfl

theorem norm_mfderiv_basisHomeomorph_le (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g : NilpotentLieBCHGroup L s hnil) (B : ℝ) (hB : 1 ≤ B)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g,
      ‖tangentModelVector (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (basisHomeomorph e) g v)‖ ≤
        bchBoxCoordinateBound s (Fintype.card ι) H B * ‖v‖ := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  intro v
  have hcoords : tangentModelVector
      (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (basisHomeomorph e) g v) = tangentModelVector v :=
    mfderiv_basisHomeomorph_coordinates e g v
  apply (congrArg norm hcoords).le.trans
  exact (coordinate_norm_le_rightVelocity e c hstructure hc g B hB hg v).trans_eq
    (congrArg (bchBoxCoordinateBound s (Fintype.card ι) H B * ·)
      (norm_tangent_eq_coordinateL2Norm e g v).symm)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def coordinateLine (e : Basis ι ℝ L) (v : ι → ℝ) (t : ℝ) :
    NilpotentLieBCHGroup L s hnil := (basisHomeomorph e).symm (t • v)

variable (e : Basis ι ℝ L) (v : ι → ℝ)

@[simp] theorem coordinateLine_zero : coordinateLine (hnil := hnil) e v 0 = 1 := by
  apply ext
  change e.equivFun.symm ((0 : ℝ) • v) = 0
  simp only [zero_smul, map_zero]

@[simp] theorem coordinateLine_one :
    coordinateLine (hnil := hnil) e v 1 = (basisHomeomorph e).symm v := by
  simp only [coordinateLine, one_smul]

theorem contMDiff_coordinateLine (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) n (coordinateLine (hnil := hnil) e v) := by
  let := basisChartedSpace (hnil := hnil) e
  exact (contMDiff_basisHomeomorph_symm e n).comp (contMDiff_id.smul contMDiff_const)

theorem rightTranslate_coordinateLine_inv (t u : ℝ) :
    rightTranslate e (coordinateLine (hnil := hnil) e v t)⁻¹ (u • v) = (u - t) • v := by
  change e.equivFun (lieBCH s (e.equivFun.symm (u • v)) (-e.equivFun.symm (t • v))) = _
  rw [map_smul, map_smul, lieBCH_eq_add_of_lie_eq_zero hnil (by simp [smul_lie, lie_smul])]
  simp only [map_add, map_neg, map_smul, LinearEquiv.apply_symm_apply, sub_eq_add_neg, add_smul, neg_smul]

variable [IsScalarTower ℚ ℝ L]

theorem rightVelocity_coordinateLine (t : ℝ) :
    rightVelocity e (coordinateLine (hnil := hnil) e v t) v = v := by
  have hl : HasDerivAt (fun u : ℝ => u • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have hr := ((contDiff_rightTranslate e (coordinateLine (hnil := hnil) e v t)⁻¹ 1).differentiable
    one_ne_zero).differentiableAt (x := t • v) |>.hasFDerivAt
  have hcomp := hr.comp_hasDerivAt t hl
  have heq : rightTranslate e (coordinateLine (hnil := hnil) e v t)⁻¹ ∘ (fun u : ℝ => u • v) =
      fun u : ℝ => (u - t) • v := funext (rightTranslate_coordinateLine_inv e v t)
  rw [heq] at hcomp
  have hd : HasDerivAt (fun u : ℝ => (u - t) • v) v t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const v
  simpa only [rightVelocity, coordinateLine, Homeomorph.apply_symm_apply] using hcomp.unique hd

omit [IsScalarTower ℚ ℝ L] in
theorem mfderiv_coordinateLine (t : ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    mfderiv 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) t 1 = v := by
  let := basisChartedSpace (hnil := hnil) e
  have hm := (contMDiff_coordinateLine (hnil := hnil) e v 1).mdifferentiableAt (x := t) one_ne_zero
  have heq : writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) t (coordinateLine (hnil := hnil) e v) =
      fun u : ℝ => u • v := by
    funext u
    simp [writtenInExtChartAt, coordinateLine]
    rfl
  rw [hm.mfderiv, heq]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change deriv (fun u : ℝ => u • v) t = v
  exact (show HasDerivAt (fun u : ℝ => u • v) v t by
    simpa using (hasDerivAt_id t).smul_const v).deriv

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle NNReal ENNReal

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M)
  (φ : NilpotentLieBCHGroup L s hnil →* NilpotentLieBCHGroup M s hM)
  (A : (ι → ℝ) →L[ℝ] (κ → ℝ)) (hA : homCoordinates e f φ = A)

include hA

theorem linear_hom_basisHomeomorph (g : NilpotentLieBCHGroup L s hnil) :
    basisHomeomorph f (φ g) = A (basisHomeomorph e g) := by
  rw [← homCoordinates_apply e f φ, hA]

theorem contMDiff_linear_hom (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) n φ := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  apply ContMDiff.of_comp_isOpenEmbedding (basisHomeomorph f).isOpenEmbedding
  have hc := A.contDiff.contMDiff.comp (contMDiff_basisHomeomorph (hnil := hnil) e n)
  apply hc.congr
  intro g
  exact linear_hom_basisHomeomorph e f φ A hA g

theorem mfderiv_linear_hom_coordinates (g : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) φ g v = A v := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  have hm := (contMDiff_linear_hom e f φ A hA 1).mdifferentiableAt (x := g) one_ne_zero
  have heq : writtenInExtChartAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) g φ = A := by
    funext x
    simpa only [writtenInExtChartAt, Function.comp_apply, basis_extChartAt_apply,
      basis_extChartAt_symm_apply, homCoordinates] using congrFun hA x
  rw [hm.mfderiv, heq]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, ContinuousLinearMap.fderiv]
  rfl

variable [IsScalarTower ℚ ℝ L] [IsScalarTower ℚ ℝ M]

theorem rightVelocity_linear_hom (g : NilpotentLieBCHGroup L s hnil) :
    (rightVelocity f (φ g)).comp A = A.comp (rightVelocity e g) := by
  have hc : rightTranslate f (φ g⁻¹) ∘ A = A ∘ rightTranslate e g⁻¹ := by
    funext v
    have h := homCoordinates_rightTranslate e f φ g⁻¹ v
    rw [hA] at h
    exact h.symm
  have hi := (contDiff_rightTranslate e g⁻¹ 1).differentiable (by decide)
  have ho := (contDiff_rightTranslate f (φ g⁻¹) 1).differentiable (by decide)
  have hd := congrArg (fun F : (ι → ℝ) → (κ → ℝ) => fderiv ℝ F (basisHomeomorph e g)) hc
  rw [fderiv_comp _ ho.differentiableAt A.differentiableAt,
    fderiv_comp _ A.differentiableAt hi.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at hd
  rw [← linear_hom_basisHomeomorph e f φ A hA, map_inv] at hd
  exact hd

theorem norm_mfderiv_linear_hom_le {C : ℝ}
    (hbound : ∀ w, coordinateL2Norm (A w) ≤ C * coordinateL2Norm w)
    (g : NilpotentLieBCHGroup L s hnil) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := basisChartedSpace (hnil := hM) f
    letI := rightRiemannianBundle (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hM) f
    ∀ v : TangentSpace 𝓘(ℝ, ι → ℝ) g,
      ‖mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) φ g v‖ ≤ C * ‖v‖ := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hM) f
  intro v
  have hv := mfderiv_linear_hom_coordinates e f φ A hA g v
  have hc := congrArg (fun T : (ι → ℝ) →L[ℝ] (κ → ℝ) => T v)
    (rightVelocity_linear_hom e f φ A hA g)
  have hvel := (congrArg (fun w : κ → ℝ => rightVelocity f (φ g) w) hv).trans hc
  calc
    _ = coordinateL2Norm (rightVelocity f (φ g)
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, κ → ℝ) φ g v)) := norm_tangent_eq_coordinateL2Norm f _ _
    _ = coordinateL2Norm (A (rightVelocity e g v)) := congrArg coordinateL2Norm hvel
    _ ≤ C * coordinateL2Norm (rightVelocity e g v) := hbound _
    _ = C * ‖v‖ := congrArg (C * ·) (norm_tangent_eq_coordinateL2Norm e g v).symm

theorem lipschitz_linear_hom {C : ℝ≥0} (hC : 0 < C)
    (hbound : ∀ w, coordinateL2Norm (A w) ≤ C * coordinateL2Norm w) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    LipschitzWith C φ := by
  let := basisChartedSpace (hnil := hnil) e
  let := basisChartedSpace (hnil := hM) f
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hM) f
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  apply riemannianEDist_le_mul_of_mfderiv_bound hC (contMDiff_linear_hom e f φ A hA 1)
  intro g v
  have h := ENNReal.ofReal_le_ofReal (norm_mfderiv_linear_hom_le e f φ A hA hbound g v)
  simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ofReal_norm,
    ENNReal.ofReal_coe_nnreal] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped NNReal

noncomputable def bchLogMetricConstant (s d H : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  ⟨bchBoxCoordinateBound s d H B + 1,
    add_nonneg (bchBoxCoordinateBound_nonneg _ _ _ B.coe_nonneg) zero_le_one⟩

theorem bchLogMetricConstant_pos (s d H : ℕ) (B : ℝ≥0) : 0 < bchLogMetricConstant s d H B := by
  change 0 < bchBoxCoordinateBound s d H B + 1
  have := bchBoxCoordinateBound_nonneg s d H B.coe_nonneg
  linarith

namespace NilpotentLieBCHGroup

open Module Manifold
open scoped Manifold ContDiff Bundle ENNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem edist_coordinates_le_of_near_one (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (B : ℝ≥0) (hB : 1 ≤ B) (g : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card ι) H B
    (C : ℝ≥0∞) * edist 1 g < B →
      edist (basisHomeomorph (hnil := hnil) e 1) (basisHomeomorph e g) ≤ C * edist 1 g := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightMetricSpace (hnil := hnil) e
  let C := bchLogMetricConstant s (Fintype.card ι) H B
  dsimp only
  intro hnear
  apply coordinate_edist_le_of_riemannianEDist_lt (bchLogMetricConstant_pos s (Fintype.card ι) H B)
    (contMDiff_basisHomeomorph e 1) 1 g ?_ hnear
  intro z hz v
  have hznorm : ‖basisHomeomorph e z‖ ≤ B := by
    simpa only [Metric.mem_closedBall, basisHomeomorph_apply, coord_one, map_zero,
      dist_zero_right] using hz
  have hzbox (i) : |e.repr z.coord i| ≤ B := by
    have hi := (norm_le_pi_norm (basisHomeomorph e z) i).trans hznorm
    simpa only [basisHomeomorph_apply, Basis.equivFun_apply, Real.norm_eq_abs] using hi
  have hv := norm_mfderiv_basisHomeomorph_le e c hstructure hc z B hB hzbox v
  have hAC : bchBoxCoordinateBound s (Fintype.card ι) H B ≤ (C : ℝ) := by
    change bchBoxCoordinateBound s (Fintype.card ι) H B ≤ bchBoxCoordinateBound s (Fintype.card ι) H B + 1
    linarith
  have hv' := hv.trans (mul_le_mul_of_nonneg_right hAC (norm_nonneg v))
  simpa only [ENNReal.ofReal_mul C.coe_nonneg, ofReal_norm, ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal hv'

theorem norm_coordinates_le_of_near_one (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (B : ℝ≥0) (hB : 1 ≤ B) (g : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card ι) H B
    (C : ℝ) * dist 1 g < B → ‖basisHomeomorph e g‖ ≤ C * dist 1 g := by
  let := rightMetricSpace (hnil := hnil) e
  let C := bchLogMetricConstant s (Fintype.card ι) H B
  dsimp only
  intro hnear
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB
  have hnearE : (C : ℝ≥0∞) * edist 1 g < B := by
    have h : ENNReal.ofReal ((C : ℝ) * dist 1 g) < ENNReal.ofReal (B : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff hBpos).mpr hnear
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h
    simpa only [edist_dist] using h
  have h := edist_coordinates_le_of_near_one e c hstructure hc B hB g hnearE
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top 1 g)) h
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    basisHomeomorph_apply, coord_one, map_zero, dist_zero_left,
    ENNReal.toReal_ofReal (norm_nonneg _)] using hr

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def bchInverseBoxConstant (s d H : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  (⟨bchBoxCoordinateBound s d H B, bchBoxCoordinateBound_nonneg _ _ _ B.coe_nonneg⟩ + 2 * B) *
    bchLogMetricConstant s d H 1

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dist_coordinates_le_bchInverseBoxConstant
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (B : ℝ≥0) (hB : 1 ≤ B) (g h : NilpotentLieBCHGroup L s hnil)
    (hg : ∀ i, |e.repr g.coord i| ≤ B) (hh : ∀ i, |e.repr h.coord i| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    dist (basisHomeomorph e g) (basisHomeomorph e h) ≤
      bchInverseBoxConstant s (Fintype.card ι) H B * dist g h := by
  let := rightMetricSpace (hnil := hnil) e
  let A := bchBoxCoordinateBound s (Fintype.card ι) H B
  let C := bchLogMetricConstant s (Fintype.card ι) H 1
  have hA : 0 ≤ A := bchBoxCoordinateBound_nonneg _ _ _ B.coe_nonneg
  change dist (basisHomeomorph e g) (basisHomeomorph e h) ≤
    (A + 2 * (B : ℝ)) * (C : ℝ) * dist g h
  by_cases hnear : (C : ℝ) * dist g h < 1
  · let z := h * g⁻¹
    have hdist : dist 1 z = dist g h := by
      simpa only [mul_inv_cancel] using (rightMetricSpace_isometry_mul_right e g⁻¹).dist_eq g h
    have hz : ‖basisHomeomorph e z‖ ≤ (C : ℝ) * dist g h := by
      have hn : (C : ℝ) * dist 1 z < (1 : ℝ≥0) := by simpa only [hdist, NNReal.coe_one] using hnear
      simpa only [hdist] using norm_coordinates_le_of_near_one e c hstructure hc 1 le_rfl z hn
    have hzbox : ∀ i, |basisHomeomorph e z i| ≤ B := by
      intro i
      have hi : |basisHomeomorph e z i| ≤ ‖basisHomeomorph e z‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (basisHomeomorph e z) i
      exact ((hi.trans hz).trans hnear.le).trans hB
    have hzero : basisHomeomorph (hnil := hnil) e 1 = 0 := by
      simp only [basisHomeomorph_apply, coord_one, map_zero]
    have hRzero : rightTranslate e g 0 = basisHomeomorph e g := by
      rw [← hzero, rightTranslate_coordinates, one_mul]
    have hzg : z * g = h := by simp only [z, inv_mul_cancel_right]
    have hLip := (lipschitzOn_rightTranslate_box e c hstructure hc g B hB hg).dist_le_mul
      (basisHomeomorph e z) hzbox 0
      (show ∀ i, |(0 : ι → ℝ) i| ≤ (B : ℝ) by simpa only [Pi.zero_apply, abs_zero] using fun _ : ι => B.coe_nonneg)
    have hfirst : dist (basisHomeomorph e g) (basisHomeomorph e h) ≤ A * ‖basisHomeomorph e z‖ := by
      rw [rightTranslate_coordinates, hzg, hRzero, dist_zero_right] at hLip
      simpa only [NNReal.toReal, dist_comm, A] using hLip
    calc
      _ ≤ A * ‖basisHomeomorph e z‖ := hfirst
      _ ≤ A * ((C : ℝ) * dist g h) := mul_le_mul_of_nonneg_left hz hA
      _ ≤ (A + 2 * (B : ℝ)) * ((C : ℝ) * dist g h) :=
        mul_le_mul_of_nonneg_right (by linarith [B.coe_nonneg]) (by positivity)
      _ = _ := by ring
  · have hdist : dist (basisHomeomorph e g) (basisHomeomorph e h) ≤ 2 * (B : ℝ) := by
      apply (dist_pi_le_iff (by positivity)).mpr
      intro i
      change |e.repr g.coord i - e.repr h.coord i| ≤ _
      exact (abs_sub _ _).trans (by linarith [hg i, hh i])
    calc
      _ ≤ 2 * (B : ℝ) := hdist
      _ ≤ 2 * (B : ℝ) * ((C : ℝ) * dist g h) :=
        le_mul_of_one_le_right (by positivity) (le_of_not_gt hnear)
      _ ≤ (A + 2 * (B : ℝ)) * ((C : ℝ) * dist g h) := by gcongr; linarith
      _ = _ := by ring

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

noncomputable def bchLatticeSeparationRadius (s d H l : ℕ) : ℝ :=
  1 / ((l : ℝ) + 1) / (bchLogMetricConstant s d H 1 : ℝ)

theorem bchLatticeSeparationRadius_pos (s d H l : ℕ) : 0 < bchLatticeSeparationRadius s d H l := by
  have hC : (0 : ℝ) < bchLogMetricConstant s d H 1 := bchLogMetricConstant_pos _ _ _ _
  unfold bchLatticeSeparationRadius
  positivity

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem eq_one_of_subgroup_of_dist_lt (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l)
    (γ : NilpotentLieBCHGroup L s hnil) (hγ : γ ∈ Γ) :
    letI := rightMetricSpace (hnil := hnil) e
    dist 1 γ < bchLatticeSeparationRadius s (Fintype.card ι) H l → γ = 1 := by
  let := rightMetricSpace (hnil := hnil) e
  intro hsmall
  let C := bchLogMetricConstant s (Fintype.card ι) H 1
  have hC : (0 : ℝ) < C := bchLogMetricConstant_pos _ _ _ _
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hscaled : (C : ℝ) * dist 1 γ < 1 / ((l : ℝ) + 1) := by
    have h := (lt_div_iff₀ hC).mp hsmall
    simpa only [mul_comm] using h
  have hunit : 1 / ((l : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hn := norm_coordinates_le_of_near_one e c hstructure hc 1 le_rfl γ (hscaled.trans_le hunit)
  apply eq_one_of_subgroup_grid_of_small_coordinates e Γ l hl hgrid γ hγ
  intro i
  have hi : |e.repr γ.coord i| ≤ ‖basisHomeomorph e γ‖ := by
    simpa only [basisHomeomorph_apply, Basis.equivFun_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (basisHomeomorph e γ) i
  exact ((hi.trans hn).trans_lt hscaled).trans (one_div_lt_one_div_of_lt hl' (by linarith))

theorem latticeSeparationRadius_le_dist (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l)
    (γ : NilpotentLieBCHGroup L s hnil) (hγ : γ ∈ Γ) (hne : γ ≠ 1) :
    letI := rightMetricSpace (hnil := hnil) e
    bchLatticeSeparationRadius s (Fintype.card ι) H l ≤ dist 1 γ := by
  let := rightMetricSpace (hnil := hnil) e
  by_contra! h
  exact hne (eq_one_of_subgroup_of_dist_lt e c hstructure hc Γ l hl hgrid γ hγ h)

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem one_le_bchLogMetricConstant (s d H : ℕ) (B : ℝ≥0) :
    1 ≤ bchLogMetricConstant s d H B := by
  change (1 : ℝ) ≤ bchBoxCoordinateBound s d H B + 1
  linarith [bchBoxCoordinateBound_nonneg s d H B.coe_nonneg]

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dist_coordinates_le_of_near_unit_box
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (g h : NilpotentLieBCHGroup L s hnil) (hg : ∀ i, |e.repr g.coord i| ≤ 1) :
    letI := rightMetricSpace (hnil := hnil) e
    let C := bchLogMetricConstant s (Fintype.card ι) H 1
    (C : ℝ) * dist g h < 1 →
      dist (basisHomeomorph e g) (basisHomeomorph e h) ≤ (C : ℝ) ^ 2 * dist g h := by
  let := rightMetricSpace (hnil := hnil) e
  let C := bchLogMetricConstant s (Fintype.card ι) H 1
  dsimp only
  intro hnear
  let z := h * g⁻¹
  have hdist : dist 1 z = dist g h := by
    simpa only [mul_inv_cancel] using (rightMetricSpace_isometry_mul_right e g⁻¹).dist_eq g h
  have hz : ‖basisHomeomorph e z‖ ≤ (C : ℝ) * dist g h := by
    have hn : (C : ℝ) * dist 1 z < (1 : ℝ≥0) := by simpa only [hdist, NNReal.coe_one] using hnear
    simpa only [hdist] using norm_coordinates_le_of_near_one e c hstructure hc 1 le_rfl z hn
  have hzbox (i) : |basisHomeomorph e z i| ≤ 1 := by
    have hi : |basisHomeomorph e z i| ≤ ‖basisHomeomorph e z‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (basisHomeomorph e z) i
    exact ((hi.trans hz).trans hnear.le)
  have hzero : basisHomeomorph (hnil := hnil) e 1 = 0 := by
    simp only [basisHomeomorph_apply, coord_one, map_zero]
  have hRzero : rightTranslate e g 0 = basisHomeomorph e g := by
    rw [← hzero, rightTranslate_coordinates, one_mul]
  have hzg : z * g = h := by simp only [z, inv_mul_cancel_right]
  have hLip := (lipschitzOn_rightTranslate_box e c hstructure hc g 1 le_rfl hg).dist_le_mul
    (basisHomeomorph e z) hzbox 0 (by simp)
  rw [rightTranslate_coordinates, hzg, hRzero, dist_zero_right] at hLip
  have hAC : bchBoxCoordinateBound s (Fintype.card ι) H 1 ≤ (C : ℝ) := by
    change bchBoxCoordinateBound s (Fintype.card ι) H 1 ≤ bchBoxCoordinateBound s (Fintype.card ι) H 1 + 1
    linarith
  calc
    _ ≤ bchBoxCoordinateBound s (Fintype.card ι) H 1 * ‖basisHomeomorph e z‖ := by
      simpa only [dist_comm, NNReal.toReal] using hLip
    _ ≤ (C : ℝ) * ‖basisHomeomorph e z‖ := mul_le_mul_of_nonneg_right hAC (norm_nonneg _)
    _ ≤ (C : ℝ) * ((C : ℝ) * dist g h) := mul_le_mul_of_nonneg_left hz C.coe_nonneg
    _ = _ := by ring

end NilpotentLieBCHGroup
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Set

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable abbrev quotientMetricSpace (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    MetricSpace (NilpotentLieBCHGroup L s hnil ⧸ Γ) := by
  letI : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  letI := rightMetricSpace (hnil := hnil) e
  letI := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  exact rightCosetMetricSpace Γ hΓ

end Erdos3.NilpotentLieBCHGroup

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]


noncomputable abbrev realificationQuotientMetricSpace (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    MetricSpace ((NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
  NilpotentLieBCHGroup.quotientMetricSpace (e.baseChange ℝ)
    (Γ.map NilpotentLieBCHGroup.realificationHom)
    (NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl houter).1

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

noncomputable def realificationLieHom (φ : L →ₗ⁅ℚ⁆ M) :
    (ℝ ⊗[ℚ] L) →ₗ⁅ℝ⁆ (ℝ ⊗[ℚ] M) where
  toLinearMap := φ.toLinearMap.baseChange ℝ
  map_lie' {x y} := (LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) φ).map_lie x y

@[simp] theorem realificationLieHom_tmul (φ : L →ₗ⁅ℚ⁆ M) (a : ℝ) (x : L) :
    realificationLieHom φ (a ⊗ₜ[ℚ] x) = a ⊗ₜ[ℚ] φ x := rfl

theorem realificationLieHom_basis (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (k : κ) (i : ι) :
    (f.baseChange ℝ).repr (realificationLieHom φ ((e.baseChange ℝ) i)) k =
      (f.repr (φ (e i)) k : ℝ) := by
  simp only [Basis.baseChange_apply, realificationLieHom_tmul, Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

namespace NilpotentLieBCHGroup

variable {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

noncomputable def realificationMap (φ : L →ₗ⁅ℚ⁆ M) :
    NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) →*
      NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) t (realification_lowerCentralSeries_eq_bot hM) :=
  mapReal (realificationLieHom φ)

theorem realificationMap_realificationHom_ofSteps (φ : L →ₗ⁅ℚ⁆ M)
    (g : NilpotentLieBCHGroup L s hnil) :
    realificationMap (hnil := hnil) (hM := hM) φ (realificationHom g) =
      realificationHom (mapOfSteps (hM := hM) φ g) := by
  apply ext
  rfl

theorem realificationMap_subgroup (φ : L →ₗ⁅ℚ⁆ M)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (Λ : Subgroup (NilpotentLieBCHGroup M t hM)) (hφ : Γ ≤ Λ.comap (mapOfSteps φ)) :
    Γ.map realificationHom ≤ (Λ.map realificationHom).comap
      (realificationMap (hnil := hnil) (hM := hM) φ) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  change realificationMap (hnil := hnil) (hM := hM) φ (realificationHom y) ∈ Λ.map realificationHom
  rw [realificationMap_realificationHom_ofSteps (hM := hM)]
  exact Subgroup.mem_map.mpr ⟨mapOfSteps φ y, hφ hy, rfl⟩

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

def coordinateLipschitzBound (m n : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  ((m : ℝ≥0) + n + 1) * (B + 1)

theorem coordinateLipschitzBound_pos (m n : ℕ) (B : ℝ≥0) :
    0 < coordinateLipschitzBound m n B := by
  unfold coordinateLipschitzBound
  positivity

theorem coordinateLipschitzBound_le_exp (m n : ℕ) (B : ℝ≥0) {p : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hn : (n : ℝ) ≤ p)
    (hB : (B : ℝ) ≤ Real.exp p) :
    (coordinateLipschitzBound m n B : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
  have hdim : (m : ℝ) + n + 1 ≤ Real.exp (2 * p) := by
    linarith [Real.add_one_le_exp (2 * p)]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hheight : (B : ℝ) + 1 ≤ Real.exp (p + 1) := by
    calc
      _ ≤ Real.exp p * 2 := by linarith [Real.one_le_exp_iff.mpr hp]
      _ ≤ Real.exp p * Real.exp 1 := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg _)
      _ = Real.exp (p + 1) := (Real.exp_add _ _).symm
  change ((m : ℝ) + n + 1) * ((B : ℝ) + 1) ≤ _
  calc
    _ ≤ Real.exp (2 * p) * Real.exp (p + 1) :=
      mul_le_mul hdim hheight (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (3 * p + 1) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((p + 2) ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])

namespace NilpotentLieBCHGroup

open Module

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

variable (e : Basis ι ℝ L) (f : Basis κ ℝ M) (φ : L →ₗ⁅ℝ⁆ M)

theorem lipschitz_mapReal_of_entry_bound (B : ℝ≥0)
    (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    letI := rightMetricSpace (hnil := hM) f
    LipschitzWith (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B)
      (mapReal (hnil := hnil) (hM := hM) φ) := by
  apply lipschitz_mapReal_of_coordinate_bound e f φ (coordinateLipschitzBound_pos _ _ _)
  intro w
  exact basisCoordinateMap_L2_bound e f φ.toLinearMap B B.coe_nonneg hφ w

variable (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
  (Λ : Subgroup (NilpotentLieBCHGroup M t hM))
  (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
  (hΛ : IsClosed (Λ : Set (NilpotentLieBCHGroup M t hM)))
  (hmap : Γ ≤ Λ.comap (mapReal φ))

theorem lipschitz_quotient_mapReal_of_entry_bound (B : ℝ≥0)
    (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B) :
    letI := quotientMetricSpace e Γ hΓ
    letI := quotientMetricSpace f Λ hΛ
    LipschitzWith (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B)
      (cosetMap Γ Λ (mapReal φ) hmap) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let : FiniteDimensional ℝ M := f.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace (hnil := hM) f
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hM) f
  exact lipschitz_cosetMap Γ Λ hΓ hΛ (mapReal φ) hmap
    (lipschitz_mapReal_of_entry_bound e f φ B hφ)

end NilpotentLieBCHGroup

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

section Distance

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def basisQuotientDist (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (x y : _ ⧸ Γ) : ℝ :=
  letI := quotientMetricSpace e Γ hΓ
  dist x y

end Distance

section Map

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [LieRing M] [LieAlgebra ℚ M] [LieAlgebra ℝ M] [IsScalarTower ℚ ℝ M]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

theorem basisQuotientDist_mapReal_le (e : Basis ι ℝ L) (f : Basis κ ℝ M)
    (φ : L →ₗ⁅ℝ⁆ M) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (Λ : Subgroup (NilpotentLieBCHGroup M s hM))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (hΛ : IsClosed (Λ : Set (NilpotentLieBCHGroup M s hM)))
    (hmap : Γ ≤ Λ.comap (mapReal φ)) (B : ℝ≥0) (hφ : ∀ k i, |f.repr (φ (e i)) k| ≤ B)
    (x y : _ ⧸ Γ) :
    basisQuotientDist f Λ hΛ (cosetMap Γ Λ (mapReal φ) hmap x) (cosetMap Γ Λ (mapReal φ) hmap y) ≤
      coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B * basisQuotientDist e Γ hΓ x y := by
  let := quotientMetricSpace e Γ hΓ
  let := quotientMetricSpace f Λ hΛ
  exact (lipschitz_quotient_mapReal_of_entry_bound e f φ Γ Λ hΓ hΛ hmap B hφ).dist_le_mul x y

end Map

section BasisChange

variable {ι κ L : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

omit [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L] in
@[simp] theorem mapReal_id (x : NilpotentLieBCHGroup L s hnil) :
    mapReal (hM := hnil) (LieHom.id : L →ₗ⁅ℝ⁆ L) x = x := rfl

theorem basisQuotientDist_change_le (e : Basis ι ℝ L) (f : Basis κ ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil)))
    (B : ℝ≥0) (hB : ∀ k i, |f.repr (e i) k| ≤ B) (x y : _ ⧸ Γ) :
    basisQuotientDist f Γ hΓ x y ≤
      coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) B * basisQuotientDist e Γ hΓ x y := by
  have hmap : Γ ≤ Γ.comap (mapReal (LieHom.id : L →ₗ⁅ℝ⁆ L)) := by
    intro g hg
    simpa only [Subgroup.mem_comap, mapReal_id] using hg
  have heq : cosetMap Γ Γ (mapReal (LieHom.id : L →ₗ⁅ℝ⁆ L)) hmap = id := by
    funext z
    induction z using Quotient.inductionOn with
    | h z => rfl
  simpa only [heq, id_eq] using
    basisQuotientDist_mapReal_le e f LieHom.id Γ Γ hΓ hΓ hmap B hB x y

end BasisChange

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (a : NilpotentLieBCHGroup L s hnil)

theorem lipschitz_conjugation_of_basis_bound (B : ℝ≥0)
    (hB : ∀ i k, |e.repr (a * (⟨e i⟩ : NilpotentLieBCHGroup L s hnil) * a⁻¹).coord k| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    LipschitzWith (coordinateLipschitzBound (Fintype.card ι) (Fintype.card ι) B)
      (MulAut.conj a) := by
  classical
  apply lipschitz_linear_hom e e (MulAut.conj a).toMonoidHom (conjugationLinearMap e a)
    (homCoordinates_conjugation_eq e a) (coordinateLipschitzBound_pos _ _ _)
  intro v
  apply coordinateLinearMap_L2_bound _ B B.coe_nonneg
  intro k i
  rw [conjugationLinearMap_basis]
  exact hB i k

theorem lipschitz_mul_left_of_basis_bound (B : ℝ≥0)
    (hB : ∀ i k, |e.repr (a * (⟨e i⟩ : NilpotentLieBCHGroup L s hnil) * a⁻¹).coord k| ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    LipschitzWith (coordinateLipschitzBound (Fintype.card ι) (Fintype.card ι) B)
      (fun x => a * x) := by
  let := rightMetricSpace (hnil := hnil) e
  have h := (rightMetricSpace_isometry_mul_right e a).lipschitz.comp
    (lipschitz_conjugation_of_basis_bound e a B hB)
  simpa only [one_mul, Function.comp_def, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct NNReal

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {s t : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M t = ⊥}

variable (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)

variable (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
  (Λ : Subgroup (NilpotentLieBCHGroup M t hM)) (hφ : Γ ≤ Λ.comap (mapOfSteps φ))

theorem lipschitz_realificationMap_quotient (l m : ℕ) (hl : 0 < l) (hm : 0 < m)
    (hΓ : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hΛ : bchSubgroupCoordinates f Λ ⊆ denominatorGrid m)
    (H : ℕ) (hH : ∀ k i, RationalHeightLE (f.repr (φ (e i)) k) H) :
    letI := realificationQuotientMetricSpace e Γ l hl hΓ
    letI := realificationQuotientMetricSpace f Λ m hm hΛ
    LipschitzWith (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) H)
      (cosetMap (Γ.map realificationHom) (Λ.map realificationHom)
        (realificationMap (hnil := hnil) (hM := hM) φ)
        (realificationMap_subgroup φ Γ Λ hφ)) := by
  apply lipschitz_quotient_mapReal_of_entry_bound (e.baseChange ℝ) (f.baseChange ℝ)
    (realificationLieHom φ) (Γ.map realificationHom) (Λ.map realificationHom)
    (realification_subgroup_closed_discrete e Γ l hl hΓ).1
    (realification_subgroup_closed_discrete f Λ m hm hΛ).1
    (realificationMap_subgroup φ Γ Λ hφ) H
  intro k i
  rw [realificationLieHom_basis]
  exact (hH k i).abs_real_le

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem quotient_dist_eq_on_ball_of_lattice_grid
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ (C : ℝ≥0), 0 < C → ∀ z : NilpotentLieBCHGroup L s hnil,
      LipschitzWith C (fun x => z⁻¹ * x) →
      letI := quotientMetricSpace e Γ hΓ
      ∀ {x y : NilpotentLieBCHGroup L s hnil},
        dist x z ≤ bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * C) →
        dist y z ≤ bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * C) →
        dist (QuotientGroup.mk x : _ ⧸ Γ) (QuotientGroup.mk y) = dist x y := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  intro C hC z hleft
  have hC' : (0 : ℝ) < C := hC
  have hgap := fun γ hγ hne => latticeSeparationRadius_le_dist e c hstructure hc Γ l hl hgrid γ hγ hne
  apply quotient_dist_eq_of_separated_ball Γ hΓ z _
  apply separated_ball_of_lipschitz_left Γ hC hgap ?_ z hleft
  have heq : 4 * (bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * (C : ℝ))) * C =
      bchLatticeSeparationRadius s (Fintype.card ι) H l := by
    field_simp
  exact heq.le

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Set
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem ball_subset_quotient_coordinate_image
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ C : ℝ≥0, 0 < C → ∀ z : NilpotentLieBCHGroup L s hnil,
      LipschitzWith C (fun x => z⁻¹ * x) → ∀ r : ℝ, 0 < r → r ≤ 1 →
        letI := quotientMetricSpace e Γ hΓ
        let M := C * (bchLogMetricConstant s (Fintype.card ι) H 1) ^ 2
        let q := fun u => (QuotientGroup.mk (z * (basisHomeomorph e).symm u) : _ ⧸ Γ)
        ∀ v : ι → ℝ, (∀ i, |v i| ≤ 3 * r / 4) →
          Metric.ball (q v) (r / (4 * (M : ℝ))) ⊆ q '' {u | ∀ i, |u i| < r} := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  intro C hC z hleft r hr hr1
  let := quotientMetricSpace e Γ hΓ
  dsimp only
  intro v hv x hx
  let C₀ := bchLogMetricConstant s (Fintype.card ι) H 1
  let M : ℝ≥0 := C * C₀ ^ 2
  have hC' : (0 : ℝ) < C := hC
  have hC₀ : (1 : ℝ) ≤ C₀ := one_le_bchLogMetricConstant _ _ _ _
  have hM : (0 : ℝ) < M := by
    change 0 < (C : ℝ) * (C₀ : ℝ) ^ 2
    positivity
  obtain ⟨g, hg, hquot⟩ := rightCosetMetricSpace_exists_lift Γ hΓ
    (z * (basisHomeomorph e).symm v) (r / (4 * (M : ℝ))) x hx
  let a := (basisHomeomorph (hnil := hnil) e).symm v
  let b := z⁻¹ * g
  have hab : dist a b ≤ (C : ℝ) * dist g (z * a) := by
    have ht := hleft.dist_le_mul (z * a) g
    simpa only [inv_mul_cancel_left, dist_comm] using ht
  have hsmall : (C₀ : ℝ) ^ 2 * dist a b < r / 4 := by
    calc
      _ ≤ (C₀ : ℝ) ^ 2 * ((C : ℝ) * dist g (z * a)) :=
        mul_le_mul_of_nonneg_left hab (sq_nonneg _)
      _ = (M : ℝ) * dist g (z * a) := by simp only [M, NNReal.coe_mul, NNReal.coe_pow]; ring
      _ < r / 4 := by
        have ht := (lt_div_iff₀ (by positivity : 0 < 4 * (M : ℝ))).mp hg
        apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        nlinarith
  have hnear : (C₀ : ℝ) * dist a b < 1 := by
    have hsq : (C₀ : ℝ) ≤ (C₀ : ℝ) ^ 2 := by nlinarith
    have ht := (mul_le_mul_of_nonneg_right hsq (dist_nonneg (x := a) (y := b))).trans_lt hsmall
    linarith
  have ha (i) : |e.repr a.coord i| ≤ 1 := by
    change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph e).symm v) i| ≤ 1
    rw [Homeomorph.apply_symm_apply]
    linarith [hv i]
  have hcoords := dist_coordinates_le_of_near_unit_box e c hstructure hc a b ha hnear
  have hav : basisHomeomorph e a = v := Homeomorph.apply_symm_apply _ v
  rw [hav] at hcoords
  have hu : ∀ i, |basisHomeomorph e b i| < r := by
    intro i
    have hi := dist_le_pi_dist (basisHomeomorph e a) (basisHomeomorph e b) i
    rw [hav, Real.dist_eq] at hi
    have hb := abs_sub_abs_le_abs_sub (basisHomeomorph e b i) (v i)
    rw [abs_sub_comm] at hb
    have ht := (hi.trans hcoords).trans_lt hsmall
    linarith [hv i]
  refine ⟨basisHomeomorph e b, hu, ?_⟩
  change (QuotientGroup.mk (z * (basisHomeomorph e).symm (basisHomeomorph e b)) : _ ⧸ Γ) = x
  rw [Homeomorph.symm_apply_apply]
  simpa only [b, mul_inv_cancel_left] using hquot

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem lipschitz_quotient_chartCutoff
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ C : ℝ≥0, 0 < C → ∀ z : NilpotentLieBCHGroup L s hnil,
      LipschitzWith C (fun x => z⁻¹ * x) → ∀ r : ℝ≥0, 0 < r → r ≤ 1 →
        letI := quotientMetricSpace e Γ hΓ
        ∀ φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ),
          (∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v)) →
          φ.source = {v | ∀ i, |v i| < (r : ℝ)} →
          ∀ (ψ : (ι → ℝ) → ℝ) (A K : ℝ≥0),
            (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) →
            (∀ v, (∃ i, 3 * (r : ℝ) / 4 ≤ |v i|) → ψ v = 0) →
            LipschitzWith A ψ → LipschitzOnWith K φ.symm φ.target →
            LipschitzWith (A * K + 1 / (r / (4 * (C * bchLogMetricConstant s (Fintype.card ι) H 1 ^ 2))))
              (chartCutoff φ ψ) := by
  let := rightMetricSpace (hnil := hnil) e
  intro C hC z hleft r hr hr1
  let := quotientMetricSpace e Γ hΓ
  intro φ hφ hsource ψ A K hψ hzero hLip hInv
  let M := C * bchLogMetricConstant s (Fintype.card ι) H 1 ^ 2
  let δ : ℝ≥0 := r / (4 * M)
  have hδ : 0 < δ := by
    exact div_pos hr (mul_pos (by norm_num) (mul_pos hC (pow_pos (bchLogMetricConstant_pos _ _ _ _) _)))
  apply lipschitz_chartCutoff φ ψ A K δ hδ hψ hLip hInv
  intro x hx hn y hy
  have hv (i) : |φ.symm x i| ≤ 3 * (r : ℝ) / 4 := by
    by_contra! hi
    exact hn (hzero _ ⟨i, hi.le⟩)
  have hball := ball_subset_quotient_coordinate_image e c hstructure hc Γ hΓ C hC z hleft
    r hr hr1 (φ.symm x) hv
  have heqx : (QuotientGroup.mk (z * (basisHomeomorph e).symm (φ.symm x)) : _ ⧸ Γ) = x :=
    (hφ _).symm.trans (φ.right_inv hx)
  dsimp only at hball
  rw [heqx] at hball
  by_contra! hd
  have hyball : y ∈ Metric.ball x ((r : ℝ) / (4 * (M : ℝ))) := by
    simpa only [Metric.mem_ball, dist_comm, δ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat] using hd
  obtain ⟨u, hu, heq⟩ := hball hyball
  apply hy
  have hus : u ∈ φ.source := by rwa [hsource]
  have hym : φ u = y := (hφ u).trans heq
  exact hym ▸ φ.map_source hus

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal Manifold ContDiff

variable {ι κ L : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_smooth_quotient_chart_partition
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ C : ℝ≥0, 0 < C → ∀ centers : κ → NilpotentLieBCHGroup L s hnil,
      (∀ j, LipschitzWith C (fun x => (centers j)⁻¹ * x)) →
      ∀ r : ℝ≥0, 0 < r → r ≤ 1 →
        letI := quotientMetricSpace e Γ hΓ
        letI := basisChartedSpace (hnil := hnil) e
        ∀ (φ : κ → OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ)) (K : ℝ≥0),
          (∀ j v, φ j v = QuotientGroup.mk (centers j * (basisHomeomorph e).symm v)) →
          (∀ j, (φ j).source = {v | ∀ i, |v i| < (r : ℝ)}) →
          (∀ j, LipschitzOnWith K (φ j).symm (φ j).target) →
          (∀ x, ∃ j v, (∀ i, |v i| ≤ (r : ℝ) / 2) ∧ φ j v = x) →
          ∀ (ψ : (ι → ℝ) → ℝ) (A : ℝ≥0), ContDiff ℝ ∞ ψ →
            (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) →
            (∀ v, (∀ i, |v i| ≤ (r : ℝ) / 2) → ψ v = 1) →
            (∀ v, (∃ i, 3 * (r : ℝ) / 4 ≤ |v i|) → ψ v = 0) → LipschitzWith A ψ →
            let Q := (Fintype.card κ + 1) *
              (A * K + 1 / (r / (4 * (C * bchLogMetricConstant s (Fintype.card ι) H 1 ^ 2))))
            ∃ f : κ → (_ ⧸ Γ) → ℝ,
              (∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) ∧ (∀ x, ∑ j, f j x = 1) ∧
              (∀ j, HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (φ j).target) ∧
              (∀ j, ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞
                (fun g : NilpotentLieBCHGroup L s hnil => f j (QuotientGroup.mk g))) ∧
              (∀ j, LipschitzWith Q (f j)) ∧
              (∀ j, tsupport (f j) ⊆ φ j '' Metric.closedBall 0 (3 * (r : ℝ) / 4)) := by
  let := rightMetricSpace (hnil := hnil) e
  intro C hC centers hleft r hr hr1
  let := quotientMetricSpace e Γ hΓ
  let := basisChartedSpace (hnil := hnil) e
  intro φ K hφ hsource hInv hcover ψ A hsmooth hrange hone hzero hLip
  dsimp only
  let g := fun j => chartCutoff (φ j) ψ
  have hgpos (j) (x) : 0 ≤ g j x := (chartCutoff_range (φ j) ψ hrange x).1
  have hgrange (j) (x) : 0 ≤ g j x ∧ g j x ≤ 1 := chartCutoff_range (φ j) ψ hrange x
  have hgcover (x) : ∃ j, g j x = 1 := by
    obtain ⟨j, v, hv, rfl⟩ := hcover x
    exact ⟨j, boxChartCutoff_eq_one (φ j) ψ hr (hsource j) hone v hv⟩
  have hgsupport (j) : HasCompactSupport (g j) ∧ tsupport (g j) ⊆ (φ j).target :=
    boxChartCutoff_support (φ j) ψ hr (hsource j) hzero
  have hgsmooth (j) : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x : NilpotentLieBCHGroup L s hnil => g j (QuotientGroup.mk x)) :=
    contMDiff_quotient_chartCutoff e Γ (centers j) (φ j) (hφ j) ψ hsmooth (hgsupport j).2
  have hgLip (j) := lipschitz_quotient_chartCutoff e c hstructure hc Γ hΓ C hC
    (centers j) (hleft j) r hr hr1 (φ j) (hφ j) (hsource j) ψ A K hrange hzero hLip (hInv j)
  refine ⟨normalizedCutoffs g, normalizedCutoffs_range g hgpos hgcover,
    sum_normalizedCutoffs g hgpos hgcover, ?_, ?_, ?_, ?_⟩
  · intro j
    have hs := tsupport_normalizedCutoffs_subset g j
    exact ⟨(hgsupport j).1.of_isClosed_subset isClosed_closure hs, hs.trans (hgsupport j).2⟩
  · exact fun j => contMDiff_normalizedCutoffs_comp g QuotientGroup.mk hgsmooth hgpos hgcover j
  · exact fun j => lipschitz_normalizedCutoffs g _ hgLip hgrange hgcover j
  · intro j
    exact (tsupport_normalizedCutoffs_subset g j).trans
      (tsupport_chartCutoff_subset (φ j) ψ (isCompact_closedBall _ _)
        (closedBox_subset_chart_source (φ j) hr (hsource j))
        (support_subset_box_of_cutoff ψ hr hzero))

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Manifold MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (v : ι → ℝ)

theorem norm_mfderiv_coordinateLine (t : ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) t 1‖ = coordinateL2Norm v := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  have hv := (congrArg (fun w : ι → ℝ => rightVelocity e (coordinateLine (hnil := hnil) e v t) w)
    (mfderiv_coordinateLine (hnil := hnil) e v t)).trans (rightVelocity_coordinateLine e v t)
  exact (norm_tangent_eq_coordinateL2Norm e (coordinateLine (hnil := hnil) e v t) _).trans
    (congrArg coordinateL2Norm hv)

theorem enorm_mfderiv_coordinateLine (t : ℝ) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) t 1‖ₑ =
      ENNReal.ofReal (coordinateL2Norm v) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  rw [← ofReal_norm]
  exact congrArg ENNReal.ofReal (norm_mfderiv_coordinateLine e v t)

theorem pathELength_coordinateLine :
    letI := basisChartedSpace (hnil := hnil) e
    letI := rightRiemannianBundle (hnil := hnil) e
    pathELength 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) 0 1 =
      ENNReal.ofReal (coordinateL2Norm v) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have hf : (fun t : ℝ => ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, ι → ℝ) (coordinateLine (hnil := hnil) e v) t 1‖ₑ) =
      fun _ => ENNReal.ofReal (coordinateL2Norm v) :=
    funext (enorm_mfderiv_coordinateLine e v)
  rw [hf]
  simp

theorem dist_one_le_coordinateL2Norm (g : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    dist 1 g ≤ coordinateL2Norm (basisHomeomorph e g) := by
  let := basisChartedSpace (hnil := hnil) e
  let := rightRiemannianBundle (hnil := hnil) e
  let := rightMetricSpace (hnil := hnil) e
  have hedist : edist 1 g ≤ ENNReal.ofReal (coordinateL2Norm (basisHomeomorph e g)) := by
    apply (riemannianEDist_le_pathELength
      (contMDiff_coordinateLine e (basisHomeomorph e g) 1).contMDiffOn
      (coordinateLine_zero e _) (by simp only [coordinateLine_one, Homeomorph.symm_apply_apply])
      zero_le_one).trans_eq
    exact pathELength_coordinateLine e _
  rw [dist_edist]
  exact (ENNReal.toReal_mono (by simp) hedist).trans_eq
    (ENNReal.toReal_ofReal (coordinateL2Norm_nonneg _))

theorem dist_le_coordinateL2Norm_mul_inv (x y : NilpotentLieBCHGroup L s hnil) :
    letI := rightMetricSpace (hnil := hnil) e
    dist x y ≤ coordinateL2Norm (basisHomeomorph e (x * y⁻¹)) := by
  let := rightMetricSpace (hnil := hnil) e
  let := rightMetricSpace_isIsometricSMul (hnil := hnil) e
  rw [← dist_mul_right x y y⁻¹, mul_inv_cancel, dist_comm]
  exact dist_one_le_coordinateL2Norm e (x * y⁻¹)

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped NNReal

noncomputable def bchBoxMetricConstant (s d H : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  ⟨(d + 1) * bchBoxCoordinateBound s d H B,
    mul_nonneg (by positivity) (bchBoxCoordinateBound_nonneg s d H B.coe_nonneg)⟩

namespace NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) {H : ℕ}
  (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
  (hc : ∀ i j k, RationalHeightLE (c i j k) H)

include hstructure hc

theorem dist_le_bchBoxMetricConstant (B : ℝ≥0) (hB : 1 ≤ B) {δ : ℝ} (hδ : 0 ≤ δ)
    (x y : NilpotentLieBCHGroup L s hnil)
    (hx : ∀ i, |e.repr x.coord i| ≤ B) (hy : ∀ i, |e.repr y.coord i| ≤ B)
    (hxy : ∀ i, |e.repr x.coord i - e.repr y.coord i| ≤ δ) :
    letI := rightMetricSpace (hnil := hnil) e
    dist x y ≤ bchBoxMetricConstant s (Fintype.card ι) H B * δ := by
  let := rightMetricSpace (hnil := hnil) e
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hcoord (i : ι) : |basisHomeomorph e (x * y⁻¹) i| ≤
      bchBoxCoordinateBound s (Fintype.card ι) H B * δ :=
    lieBCH_sub_coordinates_bound e c hstructure hc hnil x.coord y.coord hBr hδ hx hy hxy i
  calc
    _ ≤ coordinateL2Norm (basisHomeomorph e (x * y⁻¹)) := dist_le_coordinateL2Norm_mul_inv e x y
    _ ≤ (Fintype.card ι + 1) * (bchBoxCoordinateBound s (Fintype.card ι) H B * δ) :=
      coordinateL2Norm_le_card_bound _
        (mul_nonneg (bchBoxCoordinateBound_nonneg s _ H B.coe_nonneg) hδ) hcoord
    _ = _ := by change _ = ((Fintype.card ι + 1) * bchBoxCoordinateBound s (Fintype.card ι) H B) * δ; ring

theorem lipschitzOn_basisHomeomorph_symm_box (B : ℝ≥0) (hB : 1 ≤ B) :
    letI := rightMetricSpace (hnil := hnil) e
    LipschitzOnWith (bchBoxMetricConstant s (Fintype.card ι) H B)
      (basisHomeomorph (hnil := hnil) e).symm {v | ∀ i, |v i| ≤ B} := by
  let := rightMetricSpace (hnil := hnil) e
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  apply dist_le_bchBoxMetricConstant e c hstructure hc B hB dist_nonneg
  · intro i
    change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm v) i| ≤ _
    simpa only [Homeomorph.apply_symm_apply] using hv i
  · intro i
    change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm w) i| ≤ _
    simpa only [Homeomorph.apply_symm_apply] using hw i
  · intro i
    change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm v) i -
      basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm w) i| ≤ _
    simpa only [Homeomorph.apply_symm_apply, Real.dist_eq] using dist_le_pi_dist v w i

end NilpotentLieBCHGroup
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_bchBoxMetricConstant_exp_bound (s r : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H : ℕ) (B : ℝ≥0) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (B : ℝ) ≤ Real.exp ((p + 2) ^ r) →
      (bchBoxMetricConstant s d H B : ℝ) ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hheight⟩ := exists_bchCoordinateHeight_exp_budget s
  let D := C + 2 * s + r + 10
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro d H B p hp hd hH hB
  let t : ℝ := p + D
  have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast (show 3 ≤ D by dsimp [D]; omega)
  have ht : 3 ≤ t := by dsimp [t]; linarith
  have hp2 : p + 2 ≤ t := by dsimp [t]; linarith
  have hd1 : (d : ℝ) + 1 ≤ t := by dsimp [t]; linarith
  have hs1 : (s : ℝ) + 1 ≤ t := by
    have h : (s : ℝ) + 1 ≤ D := by exact_mod_cast (show s + 1 ≤ D by dsimp [D]; omega)
    dsimp [t]
    linarith
  have hbase : 2 * (d : ℝ) + 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have hpoly : ((d : ℝ) + 1) * (((s : ℝ) + 1) * (2 * d + 1) ^ s) * (2 * d) * s ≤
      t ^ (2 * s + 5) := by
    calc
      _ ≤ t * (t * (t ^ 2) ^ s) * t ^ 2 * t := by
        gcongr <;> linarith
      _ = _ := by rw [← pow_mul, pow_add]; ring
  have hpolyexp : ((d : ℝ) + 1) * (((s : ℝ) + 1) * (2 * d + 1) ^ s) * (2 * d) * s ≤
      Real.exp (t ^ (D - 1)) := by
    apply hpoly.trans
    apply (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t)
      (by dsimp [D]; omega : 2 * s + 5 ≤ D - 1)).trans
    linarith [Real.add_one_le_exp (t ^ (D - 1))]
  have hcoef : (bchCoordinateHeight s d H : ℝ) ≤ Real.exp (t ^ (D - 1)) := by
    apply (hheight d H p hp hd hH).trans
    apply Real.exp_le_exp.mpr
    have hCD : (C : ℝ) ≤ D := by exact_mod_cast (show C ≤ D by dsimp [D]; omega)
    apply (pow_le_pow_left₀ (by positivity) (show p + C ≤ t by dsimp [t]; linarith) C).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega)
  have hlength : ((s * (2 * d + 1) : ℕ) : ℝ) ≤ t ^ 3 := by
    push_cast
    calc
      _ ≤ t * t ^ 2 := mul_le_mul (by linarith) hbase (by positivity) (by linarith)
      _ = _ := by ring
  have hinput : (B : ℝ) ^ (s * (2 * d + 1)) ≤ Real.exp (t ^ (D - 1)) := by
    calc
      _ ≤ (Real.exp ((p + 2) ^ r)) ^ (s * (2 * d + 1)) :=
        pow_le_pow_left₀ B.coe_nonneg hB _
      _ = Real.exp (((s * (2 * d + 1) : ℕ) : ℝ) * (p + 2) ^ r) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (t ^ 3 * t ^ r) := Real.exp_le_exp.mpr
        (mul_le_mul hlength (pow_le_pow_left₀ (by linarith) hp2 r) (by positivity) (by positivity))
      _ = Real.exp (t ^ (r + 3)) := by rw [← pow_add, Nat.add_comm 3 r]
      _ ≤ Real.exp (t ^ (D - 1)) := Real.exp_le_exp.mpr
        (pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega))
  change ((d : ℝ) + 1) * bchBoxCoordinateBound s d H B ≤ _
  unfold bchBoxCoordinateBound
  push_cast
  calc
    _ = (((d : ℝ) + 1) * (((s : ℝ) + 1) * (2 * d + 1) ^ s) * (2 * d) * s) *
        bchCoordinateHeight s d H * (B : ℝ) ^ (s * (2 * d + 1)) := by ring
    _ ≤ Real.exp (t ^ (D - 1)) * Real.exp (t ^ (D - 1)) * Real.exp (t ^ (D - 1)) :=
      mul_le_mul (mul_le_mul hpolyexp hcoef (by positivity) (by positivity)) hinput
        (by positivity) (by positivity)
    _ = Real.exp (3 * t ^ (D - 1)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (t ^ D) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ t * t ^ (D - 1) := mul_le_mul_of_nonneg_right ht (by positivity)
        _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by dsimp [D]; omega : 1 ≤ D)]
    _ = _ := rfl

end Erdos3

end

section

namespace Erdos3

noncomputable def bchInjectivityRadius (s d H l : ℕ) : ℝ :=
  1 / (4 * ((l : ℝ) + 1) * (bchBoxCoordinateBound s d H 1 + 1))

theorem bchInjectivityRadius_pos (s d H l : ℕ) : 0 < bchInjectivityRadius s d H l := by
  have := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  unfold bchInjectivityRadius
  positivity

theorem bchInjectivityRadius_le_one (s d H l : ℕ) : bchInjectivityRadius s d H l ≤ 1 := by
  have hA := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  unfold bchInjectivityRadius
  apply (div_le_one (by positivity)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

theorem bchInjectivityRadius_separation (s d H l : ℕ) (hl : 0 < l) :
    bchBoxCoordinateBound s d H 1 * (2 * bchInjectivityRadius s d H l) < 1 / (l : ℝ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (0 : ℝ) < l + 1 := by positivity
  have hA := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  have hA1 : 0 < bchBoxCoordinateBound s d H 1 + 1 := by linarith
  have hr := bchInjectivityRadius_pos s d H l
  calc
    _ ≤ (bchBoxCoordinateBound s d H 1 + 1) * (2 * bchInjectivityRadius s d H l) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / (2 * ((l : ℝ) + 1)) := by
      unfold bchInjectivityRadius
      field_simp
      ring
    _ < 1 / (l : ℝ) := one_div_lt_one_div_of_lt hl' (by linarith)

namespace NilpotentLieBCHGroup

open Module

theorem quotient_coordinate_injOn
    {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
    [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L]
    {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)
    (z : NilpotentLieBCHGroup L s hnil) :
    Set.InjOn (fun v : ι → ℝ => (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ))
      {v | ∀ i, |v i| ≤ bchInjectivityRadius s (Fintype.card ι) H l} :=
  quotient_coordinate_injOn_of_radius e c hstructure hc Γ l hl hgrid
    (bchInjectivityRadius_pos _ _ _ _).le (bchInjectivityRadius_le_one _ _ _ _)
    (bchInjectivityRadius_separation _ _ _ _ hl) z

end NilpotentLieBCHGroup

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_bch_partition_input_exp_bound (s a C₀ : ℕ) (hC₀ : 2 ≤ C₀) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d H : ℕ) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      let B : ℝ≥0 := ⟨Real.exp ((p + C₀) ^ C₀), Real.exp_nonneg _⟩
      (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      (bchBoxMetricConstant s d H B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
      Real.exp ((p + 2) ^ a) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C₁, hC₁, hchart⟩ := exists_bchBoxMetricConstant_exp_bound s C₀
  let C := C₀ + C₁ + a + 4
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  intro d H p hp hd hH
  dsimp only
  have hBp := shifted_power_self_mono (C := C₀) (D := C) hp
    (by omega) (by dsimp [C]; omega)
  refine ⟨Real.exp_le_exp.mpr hBp, ?_, ?_⟩
  · have hKr := hchart d H ⟨Real.exp ((p + C₀) ^ C₀), Real.exp_nonneg _⟩ (p + C₀)
      (by positivity) (hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) C₀]))
      (hH.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C₀])))
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) C₀))
    apply hKr.trans
    apply Real.exp_le_exp.mpr
    have hbase : p + C₀ + C₁ ≤ p + C := by
      have h : (C₀ : ℝ) + C₁ ≤ C := by
        exact_mod_cast (show C₀ + C₁ ≤ C by dsimp [C]; omega)
      linarith
    apply (pow_le_pow_left₀ (by positivity) hbase C₁).trans
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  · apply Real.exp_le_exp.mpr
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    apply (pow_le_pow_left₀ (by linarith) (show p + 2 ≤ p + C by linarith) a).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)

end Erdos3

end

section

namespace Erdos3

theorem inverse_radius_product_exp_bound {A l q : ℝ} (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hAq : A ≤ Real.exp q) (hlq : l ≤ Real.exp q) :
    4 * (l + 1) * (A + 1) ≤ Real.exp (2 * q + 16) := by
  have h1 := Real.one_le_exp hq
  have h16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  calc
    _ ≤ 4 * (2 * Real.exp q) * (2 * Real.exp q) := by gcongr <;> linarith
    _ = 16 * Real.exp (2 * q) := by rw [show 2 * q = q + q by ring, Real.exp_add]; ring
    _ ≤ Real.exp 16 * Real.exp (2 * q) := mul_le_mul_of_nonneg_right h16 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem enlarged_power_dominates_twice_add_sixteen {p : ℝ} (hp : 0 ≤ p)
    (C : ℕ) (hC : 2 ≤ C) :
    2 * (p + C) ^ C + 16 ≤ (p + (C + 5 : ℕ)) ^ (C + 5) := by
  let t : ℝ := p + (C + 5 : ℕ)
  have ht : 7 ≤ t := by
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    push_cast
    linarith
  have hpow : 1 ≤ t ^ C := one_le_pow₀ (by linarith)
  have hq : (p + C) ^ C ≤ t ^ C := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [t]
    push_cast
    linarith
  calc
    _ ≤ 18 * t ^ C := by linarith
    _ ≤ t ^ 2 * t ^ C := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = t ^ (C + 2) := by rw [← pow_add, Nat.add_comm]
    _ ≤ t ^ (C + 5) := pow_le_pow_right₀ (by linarith) (by omega)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem bchBoxCoordinateBound_le_bchBoxMetricConstant (s d H : ℕ) (B : ℝ≥0) :
    bchBoxCoordinateBound s d H B ≤ (bchBoxMetricConstant s d H B : ℝ) := by
  change bchBoxCoordinateBound s d H B ≤ ((d : ℝ) + 1) * bchBoxCoordinateBound s d H B
  have := bchBoxCoordinateBound_nonneg s d H B.coe_nonneg
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

theorem exists_bchInverseBoxConstant_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H : ℕ) (B : ℝ≥0) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (B : ℝ) ≤ Real.exp ((p + 2) ^ a) →
      (bchInverseBoxConstant s d H B : ℝ) ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C₁, hC₁, hbox⟩ := exists_bchBoxMetricConstant_exp_bound s a
  obtain ⟨C₂, hC₂, hone⟩ := exists_bchBoxMetricConstant_exp_bound s 0
  let C := C₁ + C₂ + a + 4
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C + 5, by omega, ?_⟩
  intro d H B p hp hd hH hB
  let q := (p + C) ^ C
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hBq : (B : ℝ) ≤ Real.exp q := by
    apply hB.trans
    apply Real.exp_le_exp.mpr
    apply (pow_le_pow_left₀ (by linarith) (show p + 2 ≤ p + C by linarith) a).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hAq : bchBoxCoordinateBound s d H B ≤ Real.exp q :=
    (bchBoxCoordinateBound_le_bchBoxMetricConstant s d H B).trans
      ((hbox d H B p hp hd hH hB).trans (Real.exp_le_exp.mpr
        (shifted_power_self_mono (C := C₁) (D := C) hp (by omega) (by dsimp [C]; omega))))
  have hA1q : bchBoxCoordinateBound s d H 1 ≤ Real.exp q := by
    apply (bchBoxCoordinateBound_le_bchBoxMetricConstant s d H 1).trans
    have hunit : ((1 : ℝ≥0) : ℝ) ≤ Real.exp ((p + 2) ^ 0) := by
      simpa only [NNReal.coe_one, pow_zero] using
        Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    apply (hone d H 1 p hp hd hH hunit).trans
    exact Real.exp_le_exp.mpr
      (shifted_power_self_mono (C := C₂) (D := C) hp (by omega) (by dsimp [C]; omega))
  have hnum : bchBoxCoordinateBound s d H B + 2 * (B : ℝ) ≤ 3 * Real.exp q := by linarith
  have hden : bchBoxCoordinateBound s d H 1 + 1 ≤ 2 * Real.exp q := by
    linarith [Real.one_le_exp hq]
  have h6 : (6 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  change (bchBoxCoordinateBound s d H B + 2 * (B : ℝ)) *
    (bchBoxCoordinateBound s d H 1 + 1) ≤ _
  calc
    _ ≤ (3 * Real.exp q) * (2 * Real.exp q) :=
      mul_le_mul hnum hden (by have := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num); linarith)
        (by positivity)
    _ = 6 * Real.exp (2 * q) := by rw [show 2 * q = q + q by ring, Real.exp_add]; ring
    _ ≤ Real.exp 16 * Real.exp (2 * q) := mul_le_mul_of_nonneg_right h6 (Real.exp_nonneg _)
    _ = Real.exp (2 * q + 16) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (enlarged_power_dominates_twice_add_sixteen hp C hC)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem bchLogMetricConstant_le_inverseBoxConstant (s d H : ℕ) :
    bchLogMetricConstant s d H 1 ≤ bchInverseBoxConstant s d H 1 := by
  change bchBoxCoordinateBound s d H 1 + 1 ≤
    (bchBoxCoordinateBound s d H 1 + 2 * (1 : ℝ)) * (bchBoxCoordinateBound s d H 1 + 1)
  have := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  nlinarith

theorem smooth_partition_cost_le_exp (n d : ℕ) (A K C B r : ℝ≥0) {q : ℝ}
    (hq : 0 ≤ q) (hn : (n : ℝ) ≤ Real.exp q) (hd : (d : ℝ) ≤ Real.exp q)
    (hA : (A : ℝ) ≤ Real.exp q) (hK : (K : ℝ) ≤ Real.exp q)
    (hC : (C : ℝ) ≤ Real.exp q) (hB : (B : ℝ) ≤ Real.exp q)
    (hr : 1 / (r : ℝ) ≤ Real.exp q) :
    (((n + 1) * ((d * A / r) * K + 1 / (r / (4 * (C * B ^ 2))))) : ℝ≥0) ≤
      Real.exp (5 * q + 16) := by
  have h1 : (d : ℝ) * A / r * K ≤ Real.exp q ^ 4 := by
    calc
      _ = (d : ℝ) * A * (1 / r) * K := by ring
      _ ≤ Real.exp q * Real.exp q * Real.exp q * Real.exp q := by gcongr
      _ = _ := by ring
  have h2 : 1 / ((r : ℝ) / (4 * ((C : ℝ) * (B : ℝ) ^ 2))) ≤ 4 * Real.exp q ^ 4 := by
    calc
      _ = 4 * ((C : ℝ) * ((B : ℝ) * B) * (1 / r)) := by rw [one_div_div]; ring
      _ ≤ 4 * (Real.exp q * (Real.exp q * Real.exp q) * Real.exp q) := by gcongr
      _ = _ := by ring
  have hn1 : (n : ℝ) + 1 ≤ 2 * Real.exp q := by linarith [Real.one_le_exp hq]
  change ((n : ℝ) + 1) * ((d : ℝ) * A / r * K + 1 / ((r : ℝ) / (4 * ((C : ℝ) * (B : ℝ) ^ 2)))) ≤ _
  calc
    _ ≤ (2 * Real.exp q) * (Real.exp q ^ 4 + 4 * Real.exp q ^ 4) := by gcongr
    _ = 10 * Real.exp q ^ 5 := by ring
    _ = 10 * Real.exp (5 * q) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp 16 * Real.exp (5 * q) := by
      apply mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (16 : ℝ)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem smooth_partition_power_budget (T n d : ℕ) (hT : 2 ≤ T)
    (A K C B r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ Real.exp ((p + T) ^ T)) (hd : (d : ℝ) ≤ Real.exp ((p + T) ^ T))
    (hA : (A : ℝ) ≤ Real.exp ((p + T) ^ T)) (hK : (K : ℝ) ≤ Real.exp ((p + T) ^ T))
    (hC : (C : ℝ) ≤ Real.exp ((p + T) ^ T)) (hB : (B : ℝ) ≤ Real.exp ((p + T) ^ T))
    (hr : 1 / (r : ℝ) ≤ Real.exp ((p + T) ^ T)) :
    (((n + 1) * ((d * A / r) * K + 1 / (r / (4 * (C * B ^ 2))))) : ℝ≥0) ≤
      Real.exp ((p + (T + 21 : ℕ)) ^ (T + 21)) := by
  apply (smooth_partition_cost_le_exp n d A K C B r (by positivity) hn hd hA hK hC hB hr).trans
  apply Real.exp_le_exp.mpr
  let t : ℝ := p + (T + 21 : ℕ)
  have ht : 21 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hpow : 1 ≤ t ^ T := one_le_pow₀ (by linarith)
  have hq : (p + T) ^ T ≤ t ^ T :=
    pow_le_pow_left₀ (by positivity) (by dsimp [t]; push_cast; linarith) T
  calc
    _ ≤ 21 * t ^ T := by linarith
    _ ≤ t * t ^ T := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = t ^ (T + 1) := (pow_succ' t T).symm
    _ ≤ t ^ (T + 21) := pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := rfl

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem aeval_monomial_weightedSupport {σ τ R : Type*} [CommRing R]
    (f : σ → MvPolynomial τ R) (w : σ → ℕ) (v : τ → ℕ)
    (hf : ∀ i, f i ∈ weightedSupportLE v (w i)) (α : σ →₀ ℕ)
    {β : τ →₀ ℕ}
    (hβ : β ∈ (MvPolynomial.aeval (R := R) f (MvPolynomial.monomial α 1)).support) :
    Finsupp.weight v β ≤ Finsupp.weight w α :=
  weightedSupportLE_aeval_monomial w v f hf α 1 hβ

end Erdos3

end

end OAI
end

section
namespace OAI

namespace Erdos3.VectorPolynomial

open scoped TensorProduct BigOperators

variable {σ τ υ R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

noncomputable def substitute (f : σ → MvPolynomial τ R) :
    VectorPolynomial σ R V →ₗ[R] VectorPolynomial τ R V :=
  (MvPolynomial.aeval (R := R) f).toLinearMap.rTensor V

@[simp] theorem substitute_tmul (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) (v : V) :
    substitute f (p ⊗ₜ[R] v) = MvPolynomial.aeval (R := R) f p ⊗ₜ[R] v := rfl

theorem coefficients_substitute_monomial (f : σ → MvPolynomial τ R)
    (α : σ →₀ ℕ) (β : τ →₀ ℕ) (v : V) :
    coefficients (substitute f (monomial α v)) β =
      (MvPolynomial.aeval (R := R) f (MvPolynomial.monomial α 1)).coeff β • v := by
  rw [monomial, substitute_tmul, coefficients_tmul]

theorem coefficients_substitute (f : σ → MvPolynomial τ R) (p : VectorPolynomial σ R V)
    (α : τ →₀ ℕ) :
    coefficients (substitute f p) α = ∑ β ∈ (coefficients p).support,
      (MvPolynomial.aeval (R := R) f (MvPolynomial.monomial β 1)).coeff α • coefficients p β := by
  conv_lhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, coefficients_substitute_monomial]

noncomputable def substituteLie {L : Type*} [LieRing L] [LieAlgebra R L]
    (f : σ → MvPolynomial τ R) :
    VectorPolynomial σ R L →ₗ⁅R⁆ VectorPolynomial τ R L where
  toLinearMap := substitute f
  map_lie' {p q} := by
    change substitute f ⁅p, q⁆ = ⁅substitute f p, substitute f q⁆
    induction p using TensorProduct.inductionOn with
    | tmul a v =>
      induction q using TensorProduct.inductionOn with
      | tmul b w => simp only [LieAlgebra.ExtendScalars.bracket_tmul, substitute_tmul, map_mul]
      | add p q hp hq => rw [LieRing.lie_add, map_add, hp, hq, map_add, LieRing.lie_add]
    | add p q hp hq => rw [LieRing.add_lie, map_add, hp, hq, map_add, LieRing.add_lie]

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s)

def Adapted (w : σ → ℕ) (p : VectorPolynomial σ ℚ L) : Prop :=
  ∀ i, DegreeLE w i (VectorPolynomial.map (F.layer (i + 1)).mkQ p)

theorem adapted_iff_coefficients (w : σ → ℕ) (p : VectorPolynomial σ ℚ L) :
    F.Adapted w p ↔ ∀ α, coefficients p α ∈ F.layer (Finsupp.weight w α) := by
  constructor
  · intro hp α
    generalize hd : Finsupp.weight w α = d
    cases d with
    | zero =>
      apply F.antitone (Nat.zero_le 1)
      simp [F.one_eq_top]
    | succ d =>
      have h := hp d α (by rw [hd]; exact Nat.lt_succ_self d)
      rw [coefficients_map] at h
      exact (Submodule.Quotient.mk_eq_zero _).mp h
  · intro hp i α hα
    rw [coefficients_map]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (F.antitone hα (hp α))

noncomputable def adaptedSubmodule (w : σ → ℕ) : Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {p | ∀ α, coefficients p α ∈ F.layer (Finsupp.weight w α)}
  zero_mem' := by intro α; simp
  add_mem' hp hq := by
    intro α
    simpa only [map_add, Finsupp.add_apply] using (F.layer _).add_mem (hp α) (hq α)
  smul_mem' c p hp := by
    intro α
    simpa only [map_smul, Finsupp.smul_apply] using (F.layer _).smul_mem c (hp α)

theorem mem_adaptedSubmodule (w : σ → ℕ) (p : VectorPolynomial σ ℚ L) :
    p ∈ F.adaptedSubmodule w ↔ F.Adapted w p := (F.adapted_iff_coefficients w p).symm

theorem monomial_mem_adaptedSubmodule (w : σ → ℕ) (α : σ →₀ ℕ) {a : L}
    (ha : a ∈ F.layer (Finsupp.weight w α)) :
    monomial (R := ℚ) α a ∈ F.adaptedSubmodule w := by
  classical
  intro β
  by_cases h : α = β
  · subst β
    simpa using ha
  · simp [h]

theorem lie_mem_adaptedSubmodule (w : σ → ℕ) {p q : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.adaptedSubmodule w) (hq : q ∈ F.adaptedSubmodule w) :
    ⁅p, q⁆ ∈ F.adaptedSubmodule w := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun α => monomial (R := ℚ) α (coefficients p α))
    (fun β => monomial (R := ℚ) β (coefficients q β))]
  apply Submodule.sum_mem
  intro α _
  apply Submodule.sum_mem
  intro β _
  rw [lie_monomial]
  apply F.monomial_mem_adaptedSubmodule
  rw [map_add]
  exact F.lie_mem (hp α) (hq β)

noncomputable def adaptedLieSubalgebra (w : σ → ℕ) : LieSubalgebra ℚ (VectorPolynomial σ ℚ L) :=
  { F.adaptedSubmodule w with lie_mem' := F.lie_mem_adaptedSubmodule w }

end Erdos3.NilpotentLieFiltration

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def polynomialSubgroup (w : σ → ℕ) :
    Subgroup (NilpotentLieBCHGroup (VectorPolynomial σ ℚ L) s
      (VectorPolynomial.lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot)) :=
  NilpotentLieBCHGroup.subgroup (F.adaptedLieSubalgebra w)

abbrev PolynomialOrbit (w : σ → ℕ) : Type _ := ↥(F.polynomialSubgroup w)

variable {F}

def PolynomialOrbit.log {w : σ → ℕ} (p : F.PolynomialOrbit w) : VectorPolynomial σ ℚ L :=
  p.val.coord

theorem PolynomialOrbit.adapted {w : σ → ℕ} (p : F.PolynomialOrbit w) : F.Adapted w p.log :=
  (F.mem_adaptedSubmodule w p.log).mp p.property

def polynomialOrbitOfLog {w : σ → ℕ} (p : VectorPolynomial σ ℚ L) (hp : F.Adapted w p) :
    F.PolynomialOrbit w := ⟨⟨p⟩, (F.mem_adaptedSubmodule w p).mpr hp⟩

@[simp] theorem polynomialOrbitOfLog_log {w : σ → ℕ}
    (p : VectorPolynomial σ ℚ L) (hp : F.Adapted w p) :
    (polynomialOrbitOfLog p hp).log = p := rfl

variable (F)

noncomputable def polynomialOrbitEval (w : σ → ℕ) (x : σ → ℤ) :
    F.PolynomialOrbit w →* F.Group :=
  (NilpotentLieBCHGroup.map (evalLie (fun i => (x i : ℚ)))).comp
    (F.polynomialSubgroup w).subtype

@[simp] theorem polynomialOrbitEval_coord (w : σ → ℕ)
    (p : F.PolynomialOrbit w) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x p).coord = eval (fun i => (x i : ℚ)) p.log := rfl

end Erdos3.NilpotentLieFiltration

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def restrictLieSubalgebra (K : LieSubalgebra ℚ L) : NilpotentLieFiltration K s where
  layer i := (F.layer i).comap K.incl.toLinearMap
  antitone := fun _ _ hij _ hx => F.antitone hij hx
  one_eq_top := by simp only [F.one_eq_top, Submodule.comap_top]
  lie_mem := fun ha hb => F.lie_mem ha hb
  terminal := by
    ext a
    change (a : L) ∈ F.layer (s + 1) ↔ a = 0
    rw [F.terminal, Submodule.mem_bot]
    constructor
    · intro h
      exact Subtype.val_injective h
    · intro h
      rw [h]
      rfl

noncomputable def polynomialLayer (i : ℕ) : Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {p | ∀ α, coefficients p α ∈ F.layer i}
  zero_mem' := by intro α; simp
  add_mem' hp hq := by
    intro α
    simpa only [map_add, Finsupp.add_apply] using (F.layer i).add_mem (hp α) (hq α)
  smul_mem' c p hp := by
    intro α
    simpa only [map_smul, Finsupp.smul_apply] using (F.layer i).smul_mem c (hp α)

theorem monomial_mem_polynomialLayer (i : ℕ) (α : σ →₀ ℕ) {a : L} (ha : a ∈ F.layer i) :
    monomial (R := ℚ) α a ∈ F.polynomialLayer i := by
  classical
  intro β
  by_cases h : α = β
  · subst β
    simpa using ha
  · simp [h]

theorem lie_mem_polynomialLayer {i j : ℕ} {p q : VectorPolynomial σ ℚ L}
    (hp : p ∈ F.polynomialLayer i) (hq : q ∈ F.polynomialLayer j) :
    ⁅p, q⁆ ∈ F.polynomialLayer (i + j) := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun α => monomial (R := ℚ) α (coefficients p α))
    (fun β => monomial (R := ℚ) β (coefficients q β))]
  apply Submodule.sum_mem
  intro α _
  apply Submodule.sum_mem
  intro β _
  rw [lie_monomial]
  exact F.monomial_mem_polynomialLayer _ _ (F.lie_mem (hp α) (hq β))

noncomputable def polynomialFiltration : NilpotentLieFiltration (VectorPolynomial σ ℚ L) s where
  layer := F.polynomialLayer
  antitone := fun _ _ hij _ hp α => F.antitone hij (hp α)
  one_eq_top := by
    apply top_unique
    intro p _ α
    simp [F.one_eq_top]
  lie_mem := F.lie_mem_polynomialLayer
  terminal := by
    apply bot_unique
    intro p hp
    change p = 0
    apply coefficients.injective
    ext α
    have h := hp α
    simpa only [F.terminal, Submodule.mem_bot, map_zero, Finsupp.zero_apply] using h

noncomputable def adaptedPolynomialFiltration (w : σ → ℕ) :
    NilpotentLieFiltration (F.adaptedLieSubalgebra w) s :=
  F.polynomialFiltration.restrictLieSubalgebra (F.adaptedLieSubalgebra w)

end Erdos3.NilpotentLieFiltration

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adapted_substitute (w : σ → ℕ) (v : τ → ℕ) (f : σ → MvPolynomial τ ℚ)
    (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted w p) :
    F.Adapted v (VectorPolynomial.substitute f p) := by
  apply (F.adapted_iff_coefficients v _).mpr
  intro α
  rw [coefficients_substitute]
  apply Submodule.sum_mem
  intro β _
  by_cases hc : (MvPolynomial.aeval (R := ℚ) f (MvPolynomial.monomial β 1)).coeff α = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    apply F.antitone _ ((F.adapted_iff_coefficients w p).mp hp β)
    exact aeval_monomial_weightedSupport f w v hf β (MvPolynomial.mem_support_iff.mpr hc)

noncomputable def polynomialOrbitSubstitute {w : σ → ℕ} {v : τ → ℕ}
    (f : σ → MvPolynomial τ ℚ) (hf : ∀ i, f i ∈ weightedSupportLE v (w i)) :
    F.PolynomialOrbit w →* F.PolynomialOrbit v where
  toFun p := polynomialOrbitOfLog (VectorPolynomial.substitute f p.log)
    (F.adapted_substitute w v f hf p.adapted)
  map_one' := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact map_zero (VectorPolynomial.substitute f)
  map_mul' p q := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact map_lieBCH (VectorPolynomial.substituteLie f) s p.log q.log

end Erdos3.NilpotentLieFiltration

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def supportedSubmoduleBasis (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
    (hP : P = Submodule.span K (b '' S)) : Basis S K P := by
  let c := Basis.span (b.linearIndependent.comp (fun i : S => (i : ι)) Subtype.val_injective)
  have he : Submodule.span K (Set.range (fun i : S => b i)) = P := by
    rw [hP]
    congr 1
    ext x
    simp
  exact c.map (LinearEquiv.ofEq _ _ he)

@[simp] theorem supportedSubmoduleBasis_coe (b : Basis ι K V) (P : Submodule K V) (S : Set ι)
    (hP : P = Submodule.span K (b '' S)) (i : S) :
    (supportedSubmoduleBasis b P S hP i : V) = b i := by
  simp [supportedSubmoduleBasis, Basis.map_apply]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_nested_independent_spanning_sets (n : ℕ) :
    ∀ (P : Fin n → Submodule K V) (S : Set V), Antitone P →
      (∀ i, Submodule.span K (S ∩ (P i : Set V)) = P i) →
      ∃ B : Set V, B ⊆ S ∧ LinearIndepOn K id B ∧
        Submodule.span K B = Submodule.span K S ∧
        ∃ T : Fin n → Set V, Antitone T ∧ (∀ i, T i ⊆ B) ∧
          ∀ i, Submodule.span K (T i) = P i := by
  induction n with
  | zero =>
      intro P S _ _
      let h := linearIndepOn_empty K (id : V → V)
      let hsub : (∅ : Set V) ⊆ S := Set.empty_subset S
      refine ⟨h.extend hsub, h.extend_subset hsub, h.linearIndepOn_extend hsub,
        h.span_extend_eq_span hsub, Fin.elim0, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      intro P S hP hspan
      let S₀ := S ∩ (P 0 : Set V)
      let P' : Fin n → Submodule K V := fun i => P i.succ
      have hP' : Antitone P' := fun i j hij => hP (by simpa using hij)
      have hspan' (i : Fin n) : Submodule.span K (S₀ ∩ (P' i : Set V)) = P' i := by
        have heq : S₀ ∩ (P' i : Set V) = S ∩ (P i.succ : Set V) := by
          ext x
          constructor
          · exact fun hx => ⟨hx.1.1, hx.2⟩
          · exact fun hx => ⟨⟨hx.1, hP (Fin.zero_le i.succ) hx.2⟩, hx.2⟩
        rw [heq]
        exact hspan i.succ
      obtain ⟨B₀, hB₀, hiB₀, hspB₀, T₀, hT₀, hTB₀, hspT₀⟩ := ih P' S₀ hP' hspan'
      have hBS : B₀ ⊆ S := fun _ hx => (hB₀ hx).1
      let B := hiB₀.extend hBS
      have hB₀B : B₀ ⊆ B := hiB₀.subset_extend hBS
      let T : Fin (n + 1) → Set V := Fin.cases B₀ T₀
      refine ⟨B, hiB₀.extend_subset hBS, hiB₀.linearIndepOn_extend hBS,
        hiB₀.span_extend_eq_span hBS, T, ?_, ?_, ?_⟩
      · intro i j hij
        obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
        · obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
          · exact Set.Subset.rfl
          · exact hTB₀ j
        · obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
          · exact False.elim ((not_le_of_gt (Fin.succ_pos i)) hij)
          · exact hT₀ (by simpa using hij)
      · intro i
        exact Fin.cases hB₀B (fun j => (hTB₀ j).trans hB₀B) i
      · intro i
        refine Fin.cases ?_ (fun j => hspT₀ j) i
        exact hspB₀.trans (hspan 0)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {κ : Type*} {n : ℕ}

noncomputable def nestedSupportWeight (S : Fin n → Set κ) (x : κ) : ℕ :=
  by classical exact (Finset.univ.filter fun i => x ∈ S i).card

theorem nestedSupportWeight_le (S : Fin n → Set κ) (x : κ) :
    nestedSupportWeight S x ≤ n := by
  classical
  simpa only [nestedSupportWeight, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => x ∈ S i)

theorem mem_nestedSupport_iff (S : Fin n → Set κ) (hS : Antitone S) (i : Fin n) (x : κ) :
    x ∈ S i ↔ i.val < nestedSupportWeight S x := by
  classical
  let A := Finset.univ.filter fun j => x ∈ S j
  constructor
  · intro hx
    have hle : Finset.Iic i ⊆ A := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS (Finset.mem_Iic.mp hj) hx⟩
    have hcard := Finset.card_le_card hle
    rw [Fin.card_Iic] at hcard
    exact hcard
  · intro hi
    by_contra hx
    have hle : A ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra hij
      exact hx (hS (le_of_not_gt hij) (Finset.mem_filter.mp hj).2)
    have hcard := Finset.card_le_card hle
    rw [Fin.card_Iio] at hcard
    exact Nat.not_lt_of_ge hcard hi

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem span_inter_eq_of_spanning_family {η : Type*} (P : Submodule K V)
    (v : η → P) (hspan : Submodule.span K (Set.range v) = ⊤)
    (S : Set V) (hv : ∀ i, (v i : V) ∈ S) :
    Submodule.span K (S ∩ (P : Set V)) = P := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ hx => hx.2)
  · have hmap := congrArg (Submodule.map P.subtype) hspan
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
    conv_lhs => rw [← hmap]
    apply Submodule.span_mono
    rintro x ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨hv i, (v i).property⟩

theorem exists_sorted_flag_basis_from_spanning_set [FiniteDimensional K V] {n : ℕ}
    (P : Fin n → Submodule K V) (hP : Antitone P) (S : Set V)
    (hS : Submodule.span K S = ⊤)
    (hspan : ∀ i, Submodule.span K (S ∩ (P i : Set V)) = P i) :
    ∃ (e : Basis (Fin (finrank K V)) K V) (w : Fin (finrank K V) → ℕ),
      Monotone w ∧ (∀ j, w j ≤ n) ∧ (∀ j, e j ∈ S) ∧
      ∀ i, P i = Submodule.span K (e '' {j | i.val < w j}) := by
  classical
  obtain ⟨B, hBS, hBli, hBspan, T, hT, hTB, hTspan⟩ :=
    exists_nested_independent_spanning_sets n P S hP hspan
  have hsp : ⊤ ≤ Submodule.span K (Set.range ((↑) : B → V)) := by
    simp only [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hBspan, hS, le_refl]
  let b : Basis B K V := Basis.mk hBli.linearIndependent_restrict hsp
  let : Finite B := Module.Finite.finite_basis b
  let : Fintype B := Fintype.ofFinite B
  let ρ : B ≃ Fin (finrank K V) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let u : Fin (finrank K V) → ℕ := fun j => nestedSupportWeight T (ρ.symm j).val
  let σ := Tuple.sort u
  let e := b.reindex (ρ.trans σ.symm)
  let w : Fin (finrank K V) → ℕ := fun j => u (σ j)
  have he (j : Fin (finrank K V)) : e j = (ρ.symm (σ j)).val := by
    simp [e, b, Basis.reindex_apply]
  refine ⟨e, w, Tuple.monotone_sort u, fun j => nestedSupportWeight_le T _, ?_, ?_⟩
  · intro j
    rw [he]
    exact hBS (ρ.symm (σ j)).property
  · intro i
    rw [← hTspan i]
    congr 1
    ext x
    constructor
    · intro hx
      let k : B := ⟨x, hTB i hx⟩
      refine ⟨σ.symm (ρ k), ?_, ?_⟩
      · simpa only [Set.mem_ofPred_eq, w, u, Equiv.apply_symm_apply,
          Equiv.symm_apply_apply] using (mem_nestedSupport_iff T hT i x).mp hx
      · simp only [he, Equiv.apply_symm_apply, Equiv.symm_apply_apply, k]
    · rintro ⟨j, hj, rfl⟩
      rw [he]
      exact (mem_nestedSupport_iff T hT i _).mpr hj

end Erdos3

end

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}

def basisTail (e : Basis (Fin d) ℚ L) (i : ℕ) : Submodule ℚ L where
  carrier := {x | ∀ j : Fin d, j.val < i → e.repr x j = 0}
  zero_mem' := by simp
  add_mem' hx hy := by
    intro j hj
    simp only [map_add, Finsupp.add_apply, hx j hj, hy j hj, zero_add]
  smul_mem' c x hx := by
    intro j hj
    simp only [map_smul, Finsupp.smul_apply, hx j hj, smul_zero]

theorem basisTail_antitone (e : Basis (Fin d) ℚ L) : Antitone (basisTail e) :=
  fun _ _ hij _ hx k hk => hx k (lt_of_lt_of_le hk hij)

theorem basisTail_zero (e : Basis (Fin d) ℚ L) : basisTail e 0 = ⊤ := by
  apply top_unique
  intro x _ j hj
  omega

theorem basisTail_terminal (e : Basis (Fin d) ℚ L) : basisTail e d = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply e.repr.injective
  ext j
  simpa only [map_zero, Finsupp.zero_apply] using hx j j.isLt

theorem basisTail_eq_span (e : Basis (Fin d) ℚ L) (i : ℕ) :
    basisTail e i = Submodule.span ℚ (e '' {j : Fin d | i ≤ j.val}) := by
  ext x
  rw [e.mem_span_image]
  constructor
  · intro hx j hj
    by_contra h
    exact (Finsupp.mem_support_iff.mp hj) (hx j (Nat.lt_of_not_ge h))
  · intro hx j hj
    by_contra h
    exact (not_le_of_gt hj) (hx (Finsupp.mem_support_iff.mpr h))

theorem basis_mem_tail (e : Basis (Fin d) ℚ L) (j : Fin d) {i : ℕ} (hij : i ≤ j.val) :
    e j ∈ basisTail e i := by
  rw [basisTail_eq_span]
  exact Submodule.subset_span ⟨j, hij, rfl⟩

theorem sub_coordinate_mem_tail (e : Basis (Fin d) ℚ L) (j : Fin d) {x : L}
    (hx : x ∈ basisTail e j.val) :
    x - e.repr x j • e j ∈ basisTail e (j.val + 1) := by
  classical
  intro k hk
  by_cases hkj : k = j
  · subst k
    simp
  · have hlt : k.val < j.val := by
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      omega
    simp only [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply,
      hx k hlt, Basis.repr_self, Finsupp.single_eq_of_ne hkj, smul_zero, sub_zero]

def IsCentralLieBasis (e : Basis (Fin d) ℚ L) : Prop :=
  ∀ (j : Fin d) (a : L), ⁅a, e j⁆ ∈ basisTail e (j.val + 1)

namespace IsCentralLieBasis

variable {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
include he

theorem lie_mem_tail_succ (i : ℕ) (a : L) {b : L} (hb : b ∈ basisTail e i) :
    ⁅a, b⁆ ∈ basisTail e (i + 1) := by
  classical
  rw [← e.sum_repr b, lie_sum]
  apply Submodule.sum_mem
  intro j _
  rw [lie_smul]
  by_cases hj : j.val < i
  · rw [hb j hj, zero_smul]
    exact (basisTail e (i + 1)).zero_mem
  · exact (basisTail e (i + 1)).smul_mem _
      (basisTail_antitone e (Nat.add_le_add_right (Nat.le_of_not_gt hj) 1) (he j a))

def tailIdeal (i : ℕ) : LieIdeal ℚ L :=
  { basisTail e i with
    lie_mem := by
      intro a b hb
      exact basisTail_antitone e (Nat.le_succ i) (he.lie_mem_tail_succ i a hb) }

end IsCentralLieBasis

theorem centralLieBasis_of_sorted_filtration {s : ℕ} (F : NilpotentLieFiltration L s)
    (e : Basis (Fin d) ℚ L) (w : Fin d → ℕ) (hw : Monotone w)
    (hlayer : ∀ i, F.layer i = Submodule.span ℚ (e '' {j | i ≤ w j})) :
    IsCentralLieBasis e := by
  intro j a
  have ha : a ∈ F.layer 1 := by simp [F.one_eq_top]
  have hj : e j ∈ F.layer (w j) := by
    rw [hlayer]
    exact Submodule.subset_span ⟨j, by simp, rfl⟩
  have hbr := F.lie_mem ha hj
  rw [hlayer] at hbr
  rw [basisTail_eq_span]
  apply Submodule.span_mono (Set.image_mono ?_) hbr
  intro k hk
  change j.val + 1 ≤ k.val
  change 1 + w j ≤ w k at hk
  by_contra h
  have hkj : k ≤ j := by change k.val ≤ j.val; omega
  have hweight := hw hkj
  omega

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s)

include F

omit [FiniteDimensional ℚ L] in
theorem layer_eq_span_of_weighted_flag {d : ℕ} (e : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
    (hbound : ∀ j, w j ≤ s + 1)
    (hlayer : ∀ i : Fin (s + 1),
      F.layer (i.val + 1) = Submodule.span ℚ (e '' {j | i.val < w j})) :
    ∀ i, F.layer i = Submodule.span ℚ (e '' {j | i ≤ w j}) := by
  intro i
  cases i with
  | zero =>
      have hzero : F.layer 0 = ⊤ := by
        apply top_unique
        rw [← F.one_eq_top]
        exact F.antitone (by omega)
      simp only [hzero, Nat.zero_le, Set.ofPred_true, Set.image_univ, e.span_eq]
  | succ i =>
      by_cases hi : i < s + 1
      · simpa only [Nat.succ_le_iff] using hlayer ⟨i, hi⟩
      · have htail : F.layer (i + 1) = ⊥ := by
          apply bot_unique
          simpa only [F.terminal] using F.antitone (show s + 1 ≤ i + 1 by omega)
        have hempty : {j | i + 1 ≤ w j} = (∅ : Set (Fin d)) := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have := hbound j
          omega
        rw [htail, hempty, Set.image_empty, Submodule.span_empty]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {d : ℕ}

def realBasisTail (e : Basis (Fin d) ℝ L) (i : ℕ) : Submodule ℝ L where
  carrier := {x | ∀ j : Fin d, j.val < i → e.repr x j = 0}
  zero_mem' := by simp
  add_mem' hx hy := by
    intro j hj
    simp only [map_add, Finsupp.add_apply, hx j hj, hy j hj, zero_add]
  smul_mem' c x hx := by
    intro j hj
    simp only [map_smul, Finsupp.smul_apply, hx j hj, smul_zero]

theorem realBasisTail_antitone (e : Basis (Fin d) ℝ L) : Antitone (realBasisTail e) :=
  fun _ _ hij _ hx k hk => hx k (lt_of_lt_of_le hk hij)

theorem realBasisTail_eq_span (e : Basis (Fin d) ℝ L) (i : ℕ) :
    realBasisTail e i = Submodule.span ℝ (e '' {j : Fin d | i ≤ j.val}) := by
  ext x
  rw [e.mem_span_image]
  constructor
  · intro hx j hj
    by_contra h
    exact (Finsupp.mem_support_iff.mp hj) (hx j (Nat.lt_of_not_ge h))
  · intro hx j hj
    by_contra h
    exact (not_le_of_gt hj) (hx (Finsupp.mem_support_iff.mpr h))

theorem real_basis_mem_tail (e : Basis (Fin d) ℝ L) (j : Fin d) {i : ℕ} (hij : i ≤ j.val) :
    e j ∈ realBasisTail e i := by
  rw [realBasisTail_eq_span]
  exact Submodule.subset_span ⟨j, hij, rfl⟩

def IsRealCentralLieBasis (e : Basis (Fin d) ℝ L) : Prop :=
  ∀ (j : Fin d) (a : L), ⁅a, e j⁆ ∈ realBasisTail e (j.val + 1)

namespace IsRealCentralLieBasis

variable {e : Basis (Fin d) ℝ L} (he : IsRealCentralLieBasis e)
include he

theorem lie_mem_tail_succ (i : ℕ) (a : L) {b : L} (hb : b ∈ realBasisTail e i) :
    ⁅a, b⁆ ∈ realBasisTail e (i + 1) := by
  classical
  rw [← e.sum_repr b, lie_sum]
  apply Submodule.sum_mem
  intro j _
  rw [lie_smul]
  by_cases hj : j.val < i
  · rw [hb j hj, zero_smul]
    exact (realBasisTail e (i + 1)).zero_mem
  · exact (realBasisTail e (i + 1)).smul_mem _
      (realBasisTail_antitone e (Nat.add_le_add_right (Nat.le_of_not_gt hj) 1) (he j a))

noncomputable def tailIdeal [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L] (i : ℕ) : LieIdeal ℚ L :=
  { (realBasisTail e i).restrictScalars ℚ with
    lie_mem := by
      intro a b hb
      exact realBasisTail_antitone e (Nat.le_succ i) (he.lie_mem_tail_succ i a hb) }

end IsRealCentralLieBasis

end Erdos3

namespace Erdos3

open Module
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}

theorem IsCentralLieBasis.real_baseChange {e : Basis (Fin d) ℚ L}
    (he : IsCentralLieBasis e) : IsRealCentralLieBasis (e.baseChange ℝ) := by
  intro j a
  induction a using TensorProduct.inductionOn with
  | tmul r a =>
      intro k hk
      simp only [Basis.baseChange_apply, LieAlgebra.ExtendScalars.bracket_tmul,
        mul_one, Basis.baseChange_repr_tmul, he j a k hk, zero_smul]
  | add a b ha hb =>
      rw [add_lie]
      exact (realBasisTail (e.baseChange ℝ) (j.val + 1)).add_mem ha hb

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)

theorem exists_bounded_sorted_adapted_basis {η : Fin (s + 1) → Type*}
    (v : ∀ i, η i → F.layer (i.val + 1))
    (hspan : ∀ i, Submodule.span ℚ (Set.range (v i)) = ⊤) {H : ℕ}
    (hv : ∀ i j k, RationalHeightLE (e.repr (v i j : L) k) H) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ),
      Monotone w ∧ (∀ j, w j ≤ s + 1) ∧ IsCentralLieBasis b ∧
      (∀ j k, RationalHeightLE (e.repr (b j) k) H) ∧
      ∀ i, F.layer i = Submodule.span ℚ (b '' {j | i ≤ w j}) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  let S : Set L := {x | ∀ k, RationalHeightLE (e.repr x k) H}
  let P : Fin (s + 1) → Submodule ℚ L := fun i => F.layer (i.val + 1)
  have hP : Antitone P := fun i j hij => F.antitone (Nat.add_le_add_right hij 1)
  have hSP (i : Fin (s + 1)) : Submodule.span ℚ (S ∩ (P i : Set L)) = P i :=
    span_inter_eq_of_spanning_family (P i) (v i) (hspan i) S (hv i)
  have hS : Submodule.span ℚ S = ⊤ := by
    apply top_unique
    calc
      ⊤ = P 0 := F.one_eq_top.symm
      _ = Submodule.span ℚ (S ∩ (P 0 : Set L)) := (hSP 0).symm
      _ ≤ Submodule.span ℚ S := Submodule.span_mono Set.inter_subset_left
  obtain ⟨b, w, hw, hbound, hbS, hbP⟩ :=
    exists_sorted_flag_basis_from_spanning_set P hP S hS hSP
  have hlayer := F.layer_eq_span_of_weighted_flag b w hbound hbP
  exact ⟨b, w, hw, hbound, centralLieBasis_of_sorted_filtration F b w hw hlayer, hbS, hlayer⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.IsCentralLieBasis

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

include he hnil

theorem bch_remainder_mem_tail (i : ℕ) (a : L) {b : L} (hb : b ∈ basisTail e i) :
    lieBCH s a b - (a + b) ∈ basisTail e (i + 1) :=
  lieBCH_sub_add_mem hnil (he.tailIdeal (i + 1)) a b (he.lie_mem_tail_succ i a hb)

theorem bch_low_coordinate (i : ℕ) (a : L) {b : L} (hb : b ∈ basisTail e i)
    (k : Fin d) (hk : k.val ≤ i) :
    e.repr (lieBCH s a b) k = e.repr a k + e.repr b k := by
  have h := he.bch_remainder_mem_tail hnil i a hb k (Nat.lt_succ_of_le hk)
  rw [map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply] at h
  exact sub_eq_zero.mp h

theorem peel_mem_tail (j : Fin d) (g : NilpotentLieBCHGroup L s hnil)
    (hg : g.coord ∈ basisTail e j.val) :
    (((⟨e.repr g.coord j • e j⟩ : NilpotentLieBCHGroup L s hnil)⁻¹ * g).coord) ∈
      basisTail e (j.val + 1) := by
  change lieBCH s (-(e.repr g.coord j • e j)) g.coord ∈ _
  have herr := he.bch_remainder_mem_tail hnil j.val (-(e.repr g.coord j • e j)) hg
  have hlin : -(e.repr g.coord j • e j) + g.coord ∈ basisTail e (j.val + 1) := by
    simpa only [sub_eq_add_neg, add_comm] using sub_coordinate_mem_tail e j hg
  simpa only [sub_add_cancel] using (basisTail e (j.val + 1)).add_mem herr hlin

theorem leading_coordinate (j : Fin d) (t : ℚ) (r : NilpotentLieBCHGroup L s hnil)
    (hr : r.coord ∈ basisTail e (j.val + 1)) :
    e.repr (((⟨t • e j⟩ : NilpotentLieBCHGroup L s hnil) * r).coord) j = t := by
  change e.repr (lieBCH s (t • e j) r.coord) j = t
  rw [he.bch_low_coordinate hnil j.val (t • e j)
    (basisTail_antitone e (Nat.le_succ j.val) hr) j le_rfl]
  simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, hr j (Nat.lt_succ_self j.val), add_zero]

end Erdos3.IsCentralLieBasis

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

theorem mem_drop_finRange_iff {d i : ℕ} {j : Fin d} :
    j ∈ (List.finRange d).drop i ↔ i ≤ j.val := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨k, hk, heq⟩
    have hval : i + k = j.val := by simpa using congrArg Fin.val heq
    omega
  · intro hij
    refine ⟨j.val - i, ?_, ?_⟩
    · simp only [List.length_finRange]
      omega
    · apply Fin.ext
      simp only [List.getElem_finRange, Fin.val_cast]
      omega

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (e : Basis (Fin d) ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def orderedBasisTailProduct (i : ℕ) (t : Fin d → ℚ) :
    NilpotentLieBCHGroup L s hnil :=
  (((List.finRange d).drop i).map fun j => (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)).prod

noncomputable def orderedBasisProduct (t : Fin d → ℚ) : NilpotentLieBCHGroup L s hnil :=
  orderedBasisTailProduct e hnil 0 t

theorem orderedBasisTailProduct_terminal {i : ℕ} (hi : d ≤ i) (t : Fin d → ℚ) :
    orderedBasisTailProduct e hnil i t = 1 := by
  simp only [orderedBasisTailProduct,
    List.drop_eq_nil_of_le (as := List.finRange d) (i := i) (by simpa using hi),
    List.map_nil, List.prod_nil]

theorem orderedBasisTailProduct_step (j : Fin d) (t : Fin d → ℚ) :
    orderedBasisTailProduct e hnil j.val t =
      (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil) * orderedBasisTailProduct e hnil (j.val + 1) t := by
  unfold orderedBasisTailProduct
  rw [List.drop_eq_getElem_cons (by simp), List.map_cons, List.prod_cons]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]

theorem orderedBasisTailProduct_congr (i : ℕ) {t u : Fin d → ℚ}
    (h : ∀ j : Fin d, i ≤ j.val → t j = u j) :
    orderedBasisTailProduct e hnil i t = orderedBasisTailProduct e hnil i u := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  rw [h j (mem_drop_finRange_iff.mp hj)]

namespace IsCentralLieBasis

variable {e} (he : IsCentralLieBasis e)
include he

theorem orderedBasisTailProduct_mem_tail (i : ℕ) (t : Fin d → ℚ) :
    (orderedBasisTailProduct e hnil i t).coord ∈ basisTail e i := by
  change orderedBasisTailProduct e hnil i t ∈
    NilpotentLieBCHGroup.subgroup (he.tailIdeal i).toLieSubalgebra
  unfold orderedBasisTailProduct
  apply list_prod_mem
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  exact (basisTail e i).smul_mem _ (basis_mem_tail e j (mem_drop_finRange_iff.mp hj))

theorem orderedBasisTailProduct_leading (j : Fin d) (t : Fin d → ℚ) :
    e.repr (orderedBasisTailProduct e hnil j.val t).coord j = t j := by
  rw [orderedBasisTailProduct_step]
  exact he.leading_coordinate hnil j (t j) _ (he.orderedBasisTailProduct_mem_tail hnil _ t)

end IsCentralLieBasis
end Erdos3

end

section

namespace Erdos3.IsCentralLieBasis

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

include he

theorem orderedBasisTailProduct_eq_of_product_eq {t u : Fin d → ℚ}
    (h : orderedBasisProduct e hnil t = orderedBasisProduct e hnil u)
    (i : ℕ) (hi : i ≤ d) :
    orderedBasisTailProduct e hnil i t = orderedBasisTailProduct e hnil i u := by
  induction i with
  | zero => exact h
  | succ i ih =>
      have hid : i < d := by omega
      let j : Fin d := ⟨i, hid⟩
      have ht := ih (by omega)
      change orderedBasisTailProduct e hnil j.val t =
        orderedBasisTailProduct e hnil j.val u at ht
      have hc : t j = u j := by
        have hc := congrArg (fun g => e.repr g.coord j) ht
        simpa only [he.orderedBasisTailProduct_leading hnil j] using hc
      rw [orderedBasisTailProduct_step, orderedBasisTailProduct_step, hc] at ht
      exact mul_left_cancel ht

theorem orderedBasisProduct_injective : Function.Injective (orderedBasisProduct e hnil) := by
  intro t u h
  funext j
  have ht := he.orderedBasisTailProduct_eq_of_product_eq hnil h j.val (Nat.le_of_lt j.isLt)
  have hc := congrArg (fun g => e.repr g.coord j) ht
  simpa only [he.orderedBasisTailProduct_leading hnil j] using hc

end Erdos3.IsCentralLieBasis

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

def coordinateGridModule (e : Basis ι ℚ L) (B : ℕ) : Submodule ℤ L where
  carrier := {x | e.equivFun x ∈ scaledIntegerGrid B}
  zero_mem' := ⟨fun _ => 0, by ext i; simp⟩
  add_mem' := by
    rintro x y ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨fun i => z i + w i, ?_⟩
    rw [map_add, hz, hw]
    ext i
    simp [mul_add]
  smul_mem' := by
    rintro n x ⟨z, hz⟩
    refine ⟨fun i => n * z i, ?_⟩
    rw [map_zsmul, hz]
    ext i
    simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]
    ring

theorem scaled_basis_mem_coordinateGridModule (e : Basis ι ℚ L) (B : ℕ) (i : ι) :
    (B : ℚ) • e i ∈ coordinateGridModule e B := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  ext j
  simp only [map_smul, Pi.smul_apply, Basis.equivFun_self, Int.cast_ite, Int.cast_one,
    Int.cast_zero]

theorem coordinateGrid_bracket_divisible (e : Basis ι ℚ L) (B D : ℕ)
    (hc : ∀ i j k, ∃ n : ℤ, (B : ℚ) * lieStructureConstants e i j k = (D : ℚ) * n)
    {a b : L} (ha : a ∈ coordinateGridModule e B) (hb : b ∈ coordinateGridModule e B) :
    ∃ z ∈ coordinateGridModule e B, ⁅a, b⁆ = (D : ℚ) • z := by
  classical
  choose c hc using hc
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  let w : ι → ℤ := fun k => ∑ ij : ι × ι, c ij.1 ij.2 k * u ij.1 * v ij.2
  let z : L := e.equivFun.symm ((B : ℚ) • fun k => (w k : ℚ))
  have hz : e.equivFun z = (B : ℚ) • fun k => (w k : ℚ) := e.equivFun.apply_symm_apply _
  refine ⟨z, ⟨w, hz⟩, ?_⟩
  apply e.equivFun.injective
  ext k
  rw [map_smul, hz]
  change e.repr ⁅a, b⁆ k = (D : ℚ) * ((B : ℚ) * (w k : ℚ))
  rw [lie_coordinate_formula]
  have hu' (i : ι) : e.repr a i = (B : ℚ) * (u i : ℚ) := congrFun hu i
  have hv' (i : ι) : e.repr b i = (B : ℚ) * (v i : ℚ) := congrFun hv i
  simp only [w, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [hu', hv']
  calc
    _ = (B : ℚ) * (((B : ℚ) * lieStructureConstants e ij.1 ij.2 k) * u ij.1 * v ij.2) := by ring
    _ = (D : ℚ) * ((B : ℚ) * ((c ij.1 ij.2 k : ℚ) * u ij.1 * v ij.2)) := by
      rw [hc]
      ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {X L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem rational_nat_smul_mem (M : Submodule ℤ L) {z : L} (hz : z ∈ M) (D : ℕ) :
    (D : ℚ) • z ∈ M := by
  rw [Nat.cast_smul_eq_nsmul ℚ]
  exact M.nsmul_mem hz D

theorem rightBracketList_mem_intModule (M : Submodule ℤ L)
    (hbr : ∀ a ∈ M, ∀ b ∈ M, ⁅a, b⁆ ∈ M)
    (f : X → L) (hf : ∀ x, f x ∈ M) (xs : List X) {z : L} (hz : z ∈ M) :
    rightBracketList f xs z ∈ M := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih => exact ih (hbr z hz (f x) (hf x))

theorem dynkinWord_mem_multiple (M : Submodule ℤ L) (D : ℕ)
    (hbr : ∀ a ∈ M, ∀ b ∈ M, ∃ z ∈ M, ⁅a, b⁆ = (D : ℚ) • z)
    (f : X → L) (hf : ∀ x, f x ∈ M) (w : FreeSemigroup X) (hw : w.tail ≠ []) :
    ∃ z ∈ M, dynkinWord f w = (D : ℚ) • z := by
  have hclosed : ∀ a ∈ M, ∀ b ∈ M, ⁅a, b⁆ ∈ M := by
    intro a ha b hb
    obtain ⟨z, hz, heq⟩ := hbr a ha b hb
    rw [heq]
    exact rational_nat_smul_mem M hz D
  cases htail : w.tail with
  | nil => exact False.elim (hw htail)
  | cons x xs =>
      obtain ⟨z, hz, heq⟩ := hbr (f w.head) (hf _) (f x) (hf _)
      refine ⟨rightBracketList f xs z, rightBracketList_mem_intModule M hclosed f hf xs hz, ?_⟩
      simp only [dynkinWord, htail, rightBracketList_cons, Module.End.mul_apply,
        rightBracket_apply, heq, map_smul]

theorem lieBCH_mem_of_divisible_brackets (M : Submodule ℤ L) (D : ℕ) {s : ℕ}
    (hs : 1 ≤ s)
    (hbr : ∀ a ∈ M, ∀ b ∈ M, ∃ z ∈ M, ⁅a, b⁆ = (D : ℚ) • z)
    (hc : ∀ w ∈ bchBracketSupport s, ∃ n : ℤ, (D : ℚ) * bchBracketCoefficient s w = (n : ℚ))
    {a b : L} (ha : a ∈ M) (hb : b ∈ M) : lieBCH s a b ∈ M := by
  classical
  rw [lieBCH_eq_add_nonlinear_sum hs]
  apply M.add_mem (M.add_mem ha hb)
  apply M.sum_mem
  intro w hw
  obtain ⟨hw, htail⟩ := Finset.mem_filter.mp hw
  have hf : ∀ i : Fin 2, ![a, b] i ∈ M := by
    intro i
    fin_cases i <;> assumption
  obtain ⟨z, hz, heq⟩ := dynkinWord_mem_multiple M D hbr ![a, b] hf w htail
  obtain ⟨n, hn⟩ := hc w hw
  rw [heq, smul_smul, mul_comm _ (D : ℚ), hn, Int.cast_smul_eq_zsmul ℚ]
  exact M.smul_mem n hz

theorem lieBCH_mem_of_divisible_brackets_nilpotent (M : Submodule ℤ L) (D : ℕ) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hbr : ∀ a ∈ M, ∀ b ∈ M, ∃ z ∈ M, ⁅a, b⁆ = (D : ℚ) • z)
    (hc : ∀ w ∈ bchBracketSupport s, ∃ n : ℤ, (D : ℚ) * bchBracketCoefficient s w = (n : ℚ))
    {a b : L} (ha : a ∈ M) (hb : b ∈ M) : lieBCH s a b ∈ M := by
  by_cases hs : 1 ≤ s
  · exact lieBCH_mem_of_divisible_brackets M D hs hbr hc ha hb
  · have hs0 : s = 0 := by omega
    subst s
    have hz : a = 0 := by
      have h : a ∈ LieModule.lowerCentralSeries ℚ L L 0 := by simp
      simpa only [hnil, LieSubmodule.mem_bot] using h
    rw [hz, lieBCH_zero_left hnil]
    exact hb

def intModuleBCHSubgroup (M : Submodule ℤ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hstable : ∀ a ∈ M, ∀ b ∈ M, lieBCH s a b ∈ M) :
    Subgroup (NilpotentLieBCHGroup L s hnil) where
  carrier := {g | g.coord ∈ M}
  one_mem' := M.zero_mem
  mul_mem' := by intro a b ha hb; exact hstable a.coord ha b.coord hb
  inv_mem' := by intro a ha; exact M.neg_mem ha

end Erdos3

end

section

namespace Erdos3

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem bchSubgroupCoordinates_repr (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (g : NilpotentLieBCHGroup L s hnil) :
    e.equivFun g.coord ∈ bchSubgroupCoordinates e Γ ↔ g ∈ Γ := by
  change (⟨e.equivFun.symm (e.equivFun g.coord)⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ ↔ _
  rw [LinearEquiv.symm_apply_apply]

end Erdos3

end

section

namespace Erdos3

open Module

noncomputable def bchIntegralDenominatorBound (s : ℕ) : ℕ :=
  bchCoefficientHeight s ^ (bchBracketSupport s).card

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

theorem exists_bch_stable_integral_grid (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (l : ℕ) (hl : 0 < l) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∃ B : ℕ, 0 < B ∧ l ∣ B ∧
      B ≤ bchIntegralDenominatorBound s * H ^ (Fintype.card ι ^ 3) * l ∧
      ∀ a ∈ coordinateGridModule e B, ∀ b ∈ coordinateGridModule e B,
        lieBCH s a b ∈ coordinateGridModule e B := by
  classical
  obtain ⟨D, hD, hDb, u, hu, _⟩ := exists_bch_integer_coefficients s
  obtain ⟨E, hE, hEb, c, hEcoeff, _⟩ := exists_bounded_integer_array
    (fun ijk : ι × (ι × ι) => lieStructureConstants e ijk.1 ijk.2.1 ijk.2.2)
    (fun ijk => hc ijk.1 ijk.2.1 ijk.2.2)
  have hEb' : E ≤ H ^ (Fintype.card ι ^ 3) := by
    simpa only [Fintype.card_prod, pow_succ, pow_zero, one_mul, mul_assoc] using hEb
  let B := (D * E) * l
  have hscaled (i j k : ι) :
      ∃ n : ℤ, (B : ℚ) * lieStructureConstants e i j k = (D : ℚ) * n := by
    refine ⟨(l : ℤ) * c (i, j, k), ?_⟩
    simp only [B, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, hEcoeff]
    ring
  refine ⟨B, Nat.mul_pos (Nat.mul_pos hD hE) hl, dvd_mul_left l (D * E),
    Nat.mul_le_mul_right l (Nat.mul_le_mul hDb hEb'), ?_⟩
  intro a ha b hb
  exact lieBCH_mem_of_divisible_brackets_nilpotent (coordinateGridModule e B) D hnil
    (fun x hx y hy => coordinateGrid_bracket_divisible e B D hscaled hx hy)
    (fun w hw => ⟨u w hw, (hu w hw).symm⟩) ha hb

def coordinateGridBCHSubgroup (e : Basis ι ℚ L) (B : ℕ) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hstable : ∀ a ∈ coordinateGridModule e B, ∀ b ∈ coordinateGridModule e B,
      lieBCH s a b ∈ coordinateGridModule e B) :
    Subgroup (NilpotentLieBCHGroup L s hnil) :=
  intModuleBCHSubgroup (coordinateGridModule e B) hnil hstable

theorem coordinateGridBCHSubgroup_coordinates (e : Basis ι ℚ L) (B : ℕ) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hstable : ∀ a ∈ coordinateGridModule e B, ∀ b ∈ coordinateGridModule e B,
      lieBCH s a b ∈ coordinateGridModule e B) :
    bchSubgroupCoordinates e (coordinateGridBCHSubgroup e B hnil hstable) = scaledIntegerGrid B := by
  ext x
  change e.equivFun (e.equivFun.symm x) ∈ scaledIntegerGrid B ↔ x ∈ scaledIntegerGrid B
  rw [LinearEquiv.apply_symm_apply]

theorem exists_integral_grid_subgroup (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ (B : ℕ) (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)),
      0 < B ∧ l ∣ B ∧ B ≤ bchIntegralDenominatorBound s * H ^ (Fintype.card ι ^ 3) * l ∧
      Λ ≤ Γ ∧ bchSubgroupCoordinates e Λ = scaledIntegerGrid B := by
  obtain ⟨B, hB, hdiv, hbound, hstable⟩ := exists_bch_stable_integral_grid e hnil l hl hc
  let Λ := coordinateGridBCHSubgroup e B hnil hstable
  have hcoords := coordinateGridBCHSubgroup_coordinates e B hnil hstable
  refine ⟨B, Λ, hB, hdiv, hbound, ?_, hcoords⟩
  intro g hg
  apply (bchSubgroupCoordinates_repr e Γ g).mp
  apply hinner
  apply scaledIntegerGrid_subset_of_dvd hdiv
  rw [← hcoords]
  exact (bchSubgroupCoordinates_repr e Λ g).mpr hg

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {X : Type*}

def finiteSeriesWeight (s : ℕ) (i : Fin 2 × Fin (s + 1)) : ℚ :=
  if i.1 = 0 then (i.2.val.factorial : ℚ)⁻¹ else (-1 : ℚ) ^ (i.2.val + 1) / i.2.val

def finiteSeriesDenominator (s : ℕ) : ℕ := arrayDenominator (finiteSeriesWeight s)

def finiteSeriesNumerator (s : ℕ) (i : Fin 2 × Fin (s + 1)) : ℤ :=
  clearedArray (finiteSeriesWeight s) i

def finiteSeriesNumeratorBound (s : ℕ) : ℕ :=
  1 + ∑ i, (finiteSeriesNumerator s i).natAbs

theorem finiteSeriesDenominator_pos (s : ℕ) : 0 < finiteSeriesDenominator s :=
  arrayDenominator_pos _

theorem finiteSeriesNumerator_cast (s : ℕ) (i : Fin 2 × Fin (s + 1)) :
    (finiteSeriesNumerator s i : ℚ) = (finiteSeriesDenominator s : ℚ) * finiteSeriesWeight s i :=
  clearedArray_cast _ _

theorem finiteSeriesNumerator_le (s : ℕ) (i : Fin 2 × Fin (s + 1)) :
    (finiteSeriesNumerator s i).natAbs ≤ finiteSeriesNumeratorBound s := by
  have h := Finset.single_le_sum (f := fun j => (finiteSeriesNumerator s j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact h.trans (Nat.le_add_left _ 1)

theorem finiteExp_freeCoefficientBound (s : ℕ) (x : X) :
    FreeCoefficientBound s (finiteSeriesDenominator s)
      ((s + 1) * finiteSeriesNumeratorBound s) (finiteExp (s + 1) (FreeAlgebra.ι ℚ x)) := by
  have hterm : ∀ i ∈ Finset.range (s + 1),
      FreeCoefficientBound s (finiteSeriesDenominator s) (finiteSeriesNumeratorBound s)
        ((i.factorial : ℚ)⁻¹ • (FreeAlgebra.ι ℚ x) ^ i) := by
    intro i hi
    let j : Fin 2 × Fin (s + 1) := (0, ⟨i, Finset.mem_range.mp hi⟩)
    have h := (FreeCoefficientBound.word s ((FreeMonoid.of x) ^ i)).smul
      (finiteSeriesNumerator_cast s j) (finiteSeriesNumerator_le s j)
    simpa only [j, finiteSeriesWeight, ite_true, mul_one, map_pow, freeWord_of] using h
  simpa only [finiteExp, Finset.card_range] using
    FreeCoefficientBound.sum_finset (Finset.range (s + 1)) _ hterm

theorem finiteLog_freeCoefficientBound {s D M : ℕ} {p : FreeAlgebra ℚ X}
    (hp : FreeCoefficientBound s D M p) :
    FreeCoefficientBound s (finiteSeriesDenominator s * D ^ s)
      ((s + 1) * finiteSeriesNumeratorBound s * (D + (s + 1) * M) ^ s) (finiteLog (s + 1) p) := by
  have hterm : ∀ i ∈ Finset.range (s + 1),
      FreeCoefficientBound s (finiteSeriesDenominator s * D ^ s)
        (finiteSeriesNumeratorBound s * (D + (s + 1) * M) ^ s)
        (((-1 : ℚ) ^ (i + 1) / i) • p ^ i) := by
    intro i hi
    have his : i ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    let j : Fin 2 × Fin (s + 1) := (1, ⟨i, Finset.mem_range.mp hi⟩)
    have h := ((hp.pow i).smul (finiteSeriesNumerator_cast s j)
      (finiteSeriesNumerator_le s j)).enlarge_denominator (D ^ (s - i))
    have hden : D ^ (s - i) * (finiteSeriesDenominator s * D ^ i) = finiteSeriesDenominator s * D ^ s := by
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel his]
    rw [hden] at h
    have hmass : D ^ (s - i) * (finiteSeriesNumeratorBound s * (((s + 1) * M) ^ i)) ≤
        finiteSeriesNumeratorBound s * (D + (s + 1) * M) ^ s := by
      calc
        _ = finiteSeriesNumeratorBound s * (D ^ (s - i) * (((s + 1) * M) ^ i)) := by ring
        _ ≤ finiteSeriesNumeratorBound s *
            ((D + (s + 1) * M) ^ (s - i) * (D + (s + 1) * M) ^ i) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
            (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel his]
    simpa only [j, finiteSeriesWeight, show (1 : Fin 2) ≠ 0 from by decide, ite_false] using h.mono hmass
  simpa only [finiteLog, Finset.card_range, mul_assoc] using
    FreeCoefficientBound.sum_finset (Finset.range (s + 1)) _ hterm

def bchProductDenominator (s n : ℕ) : ℕ :=
  finiteSeriesDenominator s * (finiteSeriesDenominator s ^ n) ^ s

def bchProductNumeratorBound (s n : ℕ) : ℕ :=
  (s + 1) * finiteSeriesNumeratorBound s *
    (finiteSeriesDenominator s ^ n + (s + 1) *
      ((((s + 1) * ((s + 1) * finiteSeriesNumeratorBound s)) ^ n) + finiteSeriesDenominator s ^ n)) ^ s

theorem bchProductDenominator_pos (s n : ℕ) : 0 < bchProductDenominator s n := by
  unfold bchProductDenominator
  exact Nat.mul_pos (finiteSeriesDenominator_pos s) (pow_pos (pow_pos (finiteSeriesDenominator_pos s) _) _)

theorem bchProductPolynomial_coefficient_bound (s : ℕ) (xs : List X) :
    FreeCoefficientBound s (bchProductDenominator s xs.length) (bchProductNumeratorBound s xs.length)
      (bchProductPolynomial s xs) := by
  have hprod := FreeCoefficientBound.list_prod
    (xs.map (fun x => finiteExp (s + 1) (FreeAlgebra.ι ℚ x))) (by
      intro p hp
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      exact finiteExp_freeCoefficientBound s x)
  simp only [List.length_map] at hprod
  have hone := (FreeCoefficientBound.one (X := X) s).enlarge_denominator
    (finiteSeriesDenominator s ^ xs.length)
  simp only [mul_one] at hone
  have hsub := hprod.add_same hone.neg
  rw [← sub_eq_add_neg] at hsub
  exact finiteLog_freeCoefficientBound hsub

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem exists_bchLatticeSeparationRadius_inv_exp_bound (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H l : ℕ) (p : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      1 / bchLatticeSeparationRadius s d H l ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hmetric⟩ := exists_bchBoxMetricConstant_exp_bound s 0
  refine ⟨C + 5, by omega, ?_⟩
  intro d H l p hp hd hH hl
  have hunit : ((1 : ℝ≥0) : ℝ) ≤ Real.exp ((p + 2) ^ 0) := by
    simpa only [NNReal.coe_one, pow_zero] using Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hA := bchBoxCoordinateBound_nonneg s d H (B := 1) (by norm_num)
  have hAq := (bchBoxCoordinateBound_le_bchBoxMetricConstant s d H 1).trans
    (hmetric d H 1 p hp hd hH hunit)
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hpq : p ≤ (p + C) ^ C := by
    apply (show p ≤ p + C by linarith).trans
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + C) (by omega : 1 ≤ C)
  have hprod := inverse_radius_product_exp_bound hA (by positivity : 0 ≤ (p + C) ^ C)
    hAq (hl.trans (Real.exp_le_exp.mpr hpq))
  calc
    1 / bchLatticeSeparationRadius s d H l =
        ((l : ℝ) + 1) * (bchBoxCoordinateBound s d H 1 + 1) := by
      simp only [bchLatticeSeparationRadius, bchLogMetricConstant, NNReal.toReal]
      field_simp
      norm_num
    _ ≤ 4 * ((l : ℝ) + 1) * (bchBoxCoordinateBound s d H 1 + 1) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ l + 1 by positivity) (by linarith : 0 ≤ bchBoxCoordinateBound s d H 1 + 1)]
    _ ≤ Real.exp (2 * (p + C) ^ C + 16) := hprod
    _ ≤ _ := Real.exp_le_exp.mpr (enlarged_power_dominates_twice_add_sixteen hp C hC)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def quotientCoordinateRadius (δ K : ℝ) (d : ℕ) : ℝ :=
  δ / (δ + 4 * K ^ 2 * (d + 1))

theorem quotientCoordinateRadius_pos {δ K : ℝ} (hδ : 0 < δ) (d : ℕ) :
    0 < quotientCoordinateRadius δ K d := by
  unfold quotientCoordinateRadius
  positivity

theorem quotientCoordinateRadius_le_one {δ K : ℝ} (hδ : 0 < δ) (d : ℕ) :
    quotientCoordinateRadius δ K d ≤ 1 := by
  unfold quotientCoordinateRadius
  apply (div_le_one (by positivity)).mpr
  nlinarith [sq_nonneg K, Nat.cast_nonneg (α := ℝ) d,
    mul_nonneg (sq_nonneg K) (show (0 : ℝ) ≤ d + 1 by positivity)]

theorem quotientCoordinateRadius_small {δ K : ℝ} (hδ : 0 < δ) (d : ℕ) :
    4 * K ^ 2 * (d + 1) * quotientCoordinateRadius δ K d ≤ δ := by
  unfold quotientCoordinateRadius
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg δ]

theorem quotientCoordinateRadius_inverse {δ K : ℝ} (hδ : 0 < δ) (d : ℕ) :
    1 / quotientCoordinateRadius δ K d = 1 + 4 * K ^ 2 * (d + 1) * (1 / δ) := by
  unfold quotientCoordinateRadius
  field_simp

theorem quotientCoordinateRadius_inverse_power_budget (A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B)
    {δ K p : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hp : 0 ≤ p) (d : ℕ) (hd : (d : ℝ) ≤ p)
    (hδp : 1 / δ ≤ Real.exp ((p + A) ^ A)) (hKp : K ≤ Real.exp ((p + B) ^ B)) :
    1 / quotientCoordinateRadius δ K d ≤ Real.exp ((p + (A + B + 3 : ℕ)) ^ (A + B + 3)) := by
  let C := A + B
  let q := (p + C) ^ C
  have hC : 2 ≤ C := by dsimp [C]; omega
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqδ : 1 / δ ≤ Real.exp q := hδp.trans (Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := A) (D := C) hp (by omega) (by dsimp [C]; omega)))
  have hqK : K ≤ Real.exp q := hKp.trans (Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := B) (D := C) hp (by omega) (by dsimp [C]; omega)))
  have hpq : p + 1 ≤ q := by
    simpa only [Nat.cast_one, pow_one] using
      shifted_power_self_mono (C := 1) (D := C) hp le_rfl (by omega)
  have hdim : (d : ℝ) + 1 ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
  have hproduct : K ^ 2 * ((d : ℝ) + 1) * (1 / δ) ≤ Real.exp (4 * q) := by
    calc
      _ ≤ (Real.exp q) ^ 2 * Real.exp q * Real.exp q := by gcongr
      _ = (Real.exp q) ^ 4 := by ring
      _ = _ := (Real.exp_nat_mul q 4).symm
  have hfive : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hbasic : 1 / quotientCoordinateRadius δ K d ≤ Real.exp (4 * q + 4) := by
    rw [quotientCoordinateRadius_inverse hδ]
    calc
      _ ≤ 5 * Real.exp (4 * q) := by nlinarith [Real.one_le_exp (show 0 ≤ 4 * q by positivity)]
      _ ≤ Real.exp 4 * Real.exp (4 * q) := mul_le_mul_of_nonneg_right hfive (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply hbasic.trans
  apply Real.exp_le_exp.mpr
  let t : ℝ := p + (C + 3 : ℕ)
  have ht : 5 ≤ t := by
    have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    push_cast
    linarith
  have hpow : 1 ≤ t ^ C := one_le_pow₀ (by linarith)
  have hqt : q ≤ t ^ C := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [t]
    push_cast
    linarith
  calc
    4 * q + 4 ≤ 8 * t ^ C := by linarith
    _ ≤ t ^ 2 * t ^ C := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = t ^ (C + 2) := by rw [← pow_add, Nat.add_comm]
    _ ≤ t ^ (C + 3) := pow_le_pow_right₀ (by linarith) (by omega)

theorem product_two_power_bounds (A : ℕ) (hA : 2 ≤ A) {x y p : ℝ}
    (hy : 0 ≤ y) (hp : 0 ≤ p)
    (hx : x ≤ Real.exp ((p + A) ^ A)) (hyb : y ≤ Real.exp ((p + A) ^ A)) :
    x * y ≤ Real.exp ((p + (A + 5 : ℕ)) ^ (A + 5)) := by
  calc
    x * y ≤ Real.exp ((p + A) ^ A) * Real.exp ((p + A) ^ A) :=
      mul_le_mul hx hyb hy (Real.exp_nonneg _)
    _ = Real.exp (2 * (p + A) ^ A) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2 * (p + A) ^ A + 16) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := Real.exp_le_exp.mpr (enlarged_power_dominates_twice_add_sixteen hp A hA)

theorem quotient_chart_parameter_budget (A B E F : ℕ)
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hE : 2 ≤ E) (hF : 2 ≤ F)
    {δ C U V p : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hp : 0 ≤ p) (d : ℕ) (hd : (d : ℝ) ≤ p)
    (hδp : 1 / δ ≤ Real.exp ((p + A) ^ A)) (hCp : C ≤ Real.exp ((p + B) ^ B))
    (hUp : U ≤ Real.exp ((p + E) ^ E)) (hVp : V ≤ Real.exp ((p + F) ^ F)) :
    let D := A + B + E + F + 10
    1 / quotientCoordinateRadius δ C d ≤ Real.exp ((p + D) ^ D) ∧
      C * U ≤ Real.exp ((p + D) ^ D) ∧ V * C ≤ Real.exp ((p + D) ^ D) := by
  let T := A + B + E + F + 5
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hshift {N : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) :
      Real.exp ((p + N) ^ N) ≤ Real.exp ((p + T) ^ T) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hp hN hNT)
  have hCq := hCp.trans (hshift (by omega) (by dsimp [T]; omega))
  have hUq := hUp.trans (hshift (by omega) (by dsimp [T]; omega))
  have hVq := hVp.trans (hshift (by omega) (by dsimp [T]; omega))
  have hCU := product_two_power_bounds T hT hU hp hCq hUq
  have hVC := product_two_power_bounds T hT hC hp hVq hCq
  have hr := quotientCoordinateRadius_inverse_power_budget A B hA hB hδ hC hp d hd hδp hCp
  have hr' : 1 / quotientCoordinateRadius δ C d ≤ Real.exp ((p + (T + 5 : ℕ)) ^ (T + 5)) :=
    hr.trans (Real.exp_le_exp.mpr (shifted_power_self_mono (C := A + B + 3) (D := T + 5)
      hp (by omega) (by dsimp [T]; omega)))
  have heq : T + 5 = A + B + E + F + 10 := rfl
  simpa only [heq] using And.intro hr' (And.intro hCU hVC)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

def bchProductCoefficientBase (s : ℕ) : ℕ :=
  2 * s + 4 + finiteSeriesDenominator s +
    (s + 1) * ((s + 1) * finiteSeriesNumeratorBound s) + finiteSeriesNumeratorBound s

def bchProductCoefficientHeight (s n : ℕ) : ℕ :=
  bchProductCoefficientBase s ^ ((s + 2) * (n + 2))

theorem bchProductCoefficientBase_pos (s : ℕ) : 0 < bchProductCoefficientBase s := by
  unfold bchProductCoefficientBase
  omega

theorem bchProductDenominator_le_height (s n : ℕ) :
    bchProductDenominator s n ≤ bchProductCoefficientHeight s n := by
  let B := bchProductCoefficientBase s
  have hB : 1 ≤ B := bchProductCoefficientBase_pos s
  have hD : finiteSeriesDenominator s ≤ B := by dsimp [B, bchProductCoefficientBase]; omega
  unfold bchProductDenominator bchProductCoefficientHeight
  change finiteSeriesDenominator s * (finiteSeriesDenominator s ^ n) ^ s ≤ B ^ ((s + 2) * (n + 2))
  calc
    _ ≤ B * (B ^ n) ^ s := Nat.mul_le_mul hD (Nat.pow_le_pow_left (Nat.pow_le_pow_left hD _) _)
    _ = B ^ (1 + n * s) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right hB (by nlinarith)

theorem bchProductNumeratorBound_le_height (s n : ℕ) :
    bchProductNumeratorBound s n ≤ bchProductCoefficientHeight s n := by
  let B := bchProductCoefficientBase s
  let A := (s + 1) * ((s + 1) * finiteSeriesNumeratorBound s)
  have hB : 1 ≤ B := bchProductCoefficientBase_pos s
  have hD : finiteSeriesDenominator s ≤ B := by dsimp [B, bchProductCoefficientBase]; omega
  have hA : A ≤ B := by dsimp [A, B, bchProductCoefficientBase]; omega
  have hs : s + 1 ≤ B := by dsimp [B, bchProductCoefficientBase]; omega
  have hU : finiteSeriesNumeratorBound s ≤ B := by dsimp [B, bchProductCoefficientBase]; omega
  have hsum : finiteSeriesDenominator s ^ n + (s + 1) * (A ^ n + finiteSeriesDenominator s ^ n) ≤
      B ^ (n + 1) := by
    calc
      _ ≤ B ^ n + (s + 1) * (B ^ n + B ^ n) :=
        Nat.add_le_add (Nat.pow_le_pow_left hD _)
          (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.pow_le_pow_left hA _) (Nat.pow_le_pow_left hD _)))
      _ = (2 * s + 3) * B ^ n := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ (by dsimp [B, bchProductCoefficientBase]; omega)
      _ = _ := (pow_succ' B n).symm
  unfold bchProductNumeratorBound bchProductCoefficientHeight
  change (s + 1) * finiteSeriesNumeratorBound s *
    (finiteSeriesDenominator s ^ n + (s + 1) * (A ^ n + finiteSeriesDenominator s ^ n)) ^ s ≤
      B ^ ((s + 2) * (n + 2))
  calc
    _ ≤ (B * B) * (B ^ (n + 1)) ^ s :=
      Nat.mul_le_mul (Nat.mul_le_mul hs hU) (Nat.pow_le_pow_left hsum _)
    _ = B ^ (2 + (n + 1) * s) := by rw [← pow_two, ← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hB (by nlinarith)

variable {X : Type*}

theorem bchProductWordCoefficient_height (s : ℕ) (xs : List X) (w : FreeMonoid X)
    (hw : w.length ≤ s) :
    RationalHeightLE (freeWordCoefficients (bchProductPolynomial s xs) w)
      (bchProductCoefficientHeight s xs.length) := by
  exact ((bchProductPolynomial_coefficient_bound s xs).rationalHeight
    (bchProductDenominator_pos s xs.length) w hw).mono
      (max_le (bchProductDenominator_le_height s xs.length) (bchProductNumeratorBound_le_height s xs.length))

theorem bchProductBracketCoefficient_height (s : ℕ) (xs : List X) {w : FreeSemigroup X}
    (hw : w ∈ bchProductBracketSupport s xs) :
    RationalHeightLE (bchProductBracketCoefficient s xs w)
      (bchProductCoefficientHeight s xs.length * (s + 1)) := by
  have hlen := bchProductBracketSupport_length s xs hw
  have hword := bchProductWordCoefficient_height s xs w.toFreeMonoid
    (by simpa only [freeSemigroup_toFreeMonoid_length] using hlen)
  have hinv : RationalHeightLE ((w.length : ℚ)⁻¹) (s + 1) := by
    have hpos : 0 < w.length := by change 0 < w.tail.length + 1; omega
    have h := rationalHeightLE_fraction (1 : ℤ) (w.length : ℤ)
      (by exact_mod_cast hpos.ne') (H := s + 1) (by simp)
      (by simpa only [Int.natAbs_natCast] using hlen.trans (Nat.le_succ s))
    simpa only [Int.cast_one, Int.cast_natCast, one_div] using h
  rw [bchProductBracketCoefficient, bchProductWordCoefficients_eq, if_pos hlen, div_eq_mul_inv]
  exact hword.mul hinv

variable {ι : Type*} [Fintype ι]

theorem bchProductCoordinatePolynomial_height (c : ι → ι → ι → ℚ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (c i j k) H) (s : ℕ) (xs : List X) (k : ι) :
    RationalPolynomialHeightLE (bchProductCoordinatePolynomial c s xs k)
      (((bchProductBracketSupport s xs).card + 1) *
        (bchProductCoefficientHeight s xs.length * (s + 1) *
          lieCoordinateHeight (Fintype.card ι) H s) ^ (bchProductBracketSupport s xs).card) := by
  apply RationalPolynomialHeightLE.sum_finset
  intro w hw
  exact RationalPolynomialHeightLE.C_mul (bchProductBracketCoefficient_height s xs hw)
    ((dynkinCoordinatePolynomial_height c hc w k).mono
      (lieCoordinateHeight_mono_length _ _ (bchProductBracketSupport_length s xs hw)))

end Erdos3

end

section

namespace Erdos3

theorem bchProductCoefficientHeight_le_exp (s n C : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hB : bchProductCoefficientBase s ≤ C) (hs : s + 2 ≤ C) :
    (bchProductCoefficientHeight s n : ℝ) ≤ Real.exp ((p + C) ^ 3) := by
  let t : ℝ := p + C
  have hbase : (bchProductCoefficientBase s : ℝ) ≤ t := by
    have h := (Nat.cast_le (α := ℝ)).mpr hB
    dsimp [t]
    linarith
  have hs' : (s : ℝ) + 2 ≤ t := by
    have h : (s : ℝ) + 2 ≤ C := by exact_mod_cast hs
    dsimp [t]
    linarith
  have hn' : (n : ℝ) + 2 ≤ t := by
    have hC : (2 : ℝ) ≤ C := by exact_mod_cast (show 2 ≤ C by omega)
    dsimp [t]
    linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have he : (bchProductCoefficientBase s : ℝ) ≤ Real.exp (bchProductCoefficientBase s) := by
    have h := Real.add_one_le_exp (bchProductCoefficientBase s)
    linarith
  unfold bchProductCoefficientHeight
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (bchProductCoefficientBase s)) ^ ((s + 2) * (n + 2)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) he _
    _ = Real.exp ((((s + 2) * (n + 2) : ℕ) : ℝ) * bchProductCoefficientBase s) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (t * t * t) := by
      apply Real.exp_le_exp.mpr
      push_cast
      exact mul_le_mul (mul_le_mul hs' hn' (by positivity) ht) hbase (by positivity) (by positivity)
    _ = _ := by congr 1; dsimp [t]; ring

theorem exists_bchProductCoordinatePolynomial_exp_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X ι : Type*} [Fintype X] [Fintype ι]
      (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ) (xs : List X),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      (xs.length : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      ∀ k m, (((bchProductCoordinatePolynomial c s xs k).coeff m).num.natAbs : ℝ) ≤
          Real.exp ((p + C) ^ C) ∧
        (((bchProductCoordinatePolynomial c s xs k).coeff m).den : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  let C := bchProductCoefficientBase s + 5 * s + 10
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  intro X ι _ _ c H p xs hp hd hX hn hH hc k m
  let t : ℝ := p + C
  have ht : 2 ≤ t := by
    have h : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    linarith
  have hshift : p + 2 ≤ t := by
    have h : (2 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp [t]
    linarith
  have hs : (s : ℝ) + 1 ≤ t := by
    have h : (s : ℝ) + 1 ≤ C := by exact_mod_cast (show s + 1 ≤ C by dsimp [C]; omega)
    dsimp [t]
    linarith
  have hword : (bchProductCoefficientHeight s xs.length : ℝ) ≤ Real.exp (t ^ (3 * s + 3)) := by
    apply (bchProductCoefficientHeight_le_exp s xs.length C hp hn
      (by dsimp [C]; omega) (by dsimp [C]; omega)).trans
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) (by omega))
  have hsbound : ((s + 1 : ℕ) : ℝ) ≤ Real.exp (t ^ (3 * s + 3)) := by
    have h1 : t ≤ t ^ (3 * s + 3) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t)
        (show 1 ≤ 3 * s + 3 by omega)
    have h2 := Real.add_one_le_exp (t ^ (3 * s + 3))
    push_cast
    linarith
  have hlie : (lieCoordinateHeight (Fintype.card ι) H s : ℝ) ≤ Real.exp (t ^ (3 * s + 3)) := by
    apply (lieCoordinateHeight_le_exp (Fintype.card ι) H s hp hd hH).trans
    apply Real.exp_le_exp.mpr
    exact (pow_le_pow_left₀ (by linarith) hshift _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hproduct : ((bchProductCoefficientHeight s xs.length * (s + 1) *
        lieCoordinateHeight (Fintype.card ι) H s : ℕ) : ℝ) ≤ Real.exp (t ^ (3 * s + 5)) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ Real.exp (t ^ (3 * s + 3)) * Real.exp (t ^ (3 * s + 3)) * Real.exp (t ^ (3 * s + 3)) :=
        mul_le_mul (mul_le_mul hword hsbound (by positivity) (by positivity)) hlie
          (by positivity) (by positivity)
      _ = Real.exp (3 * t ^ (3 * s + 3)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [show 3 * s + 5 = (3 * s + 3) + 2 by omega, pow_add t (3 * s + 3) 2]
        have hsq : 3 ≤ t ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ t ^ (3 * s + 3))]
  have hcard : ((bchProductBracketSupport s xs).card : ℝ) ≤ t ^ (s + 1) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (bchProductBracketSupport_card_le s xs)
    push_cast at h
    apply h.trans
    calc
      ((s : ℝ) + 1) * ((Fintype.card X : ℝ) + 1) ^ s ≤ t * t ^ s :=
        mul_le_mul hs (pow_le_pow_left₀ (by positivity) (by linarith) _)
          (by positivity) (by positivity)
      _ = _ := (pow_succ' t s).symm
  have hsum := rational_sum_cost_le_exp (bchProductBracketSupport s xs).card
    (bchProductCoefficientHeight s xs.length * (s + 1) * lieCoordinateHeight (Fintype.card ι) H s)
    (p := t - 2) (by linarith) (3 * s + 5) (s + 1)
    (by simpa only [sub_add_cancel] using hproduct) (by simpa only [sub_add_cancel] using hcard)
  have hfinal : (((bchProductBracketSupport s xs).card + 1) *
      (bchProductCoefficientHeight s xs.length * (s + 1) * lieCoordinateHeight (Fintype.card ι) H s) ^
        (bchProductBracketSupport s xs).card : ℕ) ≤ Real.exp (t ^ C) := by
    apply hsum.trans
    apply Real.exp_le_exp.mpr
    rw [sub_add_cancel]
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hheight := bchProductCoordinatePolynomial_height c hc s xs k m
  exact ⟨(Nat.cast_le.mpr hheight.1).trans hfinal, (Nat.cast_le.mpr hheight.2).trans hfinal⟩

theorem exists_bch_product_coordinate_polynomials_exp_height (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X ι R L : Type*} [Fintype X] [Fintype ι]
      [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L]
      [IsScalarTower ℚ R L] (e : Module.Basis ι R L) (c : ι → ι → ι → ℚ)
      (H : ℕ) (p : ℝ) (xs : List X),
      (∀ i j k, algebraMap ℚ R (c i j k) = e.repr ⁅e i, e j⁆ k) →
      LieModule.lowerCentralSeries ℚ L L s = ⊥ →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      (xs.length : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      ∃ P : ι → MvPolynomial (X × ι) ℚ,
        (∀ (f : X → L) k,
          MvPolynomial.aeval (fun xi : X × ι => e.repr (f xi.1) xi.2) (P k) =
            e.repr (lieBCHList s f xs) k) ∧
        (∀ k, (P k).totalDegree ≤ s) ∧
        (∀ k, (P k).support.card ≤ (s + 1) * (Fintype.card X * Fintype.card ι + 1) ^ s) ∧
        ∀ k m, (((P k).coeff m).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          (((P k).coeff m).den : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hbudget⟩ := exists_bchProductCoordinatePolynomial_exp_budget s
  refine ⟨C, hC, ?_⟩
  intro X ι R L _ _ _ _ _ _ _ _ e c H p xs hstructure hnil hp hd hX hn hH hc
  refine ⟨bchProductCoordinatePolynomial c s xs, ?_,
    bchProductCoordinatePolynomial_totalDegree c s xs,
    bchProductCoordinatePolynomial_support_card c s xs, hbudget c H p xs hp hd hX hn hH hc⟩
  intro f k
  exact bchProductCoordinatePolynomial_eval_over e c hstructure s hnil f xs k

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial

theorem exists_bch_product_box_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X ι L : Type*} [Fintype X] [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (xs : List X) (f : X → L) (B : ℝ),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      LieModule.lowerCentralSeries ℚ L L s = ⊥ →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      (xs.length : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      1 ≤ B → (∀ x i, |e.repr (f x) i| ≤ B) →
      ∀ i, |e.repr (lieBCHList s f xs) i| ≤
        ((s + 1) * (Fintype.card X * Fintype.card ι + 1) ^ s : ℕ) *
          Real.exp ((p + C) ^ C) * B ^ s := by
  obtain ⟨C, hC, hpoly⟩ := exists_bch_product_coordinate_polynomials_exp_height s
  refine ⟨C, hC, ?_⟩
  intro X ι L _ _ _ _ _ _ e c H p xs f B hstructure hnil hp hd hX hn hH hc hB hf i
  obtain ⟨P, heval, hdegree, hcard, hheight⟩ :=
    hpoly e c H p xs hstructure hnil hp hd hX hn hH hc
  rw [← heval f i]
  have hbound := abs_aeval_le_box_bound (P i)
    (fun xi : X × ι => e.repr (f xi.1) xi.2)
    (Real.exp_nonneg _) hB
    (fun m => (rational_abs_real_le_numerator _).trans (hheight i m).1)
    (fun xi => hf xi.1 xi.2) (hdegree i)
  apply hbound.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard i)) (Real.exp_nonneg _))
    (pow_nonneg (by linarith) _)

end Erdos3

end

section

namespace Erdos3

open Module

theorem bch_box_expression_le_exp (s a C n d : ℕ) (hC : 2 ≤ C) {p : ℝ}
    (hp : 0 ≤ p) (hn : n ≤ s) (hd : (d : ℝ) ≤ p) :
    (((s + 1) * (n * d + 1) ^ s : ℕ) : ℝ) *
      Real.exp ((p + s + C) ^ C) * (Real.exp ((p + 2) ^ a)) ^ s ≤
        Real.exp ((p + (C + 3 * s + a + 10)) ^ (C + 3 * s + a + 10)) := by
  let D := C + 3 * s + a + 10
  let t := p + D
  have hD : 3 ≤ D := by dsimp [D]; omega
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have ht : 3 ≤ t := by dsimp [t]; linarith
  have hs : (s : ℝ) + 1 ≤ t := by
    have h : s + 1 ≤ D := by dsimp [D]; omega
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    dsimp [t]
    push_cast at h'
    linarith
  have hp2 : p + 2 ≤ t := by dsimp [t]; linarith
  have hn' : (n : ℝ) ≤ t := (Nat.cast_le.mpr hn).trans (by linarith)
  have hd' : (d : ℝ) ≤ t := hd.trans (by linarith)
  have hbase : ((n * d + 1 : ℕ) : ℝ) ≤ t ^ 3 := by
    have hnd := mul_le_mul hn' hd' (Nat.cast_nonneg d) (by linarith : 0 ≤ t)
    push_cast
    nlinarith [sq_nonneg (t - 1)]
  have hcount : (((s + 1) * (n * d + 1) ^ s : ℕ) : ℝ) ≤ t ^ (3 * s + 1) := by
    push_cast at hbase
    push_cast
    calc
      _ ≤ t * (t ^ 3) ^ s :=
        mul_le_mul hs (pow_le_pow_left₀ (by positivity) hbase s) (by positivity) (by linarith)
      _ = t ^ (3 * s + 1) := by rw [← pow_mul, pow_succ']
  have hcount' : (((s + 1) * (n * d + 1) ^ s : ℕ) : ℝ) ≤ Real.exp (t ^ (D - 1)) := by
    have he : 3 * s + 1 ≤ D - 1 := by dsimp [D]; omega
    apply hcount.trans
    apply (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) he).trans
    linarith [Real.add_one_le_exp (t ^ (D - 1))]
  have hshift : p + s + C ≤ t := by
    have h : s + C ≤ D := by dsimp [D]; omega
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    dsimp [t]
    push_cast at h'
    linarith
  have hcoef : Real.exp ((p + s + C) ^ C) ≤ Real.exp (t ^ (D - 1)) := by
    apply Real.exp_le_exp.mpr
    apply (pow_le_pow_left₀ (by positivity) hshift C).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega)
  have hinput : (Real.exp ((p + 2) ^ a)) ^ s ≤ Real.exp (t ^ (D - 1)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ t * t ^ a :=
        mul_le_mul (by linarith : (s : ℝ) ≤ t)
          (pow_le_pow_left₀ (by linarith) hp2 a) (by positivity) (by linarith)
      _ = t ^ (a + 1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega)
  calc
    _ ≤ Real.exp (t ^ (D - 1)) * Real.exp (t ^ (D - 1)) * Real.exp (t ^ (D - 1)) :=
      mul_le_mul (mul_le_mul hcount' hcoef (by positivity) (by positivity)) hinput
        (by positivity) (by positivity)
    _ = Real.exp (3 * t ^ (D - 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (t ^ D) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ t * t ^ (D - 1) := mul_le_mul_of_nonneg_right ht (by positivity)
        _ = t ^ D := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ D)]
    _ = _ := by simp [t, D]

theorem exists_bch_group_product_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (rs : List (NilpotentLieBCHGroup L s hnil)),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → rs.length ≤ s →
      (H : ℝ) ≤ Real.exp p → (∀ i j k, RationalHeightLE (c i j k) H) →
      (∀ r ∈ rs, ∀ i, |e.repr r.coord i| ≤ Real.exp ((p + 2) ^ a)) →
      ∀ i, |e.repr rs.prod.coord i| ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hbox⟩ := exists_bch_product_box_bound s
  refine ⟨C + 3 * s + a + 10, by omega, ?_⟩
  intro ι L _ _ _ _ _ e c H p hnil rs hstructure hp hd hn hH hc hrs i
  let f : Fin rs.length → L := fun j => (rs.get j).coord
  let xs := List.finRange rs.length
  have hlen : (xs.length : ℝ) ≤ p + s := by
    have hn' : (rs.length : ℝ) ≤ s := by exact_mod_cast hn
    simpa only [xs, List.length_finRange] using hn'.trans (by linarith)
  have hlabels : (Fintype.card (Fin rs.length) : ℝ) ≤ p + s := by
    simpa only [Fintype.card_fin, xs, List.length_finRange] using hlen
  have hbound := hbox e c H (p + s) xs f (Real.exp ((p + 2) ^ a)) hstructure hnil
    (by positivity) (hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) s])) hlabels hlen
    (hH.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) s]))) hc
    (Real.one_le_exp (by positivity))
    (fun j k => hrs (rs.get j) (List.get_mem _ _) k) i
  have hmap : (xs.map (fun j => (⟨f j⟩ : NilpotentLieBCHGroup L s hnil))) = rs := by
    change (List.finRange rs.length).map rs.get = rs
    exact List.map_get_finRange rs
  have hcoord := lieBCHList_group_prod s hnil f xs
  rw [hmap] at hcoord
  rw [← hcoord, Fintype.card_fin] at hbound
  exact hbound.trans (by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      bch_box_expression_le_exp s a C rs.length (Fintype.card ι) hC hp hn hd)

end Erdos3

end

section

namespace Erdos3

open Module

theorem bch_triple_box_expression_le_exp (s a C d : ℕ) (hC : 2 ≤ C) {p : ℝ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) :
    (((s + 1) * (3 * d + 1) ^ s : ℕ) : ℝ) * Real.exp ((p + 3 + C) ^ C) *
      (Real.exp ((p + 2) ^ a)) ^ s ≤
      Real.exp ((p + (C + 3 * (s + 3) + a + 10)) ^ (C + 3 * (s + 3) + a + 10)) := by
  have hcount : (s + 1) * (3 * d + 1) ^ s ≤ (s + 3 + 1) * (3 * d + 1) ^ (s + 3) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hcoef : Real.exp ((p + 3 + C) ^ C) ≤ Real.exp ((p + (s + 3) + C) ^ C) := by
    apply Real.exp_le_exp.mpr
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hinput : (Real.exp ((p + 2) ^ a)) ^ s ≤ (Real.exp ((p + 2) ^ a)) ^ (s + 3) :=
    pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (by omega)
  apply le_trans (mul_le_mul (mul_le_mul (Nat.cast_le.mpr hcount) hcoef
    (by positivity) (by positivity)) hinput (by positivity) (by positivity))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    bch_box_expression_le_exp (s + 3) a C 3 d hC hp (by omega) hd

theorem exists_bch_triple_product_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (u v w : NilpotentLieBCHGroup L s hnil),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      (∀ i, |e.repr u.coord i| ≤ Real.exp ((p + 2) ^ a)) →
      (∀ i, |e.repr v.coord i| ≤ Real.exp ((p + 2) ^ a)) →
      (∀ i, |e.repr w.coord i| ≤ Real.exp ((p + 2) ^ a)) →
      ∀ i, |e.repr (u * v * w).coord i| ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C, hC, hbox⟩ := exists_bch_product_box_bound s
  refine ⟨C + 3 * (s + 3) + a + 10, by omega, ?_⟩
  intro ι L _ _ _ _ _ e c H p hnil u v w hstructure hp hd hH hc hu hv hw i
  let f : Fin 3 → L := ![u.coord, v.coord, w.coord]
  let xs : List (Fin 3) := [0, 1, 2]
  have hcoords (j : Fin 3) (k : ι) : |e.repr (f j) k| ≤ Real.exp ((p + 2) ^ a) := by
    fin_cases j
    · exact hu k
    · exact hv k
    · exact hw k
  have hbound := hbox e c H (p + 3) xs f (Real.exp ((p + 2) ^ a)) hstructure hnil
    (by linarith) (hd.trans (by linarith))
    (by norm_num only [Fintype.card_fin, Nat.cast_ofNat]; linarith)
    (by simp only [xs, List.length_cons, List.length_nil]; norm_num; linarith)
    (hH.trans (Real.exp_le_exp.mpr (by linarith))) hc
    (Real.one_le_exp (by positivity)) hcoords i
  have heq : lieBCHList s f xs = (u * v * w).coord := by
    simpa [xs, f, mul_assoc] using
      (lieBCHList_group_prod s hnil f xs).symm
  rw [heq, Fintype.card_fin] at hbound
  exact hbound.trans (by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      bch_triple_box_expression_le_exp s a C (Fintype.card ι) hC hp hd)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped NNReal

theorem coordinateLipschitzBound_power_budget (d D : ℕ) (hD : 2 ≤ D) (B : ℝ≥0)
    {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hB : (B : ℝ) ≤ Real.exp ((p + D) ^ D)) :
    (coordinateLipschitzBound d d B : ℝ) ≤
      Real.exp ((p + ((D + 2) * 2 : ℕ)) ^ ((D + 2) * 2)) := by
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hq : 0 ≤ (p + D) ^ D := by positivity
  have hpq : p ≤ (p + D) ^ D := by
    calc
      p ≤ p + D := by linarith
      _ ≤ (p + D) ^ D := by
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + D)
          (by omega : 1 ≤ D)
  apply (coordinateLipschitzBound_le_exp d d B hq (hd.trans hpq) (hd.trans hpq) hB).trans
  apply Real.exp_le_exp.mpr
  have hshift := shifted_power_budget_le (p := p + D - 2) (by linarith) D 2
  rw [show p + D - 2 + 2 = p + D by ring] at hshift
  apply hshift.trans
  apply pow_le_pow_left₀ (by positivity)
  have hDE : D ≤ (D + 2) * 2 := by omega
  exact add_le_add le_rfl (Nat.cast_le.mpr hDE)

theorem exists_bch_conjugation_basis_exp_bound (s r : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (a : NilpotentLieBCHGroup L s hnil),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      (∀ i, |e.repr a.coord i| ≤ Real.exp ((p + 2) ^ r)) →
      ∀ i k, |e.repr (a * (⟨e i⟩ : NilpotentLieBCHGroup L s hnil) * a⁻¹).coord k| ≤
        Real.exp ((p + D) ^ D) := by
  classical
  obtain ⟨D, hD, hprod⟩ := exists_bch_triple_product_exp_bound s r
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ e c H p hnil a hstructure hp hd hH hc ha i k
  apply hprod e c H p hnil a ⟨e i⟩ a⁻¹ hstructure hp hd hH hc ha
  · intro j
    change |e.repr (e i) j| ≤ _
    rw [Basis.repr_self_apply]
    split_ifs
    · simpa only [abs_one] using Real.one_le_exp (by positivity : 0 ≤ (p + 2) ^ r)
    · simpa only [abs_zero] using Real.exp_nonneg ((p + 2) ^ r)
  · intro j
    change |e.repr (-a.coord) j| ≤ _
    simpa only [map_neg, Finsupp.neg_apply, abs_neg] using ha j

namespace NilpotentLieBCHGroup

theorem exists_uniform_left_lipschitz_exp_bound (s r : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L]
      [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥),
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      letI := rightMetricSpace (hnil := hnil) e
      ∃ C : ℝ≥0, 0 < C ∧ (C : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∀ a : NilpotentLieBCHGroup L s hnil,
          (∀ i, |e.repr a.coord i| ≤ Real.exp ((p + 2) ^ r)) →
          LipschitzWith C (fun x => a * x) := by
  obtain ⟨D, hD, hbound⟩ := exists_bch_conjugation_basis_exp_bound s r
  refine ⟨(D + 2) * 2, by omega, ?_⟩
  intro ι L _ _ _ _ _ _ _ _ _ e c H p hnil hstructure hp hd hH hc
  let := rightMetricSpace (hnil := hnil) e
  let B : ℝ≥0 := ⟨Real.exp ((p + D) ^ D), Real.exp_nonneg _⟩
  refine ⟨coordinateLipschitzBound (Fintype.card ι) (Fintype.card ι) B,
    coordinateLipschitzBound_pos _ _ _,
    coordinateLipschitzBound_power_budget _ D hD B hp hd le_rfl, ?_⟩
  intro a ha
  exact lipschitz_mul_left_of_basis_bound e a B (hbound e c H p hnil a hstructure hp hd hH hc ha)

end NilpotentLieBCHGroup

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem quotient_coordinate_chart_metric_bounds
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l) :
    letI := rightMetricSpace (hnil := hnil) e
    ∀ C : ℝ≥0, 0 < C → ∀ z : NilpotentLieBCHGroup L s hnil,
      LipschitzWith C (fun x => z * x) → LipschitzWith C (fun x => z⁻¹ * x) →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        4 * (C : ℝ) ^ 2 * (Fintype.card ι + 1) * r ≤ bchLatticeSeparationRadius s (Fintype.card ι) H l →
        letI := quotientMetricSpace e Γ hΓ
        ∀ v w : ι → ℝ, (∀ i, |v i| ≤ r) → (∀ i, |w i| ≤ r) →
          let q := fun u => (QuotientGroup.mk (z * (basisHomeomorph e).symm u) : _ ⧸ Γ)
          dist (q v) (q w) ≤ (C : ℝ) * (bchBoxMetricConstant s (Fintype.card ι) H 1 : ℝ) * dist v w ∧
          dist v w ≤ (bchInverseBoxConstant s (Fintype.card ι) H 1 : ℝ) * C * dist (q v) (q w) := by
  let := rightMetricSpace (hnil := hnil) e
  intro C hC z hleft hleftInv r hr hr1 hsmall
  let := quotientMetricSpace e Γ hΓ
  intro v w hv hw
  have hC' : (0 : ℝ) < C := hC
  have hR : (C : ℝ) * (Fintype.card ι + 1) * r ≤
      bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * C) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)).mpr
    calc
      ((C : ℝ) * (Fintype.card ι + 1) * r) * (4 * C) =
          4 * (C : ℝ) ^ 2 * (Fintype.card ι + 1) * r := by ring
      _ ≤ _ := hsmall
  have hball (u : ι → ℝ) (hu : ∀ i, |u i| ≤ r) :
      dist (z * (basisHomeomorph e).symm u) z ≤
        bchLatticeSeparationRadius s (Fintype.card ι) H l / (4 * C) := by
    have hlog : dist ((basisHomeomorph (hnil := hnil) e).symm u) 1 ≤ (Fintype.card ι + 1) * r := by
      calc
        _ = dist 1 ((basisHomeomorph (hnil := hnil) e).symm u) := dist_comm _ _
        _ ≤ coordinateL2Norm (basisHomeomorph e ((basisHomeomorph (hnil := hnil) e).symm u)) :=
          dist_one_le_coordinateL2Norm e _
        _ = coordinateL2Norm u := by rw [Homeomorph.apply_symm_apply]
        _ ≤ _ := coordinateL2Norm_le_card_bound u hr hu
    have htrans := hleft.dist_le_mul ((basisHomeomorph (hnil := hnil) e).symm u) 1
    rw [mul_one] at htrans
    calc
      _ ≤ (C : ℝ) * dist ((basisHomeomorph (hnil := hnil) e).symm u) 1 := htrans
      _ ≤ (C : ℝ) * ((Fintype.card ι + 1) * r) := mul_le_mul_of_nonneg_left hlog C.coe_nonneg
      _ = (C : ℝ) * (Fintype.card ι + 1) * r := by ring
      _ ≤ _ := hR
  have hq := quotient_dist_eq_on_ball_of_lattice_grid e c hstructure hc Γ hΓ l hl hgrid C hC z
    hleftInv (hball v hv) (hball w hw)
  have hv1 (i) : |v i| ≤ (1 : ℝ) := (hv i).trans hr1
  have hw1 (i) : |w i| ≤ (1 : ℝ) := (hw i).trans hr1
  have hforward := (lipschitzOn_basisHomeomorph_symm_box (hnil := hnil) e c hstructure hc 1 le_rfl).dist_le_mul v hv1 w hw1
  have hinverse := dist_coordinates_le_bchInverseBoxConstant e c hstructure hc 1 le_rfl
    ((basisHomeomorph (hnil := hnil) e).symm v) ((basisHomeomorph (hnil := hnil) e).symm w)
    (fun i => by
      change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm v) i| ≤ _
      simpa only [Homeomorph.apply_symm_apply, NNReal.coe_one] using hv1 i)
    (fun i => by
      change |basisHomeomorph (hnil := hnil) e ((basisHomeomorph (hnil := hnil) e).symm w) i| ≤ _
      simpa only [Homeomorph.apply_symm_apply, NNReal.coe_one] using hw1 i)
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hinverse
  dsimp only
  rw [hq]
  constructor
  · apply (hleft.dist_le_mul _ _).trans
    exact (mul_le_mul_of_nonneg_left hforward C.coe_nonneg).trans_eq (by ring)
  · have hback : dist ((basisHomeomorph (hnil := hnil) e).symm v) ((basisHomeomorph (hnil := hnil) e).symm w) ≤
        (C : ℝ) * dist (z * (basisHomeomorph e).symm v) (z * (basisHomeomorph e).symm w) := by
      have hb := hleftInv.dist_le_mul
        (z * (basisHomeomorph e).symm v) (z * (basisHomeomorph e).symm w)
      rw [inv_mul_cancel_left, inv_mul_cancel_left] at hb
      exact hb
    exact hinverse.trans ((mul_le_mul_of_nonneg_left hback (bchInverseBoxConstant _ _ _ _).coe_nonneg).trans_eq (by ring))

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

theorem exists_uniform_quotient_chart_metric_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι]
      [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L]
      [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
      (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
      (hΓ : IsClosed (Γ : Set (NilpotentLieBCHGroup L s hnil))) (l : ℕ),
      0 < l → (∀ γ ∈ Γ, e.equivFun γ.coord ∈ realDenominatorGrid l) →
      (∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k) →
      (∀ i j k, RationalHeightLE (c i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := quotientMetricSpace e Γ hΓ
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
          ∀ z : NilpotentLieBCHGroup L s hnil,
            (∀ i, |e.repr z.coord i| ≤ Real.exp ((p + 2) ^ a)) →
            ∀ v w : ι → ℝ, (∀ i, |v i| ≤ r) → (∀ i, |w i| ≤ r) →
              let q := fun u => (QuotientGroup.mk (z * (basisHomeomorph e).symm u) : _ ⧸ Γ)
              dist (q v) (q w) ≤ K * dist v w ∧ dist v w ≤ K * dist (q v) (q w) := by
  obtain ⟨A, hA, hgap⟩ := exists_bchLatticeSeparationRadius_inv_exp_bound s
  obtain ⟨B, hB, hleft⟩ := exists_uniform_left_lipschitz_exp_bound s a
  obtain ⟨E, hE, hforward⟩ := exists_bchBoxMetricConstant_exp_bound s 0
  obtain ⟨F, hF, hinverse⟩ := exists_bchInverseBoxConstant_exp_bound s 0
  refine ⟨A + B + E + F + 10, by omega, ?_⟩
  intro ι L _ _ _ _ _ _ _ _ _ e c H p hnil Γ hΓ l hl hgrid hstructure hc hp hd hH hlp
  let := rightMetricSpace (hnil := hnil) e
  let := quotientMetricSpace e Γ hΓ
  obtain ⟨C, hC, hCp, hleft⟩ := hleft e c H p hnil hstructure hp hd hH hc
  let δ := bchLatticeSeparationRadius s (Fintype.card ι) H l
  have hδ : 0 < δ := bchLatticeSeparationRadius_pos _ _ _ _
  let r := quotientCoordinateRadius δ (C : ℝ) (Fintype.card ι)
  let U := bchBoxMetricConstant s (Fintype.card ι) H 1
  let V := bchInverseBoxConstant s (Fintype.card ι) H 1
  have hunit : ((1 : ℝ≥0) : ℝ) ≤ Real.exp ((p + 2) ^ 0) := by
    simpa only [NNReal.coe_one, pow_zero] using Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨hrp, hCU, hVC⟩ := quotient_chart_parameter_budget A B E F hA hB hE hF
    hδ C.coe_nonneg U.coe_nonneg hp (Fintype.card ι) hd
    (hgap _ _ _ _ hp hd hH hlp) hCp
    (hforward _ _ 1 _ hp hd hH hunit) (hinverse _ _ 1 _ hp hd hH hunit)
  let K : ℝ≥0 := max (C * U) (V * C)
  have hK : (K : ℝ) ≤ Real.exp ((p + (A + B + E + F + 10 : ℕ)) ^ (A + B + E + F + 10)) := by
    simpa only [K, NNReal.coe_max, NNReal.coe_mul] using max_le hCU hVC
  have hKU : (C : ℝ) * U ≤ (K : ℝ) := by exact_mod_cast (le_max_left (C * U) (V * C))
  have hKV : (V : ℝ) * C ≤ (K : ℝ) := by exact_mod_cast (le_max_right (C * U) (V * C))
  refine ⟨r, quotientCoordinateRadius_pos hδ _, quotientCoordinateRadius_le_one hδ _, hrp, K, hK, ?_⟩
  intro z hz v w hv hw
  have hzinv (i) : |e.repr z⁻¹.coord i| ≤ Real.exp ((p + 2) ^ a) := by
    simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hz i
  obtain ⟨hvw, hwv⟩ := quotient_coordinate_chart_metric_bounds e c hstructure hc Γ hΓ l hl hgrid
    C hC z (hleft z hz) (hleft z⁻¹ hzinv) r (quotientCoordinateRadius_pos hδ _).le
    (quotientCoordinateRadius_le_one hδ _) (quotientCoordinateRadius_small hδ _) v w hv hw
  exact ⟨hvw.trans (mul_le_mul_of_nonneg_right hKU dist_nonneg),
    hwv.trans (mul_le_mul_of_nonneg_right hKV dist_nonneg)⟩

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial Module
open scoped Manifold ContDiff TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ} (F : NilpotentLieFiltration L s)

noncomputable def polynomialOrbitRealEval (w : σ → ℕ) (x : σ → ℝ) :
    F.PolynomialOrbit w →* F.Group :=
  (NilpotentLieBCHGroup.map (eval₂Lie (R := ℚ) (L := L) x)).comp
    (F.polynomialSubgroup w).subtype

@[simp] theorem polynomialOrbitRealEval_coord (w : σ → ℕ)
    (p : F.PolynomialOrbit w) (x : σ → ℝ) :
    (F.polynomialOrbitRealEval w x p).coord = eval₂ x p.log := rfl

theorem polynomialOrbitRealEval_integer (w : σ → ℕ) (p : F.PolynomialOrbit w)
    (x : σ → ℤ) :
    F.polynomialOrbitRealEval w (fun i => (x i : ℝ)) p = F.polynomialOrbitEval w x p := by
  apply NilpotentLieBCHGroup.ext
  simpa only [polynomialOrbitRealEval_coord, polynomialOrbitEval_coord,
    map_intCast] using
    eval₂_algebraMap (S := ℝ) (fun i => (x i : ℚ)) p.log

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def adaptedBCHToOrbit (w : σ → ℕ) :
    (F.adaptedPolynomialFiltration w).Group →* F.PolynomialOrbit w :=
  (NilpotentLieBCHGroup.map (hnil := (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (hM := VectorPolynomial.lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot)
    (F.adaptedLieSubalgebra w).incl).codRestrict _ (fun g => g.coord.property)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}

theorem layer_eq_bot_above_step (F : NilpotentLieFiltration L s) {i : ℕ}
    (hi : s < i) : F.layer i = ⊥ := by
  apply bot_unique
  rw [← F.terminal]
  exact F.antitone (by omega)

def raiseStep (F : NilpotentLieFiltration L s) (hst : s ≤ t) : NilpotentLieFiltration L t where
  layer := F.layer
  antitone := F.antitone
  one_eq_top := F.one_eq_top
  lie_mem := F.lie_mem
  terminal := F.layer_eq_bot_above_step (by omega)

theorem raiseStep_layer (F : NilpotentLieFiltration L s) (hst : s ≤ t) (i : ℕ) :
    (F.raiseStep hst).layer i = F.layer i := rfl

end Erdos3.NilpotentLieFiltration

namespace Erdos3

open Module

theorem bchSubgroupCoordinates_changeStep
    {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s t : ℕ}
    (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥)
    (e : Basis ι ℚ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hs)) :
    bchSubgroupCoordinates e (Γ.map (NilpotentLieBCHGroup.changeStep hs ht).toMonoidHom) =
      bchSubgroupCoordinates e Γ := by
  ext x
  constructor
  · intro hx
    obtain ⟨g, hg, heq⟩ := Subgroup.mem_map.mp hx
    have hcoord := congrArg NilpotentLieBCHGroup.coord heq
    have hg' : g = ⟨e.equivFun.symm x⟩ := NilpotentLieBCHGroup.ext hcoord
    change (⟨e.equivFun.symm x⟩ : NilpotentLieBCHGroup L s hs) ∈ Γ
    rwa [← hg']
  · intro hx
    exact Subgroup.mem_map.mpr ⟨⟨e.equivFun.symm x⟩, hx, rfl⟩

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]

omit [Fintype ι] in
theorem basis_repr_height_one (e : Basis ι ℚ L) (i j : ι) :
    RationalHeightLE (e.repr (e i) j) 1 := by
  classical
  simp only [Basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact rationalHeightLE_one (by omega)
  · exact rationalHeightLE_zero (by omega)

theorem lie_basis_bracket_height (e : Basis ι ℚ L) {H K : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (v : L) (hv : ∀ j, RationalHeightLE (e.repr v j) K) (i k : ι) :
    RationalHeightLE (e.repr ⁅e i, v⁆ k)
      ((Fintype.card ι ^ 2 + 1) * (H * K) ^ (Fintype.card ι ^ 2)) := by
  classical
  rw [lie_coordinate_formula]
  have h := rationalHeightLE_sum
    (fun ab : ι × ι => lieStructureConstants e ab.1 ab.2 k * e.repr (e i) ab.1 * e.repr v ab.2)
    (fun ab => ((hc ab.1 ab.2 k).mul (basis_repr_height_one e i ab.1)).mul (hv ab.2))
  simpa only [Fintype.card_prod, ← pow_two, mul_one] using h

theorem span_basis_brackets_layer (e : Basis ι ℚ L) (v : κ → L) (n : ℕ)
    (hv : Submodule.span ℚ (Set.range v) = (LieModule.lowerCentralSeries ℚ L L n).toSubmodule) :
    Submodule.span ℚ (Set.range (fun ij : ι × κ => ⁅e ij.1, v ij.2⁆)) =
      (LieModule.lowerCentralSeries ℚ L L (n + 1)).toSubmodule := by
  classical
  rw [LieModule.lowerCentralSeries_succ]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    apply LieSubmodule.lie_mem_lie (by simp)
    change v j ∈ (LieModule.lowerCentralSeries ℚ L L n).toSubmodule
    rw [← hv]
    exact Submodule.subset_span ⟨j, rfl⟩
  · rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, hy, rfl⟩
    have hy' : y ∈ Submodule.span ℚ (Set.range v) := hv.symm ▸ hy
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy'
    rw [← e.sum_repr x, ← ht]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(j, i), rfl⟩

omit [Fintype κ] in
theorem exists_small_bounded_spanning_family (e : Basis ι ℚ L) (P : Submodule ℚ L)
    (v : κ → L) (hspan : Submodule.span ℚ (Set.range v) = P) {H : ℕ}
    (hv : ∀ i j, RationalHeightLE (e.repr (v i) j) H) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ ∃ w : Fin r → L,
      Submodule.span ℚ (Set.range w) = P ∧
      ∀ i j, RationalHeightLE (e.repr (w i) j) H := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
  rw [hspan] at hex
  obtain ⟨w, hw, hwspan, _⟩ := hex
  refine ⟨finrank ℚ P, ?_, w, hwspan, ?_⟩
  · simpa only [Module.finrank_eq_card_basis e] using P.finrank_le
  · intro i j
    obtain ⟨a, ha⟩ := hw i
    rw [← ha]
    exact hv a j

theorem exists_bounded_layer_spanning (e : Basis ι ℚ L) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) (n : ℕ) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ ∃ v : Fin r → L,
      Submodule.span ℚ (Set.range v) = (LieModule.lowerCentralSeries ℚ L L n).toSubmodule ∧
      ∀ i j, RationalHeightLE (e.repr (v i) j) (lieCoordinateHeight (Fintype.card ι) H n) := by
  induction n with
  | zero =>
    apply exists_small_bounded_spanning_family e _ e
    · simp [e.span_eq]
    · intro i j
      exact (basis_repr_height_one e i j).mono (lieCoordinateHeight_pos _ _ _)
  | succ n ih =>
    obtain ⟨r, _, v, hvspan, hv⟩ := ih
    apply exists_small_bounded_spanning_family e _ (fun ij : ι × Fin r => ⁅e ij.1, v ij.2⁆)
    · exact span_basis_brackets_layer e v n hvspan
    · intro ij k
      exact (lie_basis_bracket_height e hc (v ij.2) (hv ij.2) ij.1 k).mono
        (lieCoordinateHeight_step _ _ _)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

def layerRoundingBound (d H l n : ℕ) : ℕ :=
  d * l * lieCoordinateHeight d H n ^ (d * d + 1)

theorem layerRoundingBound_mono_layer (d H l : ℕ) : Monotone (layerRoundingBound d H l) := by
  intro m n hmn
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lieCoordinateHeight_mono_length d H hmn) _)

theorem layerRoundingBound_le_exp (d H l n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    (layerRoundingBound d H l n : ℝ) ≤ Real.exp ((p + 2) ^ (3 * n + 5)) := by
  let t := p + 2
  let a := 3 * n + 2
  have ht : 2 ≤ t := by dsimp [t]; linarith
  have hK := lieCoordinateHeight_le_exp d H n hp hd hH
  have hdim : ((d * d + 1 : ℕ) : ℝ) ≤ t ^ 2 := by
    push_cast
    dsimp [t]
    nlinarith [mul_self_le_mul_self (Nat.cast_nonneg d) hd]
  have hpow : (lieCoordinateHeight d H n : ℝ) ^ (d * d + 1) ≤
      Real.exp (t ^ (a + 2)) := by
    calc
      _ ≤ (Real.exp (t ^ a)) ^ (d * d + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hK _
      _ = Real.exp (((d * d + 1 : ℕ) : ℝ) * t ^ a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (t ^ 2 * t ^ a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdim (by positivity))
      _ = _ := by rw [← pow_add]; congr 2; omega
  have hdp : (d : ℝ) ≤ Real.exp p := hd.trans (by linarith [Real.add_one_le_exp p])
  have hpA : p ≤ t ^ a := le_power_budget hp (by dsimp [a]; omega)
  have htwo : (2 : ℝ) ≤ t ^ 2 := by nlinarith
  have hp2 : 2 * p ≤ t ^ (a + 2) := by
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ t ^ a)]
  unfold layerRoundingBound
  push_cast
  calc
    _ ≤ Real.exp p * Real.exp p * Real.exp (t ^ (a + 2)) :=
      mul_le_mul (mul_le_mul hdp hl (by positivity) (by positivity)) hpow
        (by positivity) (by positivity)
    _ = Real.exp (2 * p + t ^ (a + 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (t ^ (a + 3)) := by
      apply Real.exp_le_exp.mpr
      rw [show a + 3 = (a + 2) + 1 by omega, pow_succ t (a + 2)]
      nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ t ^ (a + 2))]
    _ = _ := by rfl

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]


theorem exists_bounded_realification_layer_reduction (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) (n : ℕ) :
    ∃ K : Set (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)), IsCompact K ∧
      (∀ r ∈ K, ∀ i, |(e.baseChange ℝ).repr r.coord i| ≤
        layerRoundingBound (Fintype.card ι) H l n) ∧
      ∀ g : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)), g.coord ∈ LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n →
        ∃ r ∈ K, ∃ w ∈ Γ.map NilpotentLieBCHGroup.realificationHom,
          (r⁻¹ * g * w⁻¹).coord ∈ LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) (n + 1) := by
  obtain ⟨r, hr, v, hspan, hv⟩ := exists_bounded_layer_spanning e hc n
  let B := lieCoordinateHeight (Fintype.card ι) H n
  let m := rationalSpanGridStep e v l
  have hB : 1 ≤ B := lieCoordinateHeight_pos _ _ _
  have hm : m ≤ l * B ^ (Fintype.card ι * Fintype.card ι) := by
    apply (rationalSpanGridStep_le e v l (fun i j => hv j i)).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right hB
    simpa only [Fintype.card_fin] using Nat.mul_le_mul_left (Fintype.card ι) hr
  have hsize : r * m * B ≤ layerRoundingBound (Fintype.card ι) H l n := by
    calc
      _ ≤ Fintype.card ι * (l * B ^ (Fintype.card ι * Fintype.card ι)) * B :=
        Nat.mul_le_mul_right B (Nat.mul_le_mul hr hm)
      _ = _ := by simp [layerRoundingBound, pow_succ, mul_assoc, B]
  refine ⟨(fun x : (ℝ ⊗[ℚ] L) => (⟨x⟩ : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)))) ''
    boundedSpanCell (fun j => rationalLieInclusion (v j)) (m : ℝ),
    (isCompact_boundedSpanCell _ _).image NilpotentLieBCHGroup.continuous_mk, ?_,
    realification_layer_reduction_in_cell e Γ l hl hinner n v hspan⟩
  rintro _ ⟨x, hx, rfl⟩ i
  have hcoord : ∀ j k, |(e.baseChange ℝ).repr (rationalLieInclusion (v j)) k| ≤ (B : ℝ) := by
    intro j k
    rw [rationalLieInclusion_coordinates]
    exact (hv j k).abs_real_le
  have hb := boundedSpanCell_coordinate_bound (e.baseChange ℝ) _
    (Nat.cast_nonneg m) hcoord hx i
  apply hb.trans
  simpa only [Fintype.card_fin, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hsize

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]


theorem exists_bounded_realification_factors (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∀ g : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)), ∃ rs : List (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)), rs.length = s ∧
      (∀ r ∈ rs, ∀ i, |(e.baseChange ℝ).repr r.coord i| ≤
        layerRoundingBound (Fintype.card ι) H l s) ∧
      ∃ γ ∈ Γ.map NilpotentLieBCHGroup.realificationHom, g = rs.prod * γ := by
  let J : ℕ → Subgroup (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) := fun n => NilpotentLieBCHGroup.subgroup
    (show LieIdeal ℚ (ℝ ⊗[ℚ] L) from LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) n).toLieSubalgebra
  have hzero : J 0 = ⊤ := by
    ext g
    change (g.coord ∈ LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) 0) ↔ g ∈ (⊤ : Subgroup (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)))
    simp
  have hterminal : J s = ⊥ := by
    ext g
    change (g.coord ∈ LieModule.lowerCentralSeries ℚ (ℝ ⊗[ℚ] L) (ℝ ⊗[ℚ] L) s) ↔ g = 1
    rw [realification_lowerCentralSeries_eq_bot hnil, LieSubmodule.mem_bot]
    exact ⟨fun h => NilpotentLieBCHGroup.ext h, fun h => congrArg NilpotentLieBCHGroup.coord h⟩
  apply exists_representative_factors_of_reductions
    (Γ.map NilpotentLieBCHGroup.realificationHom) J s _ hzero hterminal
  intro i hi g hg
  obtain ⟨K, _, hbound, hreduce⟩ := exists_bounded_realification_layer_reduction e Γ l hl hinner hc i
  obtain ⟨r, hr, w, hw, hrem⟩ := hreduce g hg
  refine ⟨r, ?_, w, hw, hrem⟩
  intro k
  exact (hbound r hr k).trans (Nat.cast_le.mpr (layerRoundingBound_mono_layer _ _ _ hi.le))

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_realification_representatives_exp_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ),
      0 < l → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∀ g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil),
        ∃ r, (∀ i, |(e.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
          ∃ γ ∈ Γ.map NilpotentLieBCHGroup.realificationHom, g = r * γ := by
  obtain ⟨C, hC, hprod⟩ := exists_bch_group_product_exp_bound s (3 * s + 5)
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ _ _ _ e hnil Γ l H p hl hinner hc hp hd hH hlbound g
  obtain ⟨rs, hlen, hcoords, γ, hγ, heq⟩ := exists_bounded_realification_factors e Γ l hl hinner hc g
  refine ⟨rs.prod, ?_, γ, hγ, heq⟩
  apply hprod (e.baseChange ℝ) (lieStructureConstants e) H p
    (realification_lowerCentralSeries_eq_bot hnil) rs
  · intro i j k
    exact (realLieBasis_structure e i j k).symm
  · exact hp
  · exact hd
  · exact hlen.le
  · exact hH
  · exact hc
  · intro r hr i
    exact (hcoords r hr i).trans (layerRoundingBound_le_exp _ _ _ _ hp hd hH hlbound)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_rational_representatives_exp_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l m H : ℕ) (p : ℝ),
      Λ ≤ Γ → 0 < l → 0 < m → bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      scaledIntegerGrid m ⊆ bchSubgroupCoordinates e Λ →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (m : ℝ) ≤ Real.exp p →
      ∀ g ∈ Γ, ∃ r ∈ Γ, (∀ i, |(e.repr r.coord i : ℝ)| ≤ Real.exp ((p + C) ^ C)) ∧
        ∃ γ ∈ Λ, g = r * γ := by
  obtain ⟨C, hC, hreal⟩ := exists_realification_representatives_exp_bound s
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ e hnil Γ Λ l m H p hΛ hl hm houter hinner hc hp hd hH hmb g hg
  obtain ⟨τ, hA, hS, _⟩ := exists_realification_topology_of_grid e Γ l hl houter
  let : TopologicalSpace (ℝ ⊗[ℚ] L) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] L) := hA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] L) := hS
  obtain ⟨r, hr, γR, hγR, heq⟩ :=
    hreal e hnil Λ m H p hm hinner hc hp hd hH hmb (NilpotentLieBCHGroup.realificationHom g)
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hγR
  let rQ := g * γ⁻¹
  have hphi : NilpotentLieBCHGroup.realificationHom rQ = r := by
    rw [map_mul, map_inv, heq]
    group
  refine ⟨rQ, Γ.mul_mem hg (Γ.inv_mem (hΛ hγ)), ?_, γ, hγ, ?_⟩
  · intro i
    have hi := hr i
    rw [← hphi] at hi
    change |(e.baseChange ℝ).equivFun (NilpotentLieBCHGroup.realificationHom rQ).coord i| ≤ _ at hi
    rwa [NilpotentLieBCHGroup.realificationHom_coordinates] at hi
  · dsimp [rQ]
    group

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_subgroup_index_exp_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l m H : ℕ) (p : ℝ),
      Λ ≤ Γ → 0 < l → 0 < m → bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      scaledIntegerGrid m ⊆ bchSubgroupCoordinates e Λ →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (l : ℝ) ≤ Real.exp p → (m : ℝ) ≤ Real.exp p →
      (Λ.subgroupOf Γ).FiniteIndex ∧ (Λ.relIndex Γ : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hrep⟩ := exists_rational_representatives_exp_bound s
  refine ⟨C + 5, by omega, ?_⟩
  intro ι L _ _ _ e hnil Γ Λ l m H p hΛ hl hm houter hinner hc hp hd hH hlb hmb
  let f : NilpotentLieBCHGroup L s hnil → ι → ℚ := fun g => e.equivFun g.coord
  have hf : Function.Injective f := by
    intro x y hxy
    exact NilpotentLieBCHGroup.ext (e.equivFun.injective hxy)
  obtain ⟨hfinite, hindex⟩ := finite_index_of_bounded_grid_representatives f hf Γ Λ l
    ⌈(l : ℝ) * Real.exp ((p + C) ^ C)⌉₊ hl
    (fun g hg => houter ((bchSubgroupCoordinates_repr e Γ g).mpr hg))
    (Nat.le_ceil _) (hrep e hnil Γ Λ l m H p hΛ hl hm houter hinner hc hp hd hH hmb)
  refine ⟨hfinite, ?_⟩
  apply (Nat.cast_le.mpr hindex).trans
  simpa only [Nat.cast_add, Nat.cast_ofNat] using grid_box_count_le_exp C (Fintype.card ι) l hC hp hd hlb

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module MvPolynomial

theorem scaledIntegerGrid_mem_denominatorGrid {ι : Type*} (m q : ℕ) {b : ι → ℚ}
    (hb : b ∈ scaledIntegerGrid m) : b ∈ denominatorGrid q := by
  obtain ⟨z, rfl⟩ := hb
  refine ⟨fun i => (q : ℤ) * m * z i, ?_⟩
  intro i
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem realLayer_eq_span_basis (b : Basis ι ℚ L) (i : ℕ) (S : Set ι)
    (hS : F.layer i = Submodule.span ℚ (b '' S)) :
    (F.realLayer i).toSubmodule = Submodule.span ℝ (b.baseChange ℝ '' S) := by
  change (F.layer i).baseChange ℝ = _
  rw [hS, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext j
  exact (Basis.baseChange_apply ℝ b j).symm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem adapted_constant (w : σ → ℕ) (a : L) : F.Adapted w (monomial 0 a) := by
  apply (F.mem_adaptedSubmodule w _).mp
  apply F.monomial_mem_adaptedSubmodule
  rw [map_zero]
  apply F.antitone (Nat.zero_le 1)
  rw [F.one_eq_top]
  trivial

noncomputable def adaptedConstant (w : σ → ℕ) (a : L) : F.adaptedLieSubalgebra w :=
  ⟨monomial 0 a, (F.mem_adaptedSubmodule w _).mpr (F.adapted_constant w a)⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def adaptedPolynomialConstantHom :
    (F.adaptedPolynomialFiltration w).Group →* F.Group :=
  NilpotentLieBCHGroup.map ((evalLie (0 : σ → ℚ)).comp (F.adaptedLieSubalgebra w).incl)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def adaptedConstantLieHom : L →ₗ⁅ℚ⁆ F.adaptedLieSubalgebra w where
  toFun := F.adaptedConstant w
  map_add' a b := by
    apply Subtype.ext
    exact TensorProduct.tmul_add _ _ _
  map_smul' a b := by
    apply Subtype.ext
    exact TensorProduct.tmul_smul a _ _
  map_lie' {a b} := by
    apply Subtype.ext
    change monomial 0 ⁅a, b⁆ = ⁅monomial 0 a, monomial 0 b⁆
    rw [lie_monomial, zero_add]

noncomputable def adaptedConstantGroupHom : F.Group →* (F.adaptedPolynomialFiltration w).Group :=
  NilpotentLieBCHGroup.map (F.adaptedConstantLieHom w)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def constantPolynomialOrbit (a : F.Group) : F.PolynomialOrbit w :=
  F.adaptedBCHToOrbit w (F.adaptedConstantGroupHom w a)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
  (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
  (hc : ∀ i j k, RationalHeightLE (c i j k) H)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
  (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)

noncomputable def quotientCoordinateChart (z : NilpotentLieBCHGroup L s hnil) :
    OpenPartialHomeomorph (ι → ℝ) (NilpotentLieBCHGroup L s hnil ⧸ Γ) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let f := fun v : ι → ℝ => (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ)
  let U := {v : ι → ℝ | ∀ i, |v i| < bchInjectivityRadius s (Fintype.card ι) H l}
  have hi : Set.InjOn f U := (quotient_coordinate_injOn e c hstructure hc Γ l hl hgrid z).mono
    (fun _ hx i => (hx i).le)
  have hf : Continuous f := QuotientGroup.continuous_mk.comp
    (continuous_const.mul (basisHomeomorph e).symm.continuous)
  have ho : IsOpenMap f := QuotientGroup.isOpenMap_coe.comp
    ((Homeomorph.mulLeft z).isOpenMap.comp (basisHomeomorph e).symm.isOpenMap)
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i).abs continuous_const)
  exact OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv f U) hf.continuousOn ho hU

theorem quotientCoordinateChart_apply (z : NilpotentLieBCHGroup L s hnil) (v : ι → ℝ) :
    quotientCoordinateChart e c hstructure hc Γ l hl hgrid z v =
      (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ) := rfl

theorem quotientCoordinateChart_target (z : NilpotentLieBCHGroup L s hnil) :
    (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z).target =
      (fun v : ι → ℝ => (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ)) ''
        {v : ι → ℝ | ∀ i, |v i| < bchInjectivityRadius s (Fintype.card ι) H l} := rfl

theorem quotientCoordinateChart_center_mem (z : NilpotentLieBCHGroup L s hnil) :
    (QuotientGroup.mk z : _ ⧸ Γ) ∈ (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z).target := by
  have hzero : (basisHomeomorph (hnil := hnil) e).symm 0 = 1 := by
    apply (basisHomeomorph e).injective
    simp only [Homeomorph.apply_symm_apply, basisHomeomorph_apply, coord_one, map_zero]
  rw [quotientCoordinateChart_target]
  refine ⟨0, ?_, ?_⟩
  · intro i
    simpa only [Pi.zero_apply, abs_zero] using bchInjectivityRadius_pos s (Fintype.card ι) H l
  · simp only [hzero, mul_one]

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal

namespace NilpotentLieBCHGroup

theorem quotient_covered_by_coordinate_box {ι L : Type*} [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℝ)
    (hrep : ∀ g : NilpotentLieBCHGroup L s hnil, ∃ z,
      (∀ i, |e.repr z.coord i| ≤ B) ∧ ∃ γ ∈ Γ, g = z * γ) :
    ∀ x : NilpotentLieBCHGroup L s hnil ⧸ Γ, ∃ v : ι → ℝ,
      (∀ i, |v i| ≤ B) ∧ (QuotientGroup.mk ((basisHomeomorph e).symm v) : _ ⧸ Γ) = x := by
  intro x
  induction x using Quotient.inductionOn with
  | h g =>
    obtain ⟨z, hz, γ, hγ, hg⟩ := hrep g
    refine ⟨basisHomeomorph e z, hz, ?_⟩
    rw [Homeomorph.symm_apply_apply, hg]
    exact (quotient_mk_mul_mem Γ z ⟨γ, hγ⟩).symm

end NilpotentLieBCHGroup

end Erdos3

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Set Manifold
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
  (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
  (hc : ∀ i j k, RationalHeightLE (c i j k) H)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
  (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)

noncomputable abbrev quotientChartedSpace : ChartedSpace (ι → ℝ) (NilpotentLieBCHGroup L s hnil ⧸ Γ) where
  atlas := Set.range (fun z => (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z).symm)
  chartAt := fun x => (quotientCoordinateChart e c hstructure hc Γ l hl hgrid x.out).symm
  mem_chart_source := fun x => by
    simpa only [OpenPartialHomeomorph.symm_source, QuotientGroup.out_eq'] using
      quotientCoordinateChart_center_mem e c hstructure hc Γ l hl hgrid x.out
  chart_mem_atlas := fun x => ⟨x.out, rfl⟩

theorem quotientChartedSpace_chartAt (x : NilpotentLieBCHGroup L s hnil ⧸ Γ) :
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    chartAt (ι → ℝ) x = (quotientCoordinateChart e c hstructure hc Γ l hl hgrid x.out).symm := rfl

theorem quotientCoordinateChart_mem_atlas (z : NilpotentLieBCHGroup L s hnil) :
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z).symm ∈
      atlas (ι → ℝ) (NilpotentLieBCHGroup L s hnil ⧸ Γ) := ⟨z, rfl⟩

theorem isManifold_quotient (n : ℕ∞ω) :
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    IsManifold 𝓘(ℝ, ι → ℝ) n (NilpotentLieBCHGroup L s hnil ⧸ Γ) := by
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  apply isManifold_of_contDiffOn
  intro φ ψ hφ hψ
  obtain ⟨z, rfl⟩ := hφ
  obtain ⟨w, rfl⟩ := hψ
  simpa only [OpenPartialHomeomorph.symm_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    preimage_id, range_id, inter_univ] using
    contDiffOn_quotient_chart_transition e Γ z w
      (quotientCoordinateChart e c hstructure hc Γ l hl hgrid z)
      (quotientCoordinateChart e c hstructure hc Γ l hl hgrid w)
      (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid z)
      (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid w) n

theorem contMDiff_quotient_mk (n : ℕ∞ω) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n
      (QuotientGroup.mk : NilpotentLieBCHGroup L s hnil → _ ⧸ Γ) := by
  let : FiniteDimensional ℝ L := e.finiteDimensional_of_finite
  let := basisChartedSpace (hnil := hnil) e
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  intro g
  apply contMDiffAt_iff_target.mpr
  refine ⟨QuotientGroup.continuous_mk.continuousAt, ?_⟩
  have h := contMDiffAt_quotient_chartInverse e Γ (QuotientGroup.mk g : _ ⧸ Γ).out
    (quotientCoordinateChart e c hstructure hc Γ l hl hgrid (QuotientGroup.mk g : _ ⧸ Γ).out)
    (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid _) n g
    (by simpa only [QuotientGroup.out_eq'] using
      quotientCoordinateChart_center_mem e c hstructure hc Γ l hl hgrid (QuotientGroup.mk g : _ ⧸ Γ).out)
  simpa only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
    ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.coe_toPartialEquiv,
    modelWithCornersSelf_coe, Function.id_comp, quotientChartedSpace_chartAt,
    Function.comp_def, Function.id_def] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped NNReal

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem inv_mul_coordinates_bound
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (u v : NilpotentLieBCHGroup L s hnil) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hu : ∀ i, |e.repr u.coord i| ≤ B) (hv : ∀ i, |e.repr v.coord i| ≤ B)
    (huv : ∀ i, |e.repr u.coord i - e.repr v.coord i| ≤ δ) (k : ι) :
    |e.repr (u⁻¹ * v).coord k| ≤ bchBoxCoordinateBound s (Fintype.card ι) H B * δ := by
  simpa only [coord_mul, coord_inv, neg_neg] using
    lieBCH_sub_coordinates_bound e c hstructure hc hnil (-u.coord) (-v.coord) hB hδ
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, abs_neg] using hu i)
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, abs_neg] using hv i)
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, neg_sub_neg, abs_sub_comm] using huv i) k

variable [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

theorem finite_quotient_coordinate_cover
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (B : ℝ) (hB : 1 ≤ B)
    (hrep : ∀ g : NilpotentLieBCHGroup L s hnil, ∃ z,
      (∀ i, |e.repr z.coord i| ≤ B) ∧ ∃ γ ∈ Γ, g = z * γ)
    (r : ℝ) (hr : 0 < r) :
    let K : ℝ≥0 := ⟨bchBoxCoordinateBound s (Fintype.card ι) H B,
      bchBoxCoordinateBound_nonneg _ _ _ (by linarith)⟩
    let n := (boxCoverMeshCount B K (r / 2) + 1) ^ Fintype.card ι
    ∃ centers : Fin n → NilpotentLieBCHGroup L s hnil,
      (∀ j i, |e.repr (centers j).coord i| ≤ B) ∧
      ∀ x : NilpotentLieBCHGroup L s hnil ⧸ Γ, ∃ j, ∃ u : ι → ℝ,
        (∀ i, |u i| ≤ r / 2) ∧
        (QuotientGroup.mk (centers j * (basisHomeomorph e).symm u) : _ ⧸ Γ) = x := by
  classical
  let K : ℝ≥0 := ⟨bchBoxCoordinateBound s (Fintype.card ι) H B,
    bchBoxCoordinateBound_nonneg _ _ _ (by linarith)⟩
  let N := boxCoverMeshCount B K (r / 2)
  let n := (N + 1) ^ Fintype.card ι
  let I := ι → Fin (N + 1)
  have hN : 0 < N := boxCoverMeshCount_pos _ _ _
  have hcard : Fintype.card I = n := by simp [I, n]
  let reindex : I ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let centers : Fin n → NilpotentLieBCHGroup L s hnil := fun j =>
    (basisHomeomorph e).symm (uniformBoxGrid B N (reindex.symm j))
  have hcenters (j : Fin n) : e.equivFun (centers j).coord = uniformBoxGrid B N (reindex.symm j) :=
    (basisHomeomorph (hnil := hnil) e).apply_symm_apply _
  have hcentersB (j i) : |e.repr (centers j).coord i| ≤ B := by
    have := uniformBoxGrid_mem (ι := ι) (by linarith : 0 ≤ B) hN (reindex.symm j) i
    simpa only [← hcenters j, Basis.equivFun_apply] using this
  refine ⟨centers, hcentersB, ?_⟩
  intro x
  obtain ⟨v, hv, hvx⟩ := quotient_covered_by_coordinate_box e Γ B hrep x
  obtain ⟨k, hk⟩ := exists_uniformBoxGrid_approx (by linarith : 0 < B) hN v hv
  let j := reindex k
  let g := (basisHomeomorph (hnil := hnil) e).symm v
  have hgv : e.equivFun g.coord = v := (basisHomeomorph (hnil := hnil) e).apply_symm_apply v
  have hgB (i) : |e.repr g.coord i| ≤ B := by
    simpa only [← hgv, Basis.equivFun_apply] using hv i
  have hdiff (i) : |e.repr (centers j).coord i - e.repr g.coord i| ≤ 2 * B / N := by
    have hi := (dist_pi_le_iff (by positivity : 0 ≤ 2 * B / (N : ℝ))).mp hk i
    have hj : reindex.symm j = k := reindex.symm_apply_apply k
    have hci : e.repr (centers j).coord i = uniformBoxGrid B N k i := by
      simpa only [Basis.equivFun_apply, hj] using congrFun (hcenters j) i
    have hgi : e.repr g.coord i = v i := by
      simpa only [Basis.equivFun_apply] using congrFun hgv i
    simpa only [Real.dist_eq, ← hci, ← hgi, abs_sub_comm] using hi
  have herror : (K : ℝ) * (2 * B / N) ≤ r / 2 := boxCoverMeshCount_error K (by linarith)
  have hsmall (i) : |e.repr ((centers j)⁻¹ * g).coord i| ≤ r / 2 :=
    (inv_mul_coordinates_bound e c hstructure hc (centers j) g hB
      (by positivity) (hcentersB j) hgB hdiff i).trans herror
  refine ⟨j, basisHomeomorph e ((centers j)⁻¹ * g), hsmall, ?_⟩
  simp only [Homeomorph.symm_apply_apply, mul_inv_cancel_left]
  exact hvx

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Set Manifold
open scoped Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem quotient_chart_transition_mem_contDiffGroupoid
    (e : Basis ι ℝ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (z w : NilpotentLieBCHGroup L s hnil) (φ ψ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v))
    (hψ : ∀ v, ψ v = QuotientGroup.mk (w * (basisHomeomorph e).symm v)) (n : ℕ∞ω) :
    φ.trans ψ.symm ∈ contDiffGroupoid n 𝓘(ℝ, ι → ℝ) := by
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    preimage_id, range_id, inter_univ]
  constructor
  · exact contDiffOn_quotient_chart_transition e Γ z w φ ψ hφ hψ n
  · exact contDiffOn_quotient_chart_transition e Γ w z ψ φ hψ hφ n

theorem quotient_chart_mem_maximalAtlas
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)
    (z : NilpotentLieBCHGroup L s hnil) (φ : OpenPartialHomeomorph (ι → ℝ) (_ ⧸ Γ))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (basisHomeomorph e).symm v)) (n : ℕ∞ω) :
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    φ.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) n (NilpotentLieBCHGroup L s hnil ⧸ Γ) := by
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  intro ψ hψ
  obtain ⟨w, rfl⟩ := hψ
  constructor
  · simpa only [OpenPartialHomeomorph.symm_symm] using
      quotient_chart_transition_mem_contDiffGroupoid e Γ z w φ
        (quotientCoordinateChart e c hstructure hc Γ l hl hgrid w) hφ
        (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid w) n
  · simpa only [OpenPartialHomeomorph.symm_symm] using
      quotient_chart_transition_mem_contDiffGroupoid e Γ w z
        (quotientCoordinateChart e c hstructure hc Γ l hl hgrid w) φ
        (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid w) hφ n

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped NNReal

theorem half_radius_inverse_power_bound (C : ℕ) (hC : 2 ≤ C) {r p : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hri : 1 / r ≤ Real.exp ((p + C) ^ C)) :
    1 / (r / 2) ≤ Real.exp ((p + (C + 3 : ℕ)) ^ (C + 3)) := by
  have h := metricPartition_constant_power_budget C 1 hC ⟨r, hr.le⟩ hp
    (by simpa only [Nat.cast_one] using Real.one_le_exp (by positivity : 0 ≤ (p + C) ^ C)) hri
  have hthree : 3 / r ≤ Real.exp ((p + (C + 3 : ℕ)) ^ (C + 3)) := by
    norm_num at h ⊢
    exact h
  apply le_trans ?_ hthree
  rw [show 1 / (r / 2) = 2 / r by ring]
  exact div_le_div_of_nonneg_right (by norm_num) hr.le

theorem shifted_center_power_bound (A B : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ((p + A) + B) ^ B ≤ (p + (A + B + 2 : ℕ)) ^ (A + B + 2) := by
  have hbase : (p + A) + B ≤ p + (A + B + 2 : ℕ) := by push_cast; linarith
  apply (pow_le_pow_left₀ (by positivity) hbase B).trans
  exact pow_le_pow_right₀
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]) (by omega)

theorem exists_bch_flexible_cover_exp_bound (s C₀ Cᵣ : ℕ) (hC₀ : 2 ≤ C₀) (hCᵣ : 2 ≤ Cᵣ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ (d H : ℕ) (p r : ℝ),
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      0 < r → 1 / r ≤ Real.exp ((p + Cᵣ) ^ Cᵣ) →
      let B := Real.exp ((p + C₀) ^ C₀)
      let K : ℝ≥0 := ⟨bchBoxCoordinateBound s d H B,
        bchBoxCoordinateBound_nonneg _ _ _ (Real.exp_nonneg _)⟩
      (((boxCoverMeshCount B K (r / 2) + 1) ^ d : ℕ) : ℝ) ≤ Real.exp ((p + D) ^ D) := by
  obtain ⟨C₁, hC₁, hinput⟩ := exists_bch_partition_input_exp_bound s 0 C₀ hC₀
  let C := C₁ + Cᵣ + 5
  have hC : 2 ≤ C := by dsimp [C]; omega
  refine ⟨C + 5, by omega, ?_⟩
  intro d H p r hp hd hH hr hri
  let B := Real.exp ((p + C₀) ^ C₀)
  let K : ℝ≥0 := ⟨bchBoxCoordinateBound s d H B,
    bchBoxCoordinateBound_nonneg _ _ _ (Real.exp_nonneg _)⟩
  obtain ⟨hB, hmetric, _⟩ := hinput d H p hp hd hH
  have hshift := Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := C₁) (D := C) hp (by omega) (by dsimp [C]; omega))
  have hBC := hB.trans hshift
  have hKC : (K : ℝ) ≤ Real.exp ((p + C) ^ C) :=
    (bchBoxCoordinateBound_le_bchBoxMetricConstant s d H ⟨B, Real.exp_nonneg _⟩).trans
      (hmetric.trans hshift)
  have hhalf := (half_radius_inverse_power_bound Cᵣ hCᵣ hr hp hri).trans
    (Real.exp_le_exp.mpr (shifted_power_self_mono (C := Cᵣ + 3) (D := C)
      hp (by omega) (by dsimp [C]; omega)))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    boxCoverCount_le_exp C d hC K (Real.exp_nonneg _) (by linarith) hp hd hBC hKC hhalf

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module Set Manifold
open scoped Manifold ContDiff Topology

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

variable (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
  (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
  (hc : ∀ i j k, RationalHeightLE (c i j k) H)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
  (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)

theorem contMDiff_of_quotient_pullback
    {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] (n : ℕ∞ω)
    (F : (NilpotentLieBCHGroup L s hnil ⧸ Γ) → N) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n
      (fun g : NilpotentLieBCHGroup L s hnil => F (QuotientGroup.mk g)) →
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n F := by
  let := basisChartedSpace (hnil := hnil) e
  let := lieGroup_basis (hnil := hnil) e n
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  let := isManifold_quotient e c hstructure hc Γ l hl hgrid n
  intro hF x
  let z := x.out
  let φ := quotientCoordinateChart e c hstructure hc Γ l hl hgrid z
  have hx : x ∈ φ.target := by
    simpa only [z, QuotientGroup.out_eq'] using quotientCoordinateChart_center_mem e c hstructure hc Γ l hl hgrid z
  have hφ : φ.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) n (_ ⧸ Γ) :=
    IsManifold.subset_maximalAtlas (quotientCoordinateChart_mem_atlas e c hstructure hc Γ l hl hgrid z)
  have hchart : ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n φ.symm x :=
    contMDiffAt_of_mem_maximalAtlas hφ hx
  let σ := fun y : NilpotentLieBCHGroup L s hnil ⧸ Γ => z * (basisHomeomorph e).symm (φ.symm y)
  have hσ : ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) n σ x :=
    contMDiffAt_const.mul ((contMDiff_basisHomeomorph_symm e n).contMDiffAt.comp x hchart)
  apply (hF.contMDiffAt.comp x hσ).congr_of_eventuallyEq
  filter_upwards [φ.open_target.mem_nhds hx] with y hy
  have hq : (QuotientGroup.mk (σ y) : _ ⧸ Γ) = y :=
    (quotientCoordinateChart_apply e c hstructure hc Γ l hl hgrid z (φ.symm y)).symm.trans (φ.right_inv hy)
  change F y = F (QuotientGroup.mk (σ y))
  rw [hq]

theorem contMDiff_quotient_iff
    {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] (n : ℕ∞ω)
    (F : (NilpotentLieBCHGroup L s hnil ⧸ Γ) → N) :
    letI := basisChartedSpace (hnil := hnil) e
    letI := quotientChartedSpace e c hstructure hc Γ l hl hgrid
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n F ↔
      ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n
        (fun g : NilpotentLieBCHGroup L s hnil => F (QuotientGroup.mk g)) := by
  let := basisChartedSpace (hnil := hnil) e
  let := quotientChartedSpace e c hstructure hc Γ l hl hgrid
  constructor
  · intro hF
    exact hF.comp (contMDiff_quotient_mk e c hstructure hc Γ l hl hgrid n)
  · exact contMDiff_of_quotient_pullback e c hstructure hc Γ l hl hgrid n F

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open Module
open scoped TensorProduct Manifold ContDiff

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]


variable (e : Basis ι ℚ L) (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
  (l : ℕ) (hl : 0 < l) (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)

noncomputable abbrev realificationQuotientChartedSpace :
    ChartedSpace (ι → ℝ) ((NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
  NilpotentLieBCHGroup.quotientChartedSpace (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter)

theorem contMDiff_realification_quotient_iff
    {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] (n : ℕ∞ω)
    (F : ((NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) → N) :
    letI := NilpotentLieBCHGroup.basisChartedSpace
      (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
    letI := realificationQuotientChartedSpace e Γ l hl houter hc
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n F ↔
      ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') n (fun g : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) => F (QuotientGroup.mk g)) :=
  NilpotentLieBCHGroup.contMDiff_quotient_iff (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter) n F

theorem realification_quotient_chart_mem_maximalAtlas
    (z : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))) (φ : OpenPartialHomeomorph (ι → ℝ) ((NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ⧸ Γ.map NilpotentLieBCHGroup.realificationHom))
    (hφ : ∀ v, φ v = QuotientGroup.mk (z * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v))
    (n : ℕ∞ω) :
    letI := realificationQuotientChartedSpace e Γ l hl houter hc
    φ.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) n ((NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
  NilpotentLieBCHGroup.quotient_chart_mem_maximalAtlas (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter) z φ hφ n

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable (L : Type*) [LieRing L] [LieAlgebra ℚ L]

structure RationalFilteredNilmanifold (s d : ℕ) where
  filtration : NilpotentLieFiltration L s
  basis : Basis (Fin d) ℚ L
  layerBasis : ∀ i : Fin (s + 1),
    Basis (Fin (Module.finrank ℚ (filtration.layer (i.val + 1)))) ℚ (filtration.layer (i.val + 1))
  lattice : Subgroup filtration.Group
  grid : ℕ
  grid_pos : 0 < grid
  inner_grid : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates basis lattice
  outer_grid : bchSubgroupCoordinates basis lattice ⊆ denominatorGrid grid

noncomputable def rationalLogHeight (q : ℚ) : ℝ :=
  Real.log (max (q.num.natAbs : ℝ) (q.den : ℝ))

namespace RationalFilteredNilmanifold

variable {L} {s d : ℕ} (D : RationalFilteredNilmanifold L s d)

abbrev RealGroup := D.filtration.realification.Group

noncomputable def realLattice : Subgroup D.RealGroup :=
  D.lattice.map NilpotentLieBCHGroup.realificationHom

abbrev Space : Type _ := D.RealGroup ⧸ D.realLattice

def GeometryComplexityLE (p : ℝ) : Prop :=
  (d : ℝ) ≤ p ∧ (D.grid : ℝ) ≤ Real.exp p ∧
  (∀ i j k, rationalLogHeight (lieStructureConstants D.basis i j k) ≤ p) ∧
  (∀ i j k, rationalLogHeight (D.basis.repr (D.layerBasis i j) k) ≤ p)

theorem GeometryComplexityLE.mono {p q : ℝ} (hp : D.GeometryComplexityLE p) (hpq : p ≤ q) :
    D.GeometryComplexityLE q :=
  ⟨hp.1.trans hpq, hp.2.1.trans (Real.exp_le_exp.mpr hpq),
    fun i j k => (hp.2.2.1 i j k).trans hpq,
    fun i j k => (hp.2.2.2 i j k).trans hpq⟩

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

noncomputable abbrev metricSpace : MetricSpace D.Space :=
  realificationQuotientMetricSpace D.basis D.lattice D.grid D.grid_pos D.outer_grid

theorem realLattice_closed_discrete :
    IsClosed (D.realLattice : Set D.RealGroup) ∧ IsDiscrete (D.realLattice : Set D.RealGroup) :=
  NilpotentLieBCHGroup.realification_subgroup_closed_discrete
    D.basis D.lattice D.grid D.grid_pos D.outer_grid

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

structure Niltest (w : σ → ℕ) where
  orbit : D.filtration.realification.PolynomialOrbit w
  observable : D.Space → ℂ
  normBound : ℝ≥0
  lipBound : ℝ≥0
  norm_le : ∀ x, ‖observable x‖ ≤ normBound
  lipschitz : letI := D.metricSpace; LipschitzWith lipBound observable

namespace Niltest

variable {D} {w : σ → ℕ}

noncomputable def const (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ) (c : ℂ) :
    D.Niltest w where
  orbit := 1
  observable := fun _ => c
  normBound := ‖c‖₊
  lipBound := 0
  norm_le _ := le_rfl
  lipschitz := by
    let := D.metricSpace
    exact LipschitzWith.const c

noncomputable def eval (T : D.Niltest w) (x : σ → ℤ) : ℂ :=
  T.observable (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x T.orbit))

noncomputable def evalCyclic (T : D.Niltest w) (N : ℕ) [NeZero N] (x : σ → ZMod N) : ℂ :=
  T.eval (fun i => ((x i).val : ℤ))

def ComplexityLE (T : D.Niltest w) (p : ℝ) : Prop :=
  D.GeometryComplexityLE p ∧ Real.log (2 + (T.normBound : ℝ) + (T.lipBound : ℝ)) ≤ p

theorem ComplexityLE.mono {T : D.Niltest w} {p q : ℝ}
    (hp : T.ComplexityLE p) (hpq : p ≤ q) : T.ComplexityLE q :=
  ⟨GeometryComplexityLE.mono D hp.1 hpq, hp.2.trans hpq⟩

theorem observable_budget {T : D.Niltest w} {p : ℝ} (hp : T.ComplexityLE p) :
    2 + (T.normBound : ℝ) + (T.lipBound : ℝ) ≤ Real.exp p := by
  have hpos : 0 < 2 + (T.normBound : ℝ) + (T.lipBound : ℝ) := by positivity
  simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hp.2

end Niltest
end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (hst : s ≤ t)

noncomputable def raisedLayerBasis (i : Fin (t + 1)) :
    Basis (Fin (Module.finrank ℚ ((D.filtration.raiseStep hst).layer (i.val + 1)))) ℚ
      ((D.filtration.raiseStep hst).layer (i.val + 1)) := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  exact if hi : i.val < s + 1 then D.layerBasis ⟨i.val, hi⟩ else
    Module.finBasis ℚ ((D.filtration.raiseStep hst).layer (i.val + 1))

theorem raisedLayerBasis_of_lt (i : Fin (t + 1)) (hi : i.val < s + 1) :
    D.raisedLayerBasis hst i = D.layerBasis ⟨i.val, hi⟩ := by
  simp [raisedLayerBasis, hi]
  rfl

noncomputable def raiseStep : RationalFilteredNilmanifold L t d where
  filtration := D.filtration.raiseStep hst
  basis := D.basis
  layerBasis := D.raisedLayerBasis hst
  lattice := D.lattice.map (NilpotentLieBCHGroup.changeStep D.filtration.lowerCentralSeries_eq_bot
    (D.filtration.raiseStep hst).lowerCentralSeries_eq_bot).toMonoidHom
  grid := D.grid
  grid_pos := D.grid_pos
  inner_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.inner_grid
  outer_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.outer_grid

theorem raiseStep_geometry {p : ℝ} (hD : D.GeometryComplexityLE p) :
    (D.raiseStep hst).GeometryComplexityLE p := by
  refine ⟨hD.1, hD.2.1, hD.2.2.1, ?_⟩
  intro i j k
  by_cases hi : i.val < s + 1
  · change rationalLogHeight (D.basis.repr (D.raisedLayerBasis hst i j) k) ≤ p
    rw [D.raisedLayerBasis_of_lt hst i hi]
    exact hD.2.2.2 ⟨i.val, hi⟩ j k
  · have hbot : D.filtration.layer (i.val + 1) = ⊥ :=
      D.filtration.layer_eq_bot_above_step (by omega)
    have hrank : Module.finrank ℚ ((D.filtration.raiseStep hst).layer (i.val + 1)) = 0 := by
      rw [NilpotentLieFiltration.raiseStep_layer, hbot]
      simp
    have hj := j.isLt
    change j.val < Module.finrank ℚ ((D.filtration.raiseStep hst).layer (i.val + 1)) at hj
    rw [hrank] at hj
    omega

theorem raiseStep_lattice_back :
    (D.raiseStep hst).lattice ≤ D.lattice.comap
      (NilpotentLieBCHGroup.mapOfSteps
        (hL := (D.filtration.raiseStep hst).lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
  exact hx

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]

theorem inverse_basis_entries_height (e : Basis ι ℚ L) (b : Basis κ ℚ L)
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ j i, RationalHeightLE (e.repr (b j) i) H) :
    ∀ i j, RationalHeightLE (b.repr (e i) j) (rationalSolveHeight (Fintype.card κ) H) := by
  classical
  let A := LinearMap.toMatrix b e (LinearMap.id : L →ₗ[ℚ] L)
  let C := LinearMap.toMatrix e b (LinearMap.id : L →ₗ[ℚ] L)
  have hA : ∀ i j, RationalHeightLE (A i j) H := by
    intro i j
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact hb j i
  have hli : LinearIndependent ℚ A.col :=
    Matrix.mulVec_injective_iff.mp (basisMatrix_injective b e LinearMap.id Function.injective_id)
  obtain ⟨P, hPA, hPH⟩ := exists_bounded_rational_left_inverse A hli hH hA
  have hAC : A * C = 1 := by
    dsimp only [A, C]
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hPC : P = C := by
    calc
      P = P * 1 := (Matrix.mul_one P).symm
      _ = P * (A * C) := by rw [hAC]
      _ = (P * A) * C := (Matrix.mul_assoc P A C).symm
      _ = C := by rw [hPA, Matrix.one_mul]
  intro i j
  have h := hPH j i
  rw [hPC] at h
  simpa only [C, LinearMap.toMatrix_apply, LinearMap.id_apply] using h

theorem basis_change_structure_height (e : Basis ι ℚ L) (b : Basis κ ℚ L)
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ j i, RationalHeightLE (e.repr (b j) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∀ i j k, RationalHeightLE (lieStructureConstants b i j k)
      (rationalLieStructureHeight (Fintype.card ι) (max H (rationalSolveHeight (Fintype.card κ) H))) := by
  classical
  obtain ⟨_, _, _, h⟩ := exists_bounded_lie_embedding_retraction b e
    (LieHom.id : L →ₗ⁅ℚ⁆ L) Function.injective_id hH hc (by
      intro i j
      rw [LinearMap.toMatrix_apply]
      exact hb j i)
  exact h

theorem exists_basis_change_grid_exp_bound (e : Basis ι ℚ L) (b : Basis κ ℚ L)
    {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hb : ∀ j i, RationalHeightLE (e.repr (b j) i) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hr : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ ∧
      bchSubgroupCoordinates b Γ ⊆ denominatorGrid N := by
  classical
  have hid : NilpotentLieBCHGroup.map (hnil := hnil) (hM := hnil)
      (LieHom.id : L →ₗ⁅ℚ⁆ L) = MonoidHom.id _ := by
    ext g
    rfl
  simpa only [hid, Subgroup.comap_id] using exists_bchSubgroup_comap_grid_exp_bound
    (hM := hnil) b e (LieHom.id : L →ₗ⁅ℚ⁆ L) Function.injective_id Γ hH hl
      (by intro i j; rw [LinearMap.toMatrix_apply]; exact hb j i)
      hinner houter hp hd hr hHp hlp

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)

theorem exists_adapted_basis_and_grid {η : Fin (s + 1) → Type*}
    (v : ∀ i, η i → F.layer (i.val + 1))
    (hspan : ∀ i, Submodule.span ℚ (Set.range (v i)) = ⊤)
    (Γ : Subgroup F.Group) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ i j k, RationalHeightLE (e.repr (v i j : L) k) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ) (N : ℕ),
      Monotone w ∧ IsCentralLieBasis b ∧
      (∀ i, F.layer i = Submodule.span ℚ (b '' {j | i ≤ w j})) ∧
      (∀ j i, RationalHeightLE (e.repr (b j) i) H) ∧
      (∀ i j, RationalHeightLE (b.repr (e i) j) (rationalSolveHeight (finrank ℚ L) H)) ∧
      (∀ i j k, ((lieStructureConstants b i j k).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 11) ∧
        ((lieStructureConstants b i j k).den : ℝ) ≤ Real.exp ((p + 2) ^ 11)) ∧
      0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ ∧
      bchSubgroupCoordinates b Γ ⊆ denominatorGrid N := by
  obtain ⟨b, w, hw, _, hcentral, hb, hlayer⟩ := F.exists_bounded_sorted_adapted_basis e v hspan hv
  have hr : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ p := by
    simpa only [Fintype.card_fin, finrank_eq_card_basis e] using hd
  obtain ⟨N, hN, hNp, hin, hout⟩ :=
    exists_basis_change_grid_exp_bound e b Γ hH hl hb hinner houter hp hd hr hHp hlp
  have hbinv := inverse_basis_entries_height e b hH hb
  have hstructure := basis_change_structure_height e b hH hb hc
  have hbudget := rationalLieStructureHeight_inverse_budget (Fintype.card ι)
    (Fintype.card (Fin (finrank ℚ L))) H hp hd hr hHp
  refine ⟨b, w, N, hw, hcentral, hlayer, hb, ?_, ?_, hN, hNp, hin, hout⟩
  · simpa only [Fintype.card_fin] using hbinv
  · intro i j k
    exact ⟨(Nat.cast_le.mpr (hstructure i j k).1).trans hbudget,
      (Nat.cast_le.mpr (hstructure i j k).2).trans hbudget⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem rationalLogHeight_le_iff (q : ℚ) (p : ℝ) :
    rationalLogHeight q ≤ p ↔
      (q.num.natAbs : ℝ) ≤ Real.exp p ∧ (q.den : ℝ) ≤ Real.exp p := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [rationalLogHeight, Real.log_le_iff_le_exp (lt_of_lt_of_le hd (le_max_right _ _)), max_le_iff]

theorem rationalHeightLE_ceil_exp {q : ℚ} {p : ℝ} (h : rationalLogHeight q ≤ p) :
    RationalHeightLE q ⌈Real.exp p⌉₊ := by
  obtain ⟨hn, hd⟩ := (rationalLogHeight_le_iff q p).mp h
  exact ⟨Nat.cast_le.mp (hn.trans (Nat.le_ceil _)), Nat.cast_le.mp (hd.trans (Nat.le_ceil _))⟩

theorem rationalLogHeight_le_of_height {q : ℚ} {H : ℕ} {p : ℝ}
    (hq : RationalHeightLE q H) (hH : (H : ℝ) ≤ Real.exp p) :
    rationalLogHeight q ≤ p :=
  (rationalLogHeight_le_iff q p).mpr
    ⟨(Nat.cast_le.mpr hq.1).trans hH, (Nat.cast_le.mpr hq.2).trans hH⟩

theorem one_le_ceil_exp (p : ℝ) : 1 ≤ ⌈Real.exp p⌉₊ :=
  Nat.one_le_ceil_iff.mpr (Real.exp_pos p)

theorem ceil_exp_le_exp_add_one {p : ℝ} (hp : 0 ≤ p) :
    (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp (p + 1) := by
  have h1 : 1 ≤ Real.exp p := by simpa using Real.exp_le_exp.mpr hp
  calc
    _ ≤ Real.exp p + 1 := (Nat.ceil_lt_add_one (Real.exp_pos p).le).le
    _ ≤ 2 * Real.exp p := by linarith
    _ ≤ Real.exp 1 * Real.exp p := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos p).le
    _ = Real.exp (p + 1) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem bounded_weight_cutoff_lipschitz {E : Type*} [PseudoMetricSpace E]
    (w b : E → ℝ) {B K Q : ℝ≥0} (hw : ∀ x, |w x| ≤ B)
    (hb : ∀ x, |b x| ≤ 1) (hwl : LipschitzWith K w) (hbl : LipschitzWith Q b) :
    LipschitzWith (K + B * Q) (fun x => w x * b x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have hwxy := hwl.dist_le_mul x y
  have hbxy := hbl.dist_le_mul x y
  rw [Real.dist_eq] at hwxy hbxy
  calc
    _ = |(w x - w y) * b x + w y * (b x - b y)| := by congr 1; ring
    _ ≤ |(w x - w y) * b x| + |w y * (b x - b y)| := abs_add_le _ _
    _ ≤ (K : ℝ) * dist x y * 1 + B * ((Q : ℝ) * dist x y) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hwxy (hb x) (abs_nonneg _) (by positivity))
        (mul_le_mul (hw y) hbxy (abs_nonneg _) B.coe_nonneg)
    _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem shifted_power_le_fixed_base {p : ℝ} (hp : 0 ≤ p) (C : ℕ) (hC : 2 ≤ C) :
    (p + C) ^ C ≤ (p + 2) ^ ((C + 1) * C) := by
  have hbase : 0 ≤ p + 2 := by linarith
  have hpTerm : p ≤ (p + 2) ^ C := le_power_budget hp (by omega)
  have htwo : (C : ℝ) ≤ (2 : ℝ) ^ C := by
    exact_mod_cast (show C < 2 ^ C from Nat.lt_two_pow_self).le
  have hCTerm : (C : ℝ) ≤ (p + 2) ^ C :=
    htwo.trans (pow_le_pow_left₀ (by norm_num) (by linarith) C)
  have hsum : p + C ≤ (p + 2) ^ (C + 1) := by
    calc
      _ ≤ 2 * (p + 2) ^ C := by linarith
      _ ≤ (p + 2) * (p + 2) ^ C :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hbase _)
      _ = _ := (pow_succ' _ _).symm
  calc
    _ ≤ ((p + 2) ^ (C + 1)) ^ C := pow_le_pow_left₀ (by positivity) hsum C
    _ = _ := (pow_mul _ _ _).symm

theorem exists_natPolynomial_fixed_power_budget (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨(C + 1) * C, by nlinarith, ?_⟩
  intro p hp
  exact (hbound p hp).trans (shifted_power_le_fixed_base hp C hC)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

def UnitIntervalValued (T : D.Niltest w) : Prop :=
  ∀ z, (T.observable z).im = 0 ∧ 0 ≤ (T.observable z).re ∧ (T.observable z).re ≤ 1

end RationalFilteredNilmanifold.Niltest

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  (T : D.Niltest w) (hT : T.UnitIntervalValued)
  (psi : D.Space → ℝ) (hpsi : ∀ z, 0 ≤ psi z ∧ psi z ≤ 1)
  (K : ℝ≥0) (hLip : letI := D.metricSpace; LipschitzWith K psi)

noncomputable def positiveLocalization : D.Niltest w where
  orbit := T.orbit
  observable z := (((T.observable z).re * psi z : ℝ) : ℂ)
  normBound := 1
  lipBound := T.lipBound + K
  norm_le z := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hT z).2.1 (hpsi z).1)]
    exact (mul_le_of_le_one_right (hT z).2.1 (hpsi z).2).trans (hT z).2.2
  lipschitz := by
    let := D.metricSpace
    have ht : LipschitzWith T.lipBound (fun z => (T.observable z).re) := by
      simpa only [one_mul, Function.comp_def, RCLike.re_eq_complex_re] using
        (RCLike.lipschitzWith_re (K := ℂ)).comp T.lipschitz
    have hproduct := bounded_weight_cutoff_lipschitz (fun z => (T.observable z).re) psi
      (B := 1)
      (fun z => by rw [abs_of_nonneg (hT z).2.1]; exact (hT z).2.2)
      (fun z => by rw [abs_of_nonneg (hpsi z).1]; exact (hpsi z).2) ht hLip
    simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitz.comp hproduct

theorem positiveLocalization_unit_interval :
    (T.positiveLocalization hT psi hpsi K hLip).UnitIntervalValued := by
  intro z
  exact ⟨rfl, mul_nonneg (hT z).2.1 (hpsi z).1,
    (mul_le_of_le_one_right (hT z).2.1 (hpsi z).2).trans (hT z).2.2⟩

theorem positiveLocalization_eval_re (x : σ → ℤ) :
    ((T.positiveLocalization hT psi hpsi K hLip).eval x).re =
      (T.eval x).re * psi (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval w x T.orbit)) := rfl

theorem positiveLocalization_support :
    tsupport (T.positiveLocalization hT psi hpsi K hLip).observable ⊆ tsupport psi := by
  apply closure_mono
  intro z hz
  change psi z ≠ 0
  intro hzero
  apply hz
  change (((T.observable z).re * psi z : ℝ) : ℂ) = 0
  rw [hzero, mul_zero, Complex.ofReal_zero]

theorem positiveLocalization_complexity {p : ℝ} (hp : 0 ≤ p)
    (hcomplexity : T.ComplexityLE p) (hK : (K : ℝ) ≤ Real.exp p) :
    (T.positiveLocalization hT psi hpsi K hLip).ComplexityLE (p + 4) := by
  refine ⟨hcomplexity.1.mono D (by linarith), ?_⟩
  change Real.log (2 + (1 : ℝ) + ((T.lipBound + K : ℝ≥0) : ℝ)) ≤ p + 4
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [NNReal.coe_add, Real.exp_add]
  have hbudget := observable_budget hcomplexity
  have hnorm := T.normBound.coe_nonneg
  have hone := Real.one_le_exp hp
  have hfive : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hprod := mul_le_mul_of_nonneg_right hfive (Real.exp_nonneg p)
  nlinarith

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.IsRealCentralLieBasis

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L] {d s : ℕ}
  {e : Basis (Fin d) ℝ L} (he : IsRealCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

include he hnil

theorem bch_remainder_mem_tail (i : ℕ) (a : L) {b : L} (hb : b ∈ realBasisTail e i) :
    lieBCH s a b - (a + b) ∈ realBasisTail e (i + 1) :=
  lieBCH_sub_add_mem hnil (he.tailIdeal (i + 1)) a b (he.lie_mem_tail_succ i a hb)

theorem bch_low_coordinate (i : ℕ) (a : L) {b : L} (hb : b ∈ realBasisTail e i)
    (k : Fin d) (hk : k.val ≤ i) :
    e.repr (lieBCH s a b) k = e.repr a k + e.repr b k := by
  have h := he.bch_remainder_mem_tail hnil i a hb k (Nat.lt_succ_of_le hk)
  rw [map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply] at h
  exact sub_eq_zero.mp h

end Erdos3.IsRealCentralLieBasis

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] {d s : ℕ}
  (e : Basis (Fin d) ℝ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def realOrderedBasisTailProduct (i : ℕ) (t : Fin d → ℝ) :
    NilpotentLieBCHGroup L s hnil :=
  (((List.finRange d).drop i).map fun j => (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)).prod

noncomputable def realOrderedBasisProduct (t : Fin d → ℝ) : NilpotentLieBCHGroup L s hnil :=
  realOrderedBasisTailProduct e hnil 0 t

theorem realOrderedBasisTailProduct_step (j : Fin d) (t : Fin d → ℝ) :
    realOrderedBasisTailProduct e hnil j.val t =
      (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil) * realOrderedBasisTailProduct e hnil (j.val + 1) t := by
  unfold realOrderedBasisTailProduct
  rw [List.drop_eq_getElem_cons (by simp), List.map_cons, List.prod_cons]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]

noncomputable def realOrderedBasisPrefixProduct (i : ℕ) (t : Fin d → ℝ) :
    NilpotentLieBCHGroup L s hnil :=
  (((List.finRange d).take i).map fun j => (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)).prod

theorem realOrderedBasisProduct_eq_prefix_mul_tail (i : ℕ) (t : Fin d → ℝ) :
    realOrderedBasisProduct e hnil t =
      realOrderedBasisPrefixProduct e hnil i t * realOrderedBasisTailProduct e hnil i t := by
  unfold realOrderedBasisProduct realOrderedBasisPrefixProduct realOrderedBasisTailProduct
  rw [List.drop_zero, ← List.prod_append, ← List.map_append, List.take_append_drop]

theorem realOrderedBasisPrefixProduct_congr (i : ℕ) {t u : Fin d → ℝ}
    (h : ∀ j : Fin d, j.val < i → t j = u j) :
    realOrderedBasisPrefixProduct e hnil i t = realOrderedBasisPrefixProduct e hnil i u := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  obtain ⟨k, hk, hkj⟩ := List.mem_take_iff_getElem.mp hj
  have hval : k = j.val := by simpa using congrArg Fin.val hkj
  rw [h j (by omega)]

variable [IsScalarTower ℚ ℝ L]

namespace IsRealCentralLieBasis

variable {e} (he : IsRealCentralLieBasis e)
include he

theorem realOrderedBasisTailProduct_mem_tail (i : ℕ) (t : Fin d → ℝ) :
    (realOrderedBasisTailProduct e hnil i t).coord ∈ realBasisTail e i := by
  change realOrderedBasisTailProduct e hnil i t ∈
    NilpotentLieBCHGroup.subgroup (he.tailIdeal i).toLieSubalgebra
  unfold realOrderedBasisTailProduct
  apply list_prod_mem
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  exact (realBasisTail e i).smul_mem _ (real_basis_mem_tail e j (mem_drop_finRange_iff.mp hj))

theorem mul_tail_coordinate (a b : NilpotentLieBCHGroup L s hnil) (j : Fin d)
    (hb : b.coord ∈ realBasisTail e (j.val + 1)) :
    e.repr (a * b).coord j = e.repr a.coord j := by
  change e.repr (lieBCH s a.coord b.coord) j = _
  rw [he.bch_low_coordinate hnil (j.val + 1) a.coord hb j (Nat.le_succ _),
    hb j (Nat.lt_succ_self _), add_zero]

theorem mul_basis_coordinate (a : NilpotentLieBCHGroup L s hnil) (j : Fin d) (t : ℝ) :
    e.repr (a * (⟨t • e j⟩ : NilpotentLieBCHGroup L s hnil)).coord j =
      e.repr a.coord j + t := by
  change e.repr (lieBCH s a.coord (t • e j)) j = _
  rw [he.bch_low_coordinate hnil j.val a.coord
    ((realBasisTail e j.val).smul_mem t (real_basis_mem_tail e j le_rfl)) j le_rfl]
  simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

theorem mul_realOrderedBasisProduct_coordinate (a : NilpotentLieBCHGroup L s hnil)
    (t : Fin d → ℝ) (j : Fin d) :
    e.repr (a * realOrderedBasisProduct e hnil t).coord j =
      e.repr (a * realOrderedBasisPrefixProduct e hnil j.val t).coord j + t j := by
  calc
    _ = e.repr (((a * realOrderedBasisPrefixProduct e hnil j.val t) *
        (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)) *
        realOrderedBasisTailProduct e hnil (j.val + 1) t).coord j := by
      rw [realOrderedBasisProduct_eq_prefix_mul_tail e hnil j.val,
        realOrderedBasisTailProduct_step]
      simp only [mul_assoc]
    _ = e.repr ((a * realOrderedBasisPrefixProduct e hnil j.val t) *
        (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)).coord j :=
      he.mul_tail_coordinate hnil _ _ j (he.realOrderedBasisTailProduct_mem_tail hnil _ t)
    _ = _ := he.mul_basis_coordinate hnil _ j (t j)

end IsRealCentralLieBasis
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

theorem integral_grid_allowance_le_exp (K d H l : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ((K * H ^ (d ^ 3) * l : ℕ) : ℝ) ≤ Real.exp ((p + (K + 5 : ℕ)) ^ (K + 5)) := by
  let C := K + 5
  let t : ℝ := p + C
  have ht : 5 ≤ t := by dsimp [t, C]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hpt : p ≤ t := by dsimp [t]; exact le_add_of_nonneg_right (Nat.cast_nonneg C)
  have hKt : (K : ℝ) ≤ t := by dsimp [t, C]; push_cast; linarith
  have htt : t ≤ t ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ t by linarith) (by decide : 1 ≤ 4)
  have hp4 : ((d ^ 3 : ℕ) : ℝ) * p ≤ t ^ 4 := by
    rw [Nat.cast_pow]
    calc
      _ ≤ p ^ 3 * p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg d) hd 3) hp
      _ = p ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ hp hpt 4
  have hlog : (K : ℝ) + (d ^ 3 : ℕ) * p + p ≤ t ^ C := by
    calc
      _ ≤ t ^ 4 + t ^ 4 + t ^ 4 := add_le_add (add_le_add (hKt.trans htt) hp4) (hpt.trans htt)
      _ = 3 * t ^ 4 := by ring
      _ ≤ t * t ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = t ^ 5 := by ring
      _ ≤ t ^ C := pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hK : (K : ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp (K : ℝ)]
  have hpow : ((H ^ (d ^ 3) : ℕ) : ℝ) ≤ Real.exp ((d ^ 3 : ℕ) * p) := by
    rw [Nat.cast_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg H) hH _
  calc
    _ ≤ Real.exp K * Real.exp ((d ^ 3 : ℕ) * p) * Real.exp p := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact mul_le_mul (mul_le_mul hK hpow (by positivity) (by positivity)) hl
        (by positivity) (by positivity)
    _ = Real.exp ((K : ℝ) + (d ^ 3 : ℕ) * p + p) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr hlog

theorem exists_integral_grid_subgroup_exp (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ),
      0 < l → (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∃ (B : ℕ) (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)),
        0 < B ∧ l ∣ B ∧ (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        Λ ≤ Γ ∧ bchSubgroupCoordinates e Λ = scaledIntegerGrid B := by
  refine ⟨bchIntegralDenominatorBound s + 5, by omega, ?_⟩
  intro ι L _ _ _ e hnil Γ l H p hl hc hinner hp hd hH hlp
  obtain ⟨B, Λ, hB, hdiv, hbound, hΛ, hcoords⟩ := exists_integral_grid_subgroup e hnil Γ l hl hc hinner
  exact ⟨B, Λ, hB, hdiv, (Nat.cast_le.mpr hbound).trans
    (integral_grid_allowance_le_exp _ _ _ _ hp hd hH hlp), hΛ, hcoords⟩

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (e : Basis (Fin d) ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def integralOrderedBasisProduct (B : ℕ) (z : Fin d → ℤ) :
    NilpotentLieBCHGroup L s hnil :=
  orderedBasisProduct e hnil (fun j => (B : ℚ) * (z j : ℚ))

theorem integral_basis_factor_mem (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B) (j : Fin d) (n : ℤ) :
    (⟨((B : ℚ) * (n : ℚ)) • e j⟩ : NilpotentLieBCHGroup L s hnil) ∈ Λ := by
  apply (bchSubgroupCoordinates_repr e Λ _).mp
  rw [hgrid]
  have h := (coordinateGridModule e B).smul_mem n (scaled_basis_mem_coordinateGridModule e B j)
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_comm (n : ℚ) (B : ℚ)] at h
  exact h

theorem integralOrderedBasisProduct_mem (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B) (z : Fin d → ℤ) :
    integralOrderedBasisProduct e hnil B z ∈ Λ := by
  apply list_prod_mem
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact integral_basis_factor_mem e hnil Λ B hgrid j (z j)

namespace IsCentralLieBasis

variable {e} (he : IsCentralLieBasis e)
include he

theorem integralOrderedBasisProduct_injective (B : ℕ) (hB : 0 < B) :
    Function.Injective (integralOrderedBasisProduct e hnil B) := by
  intro z w hzw
  have h := he.orderedBasisProduct_injective hnil hzw
  funext j
  apply Int.cast_injective (α := ℚ)
  exact mul_left_cancel₀ (show (B : ℚ) ≠ 0 by exact_mod_cast hB.ne') (congrFun h j)

theorem exists_integralOrderedBasisProduct
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g ∈ Λ) :
    ∃ z : Fin d → ℤ, integralOrderedBasisProduct e hnil B z = g := by
  classical
  have hfactor (k i : ℕ) (hik : i + k = d)
      (g : NilpotentLieBCHGroup L s hnil) (hg : g ∈ Λ) (hgt : g.coord ∈ basisTail e i) :
      ∃ z : Fin d → ℤ,
        orderedBasisTailProduct e hnil i (fun j => (B : ℚ) * (z j : ℚ)) = g := by
    induction k generalizing i g with
    | zero =>
        have hi : i = d := by omega
        subst i
        refine ⟨fun _ => 0, ?_⟩
        rw [orderedBasisTailProduct_terminal e hnil le_rfl]
        apply NilpotentLieBCHGroup.ext
        have hz : g.coord = 0 := by
          simpa only [basisTail_terminal, Submodule.mem_bot] using hgt
        exact hz.symm
    | succ k ih =>
        have hi : i < d := by omega
        let j : Fin d := ⟨i, hi⟩
        have hcoord := (bchSubgroupCoordinates_repr e Λ g).mpr hg
        rw [hgrid] at hcoord
        obtain ⟨v, hv⟩ := hcoord
        have hvj : e.repr g.coord j = (B : ℚ) * (v j : ℚ) := congrFun hv j
        let a : NilpotentLieBCHGroup L s hnil := ⟨((B : ℚ) * (v j : ℚ)) • e j⟩
        have ha : a ∈ Λ := integral_basis_factor_mem e hnil Λ B hgrid j (v j)
        let r := a⁻¹ * g
        have hr : r ∈ Λ := Λ.mul_mem (Λ.inv_mem ha) hg
        have hrt : r.coord ∈ basisTail e (i + 1) := by
          simpa only [hvj] using he.peel_mem_tail hnil j g hgt
        obtain ⟨z, hz⟩ := ih (i + 1) (by omega) r hr hrt
        let u := Function.update z j (v j)
        have huj : u j = v j := by simp [u]
        have hu : orderedBasisTailProduct e hnil (i + 1) (fun l => (B : ℚ) * (u l : ℚ)) =
            orderedBasisTailProduct e hnil (i + 1) (fun l => (B : ℚ) * (z l : ℚ)) := by
          apply orderedBasisTailProduct_congr
          intro l hl
          have hlj : l ≠ j := by
            intro h
            subst l
            change i + 1 ≤ i at hl
            omega
          simp only [u, Function.update_of_ne hlj]
        refine ⟨u, ?_⟩
        change orderedBasisTailProduct e hnil j.val _ = g
        rw [orderedBasisTailProduct_step, huj]
        change a * orderedBasisTailProduct e hnil (i + 1) _ = g
        rw [hu, hz]
        exact mul_inv_cancel_left a g
  exact hfactor d 0 (by omega) g hg (by simp [basisTail_zero])

theorem exists_unique_integralOrderedBasisProduct
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ) (hB : 0 < B)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g ∈ Λ) :
    ∃! z : Fin d → ℤ, integralOrderedBasisProduct e hnil B z = g := by
  obtain ⟨z, hz⟩ := he.exists_integralOrderedBasisProduct hnil Λ B hgrid g hg
  exact ⟨z, hz, fun w hw => he.integralOrderedBasisProduct_injective hnil B hB (hw.trans hz.symm)⟩

end IsCentralLieBasis
end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (e : Basis (Fin d) ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def realIntegralOrderedBasisProduct (B : ℕ) (z : Fin d → ℤ) :
    NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) :=
  realOrderedBasisProduct (e.baseChange ℝ) (realification_lowerCentralSeries_eq_bot hnil)
    (fun j => (B : ℝ) * (z j : ℝ))

theorem realification_integralOrderedBasisProduct (B : ℕ) (z : Fin d → ℤ) :
    realificationHom (integralOrderedBasisProduct e hnil B z) =
      realIntegralOrderedBasisProduct e hnil B z := by
  unfold integralOrderedBasisProduct orderedBasisProduct orderedBasisTailProduct
    realIntegralOrderedBasisProduct realOrderedBasisProduct realOrderedBasisTailProduct
  rw [map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  apply NilpotentLieBCHGroup.ext
  change rationalLieInclusion (((B : ℚ) * (z j : ℚ)) • e j) =
    ((B : ℝ) * (z j : ℝ)) • (e.baseChange ℝ) j
  rw [map_smul, Basis.baseChange_apply]
  simp only [rationalLieInclusion_apply, ← Rat.cast_smul_eq_qsmul ℝ,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]

theorem realIntegralOrderedBasisProduct_mem
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B) (z : Fin d → ℤ) :
    realIntegralOrderedBasisProduct e hnil B z ∈ Λ.map realificationHom := by
  exact Subgroup.mem_map.mpr ⟨integralOrderedBasisProduct e hnil B z,
    integralOrderedBasisProduct_mem e hnil Λ B hgrid z,
    realification_integralOrderedBasisProduct e hnil B z⟩

namespace IsCentralLieBasis

variable {e} (he : IsCentralLieBasis e)
include he

theorem exists_realIntegralOrderedBasisProduct
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (hg : g ∈ Λ.map realificationHom) :
    ∃ z : Fin d → ℤ, realIntegralOrderedBasisProduct e hnil B z = g := by
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨z, hz⟩ := he.exists_integralOrderedBasisProduct hnil Λ B hgrid a ha
  exact ⟨z, (realification_integralOrderedBasisProduct e hnil B z).symm.trans
    (congrArg realificationHom hz)⟩

end IsCentralLieBasis
end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_controlled_integral_coordinates (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (e : Basis (Fin d) ℚ L) (_he : IsCentralLieBasis e)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ),
      0 < l → (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∃ (B : ℕ) (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)),
        0 < B ∧ l ∣ B ∧ (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        Λ ≤ Γ ∧ (Λ.subgroupOf Γ).FiniteIndex ∧
        bchSubgroupCoordinates e Λ = scaledIntegerGrid B ∧
        ∀ g ∈ Λ, ∃! z : Fin d → ℤ, integralOrderedBasisProduct e hnil B z = g := by
  obtain ⟨C, hC, hgrid⟩ := exists_integral_grid_subgroup_exp s
  obtain ⟨I, _, hindex⟩ := exists_subgroup_index_exp_bound s
  refine ⟨C, hC, ?_⟩
  intro L _ _ d e he hnil Γ l H p hl hc hinner houter hp hd hH hlp
  obtain ⟨B, Λ, hB, hdiv, hbound, hΛ, hcoords⟩ :=
    hgrid e hnil Γ l H p hl hc hinner hp (by simpa only [Fintype.card_fin] using hd) hH hlp
  have hpq : p ≤ (p + C) ^ C := by
    calc
      p ≤ p + C := le_add_of_nonneg_right (Nat.cast_nonneg C)
      _ ≤ (p + C) ^ C := by
        simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ p + C by
          have : (2 : ℝ) ≤ C := by exact_mod_cast hC
          linarith) (show 1 ≤ C by omega)
  have hfinite := (hindex e hnil Γ Λ l B H ((p + C) ^ C) hΛ hl hB houter
    (by rw [hcoords]) hc (hp.trans hpq) (by simpa only [Fintype.card_fin] using hd.trans hpq)
    (hH.trans (Real.exp_le_exp.mpr hpq)) (hlp.trans (Real.exp_le_exp.mpr hpq)) hbound).1
  exact ⟨B, Λ, hB, hdiv, hbound, hΛ, hfinite, hcoords,
    he.exists_unique_integralOrderedBasisProduct hnil Λ B hB hcoords⟩

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] {d s : ℕ}
  (e : Basis (Fin d) ℝ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def realOrderedSlots (B : ℝ) (a : NilpotentLieBCHGroup L s hnil) :
    TriangularSlots d where
  center x j := -e.repr (a * realOrderedBasisPrefixProduct e hnil j.val
    (fun k => B * x k)).coord j / B
  lower j x y h := by
    have hp : realOrderedBasisPrefixProduct e hnil j.val (fun k => B * x k) =
        realOrderedBasisPrefixProduct e hnil j.val (fun k => B * y k) := by
      apply realOrderedBasisPrefixProduct_congr
      intro k hk
      rw [h k hk]
    rw [hp]

namespace IsRealCentralLieBasis

variable [IsScalarTower ℚ ℝ L] {e} (he : IsRealCentralLieBasis e)
include he

theorem realOrderedSlots_residual (B : ℝ) (hB : B ≠ 0)
    (a : NilpotentLieBCHGroup L s hnil) (b : Fin d → ℤ) :
    (realOrderedSlots e hnil B a).residual b = fun j =>
      e.repr (a * realOrderedBasisProduct e hnil (fun k => B * (b k : ℝ))).coord j / B := by
  funext j
  dsimp only [TriangularSlots.residual, realOrderedSlots]
  rw [he.mul_realOrderedBasisProduct_coordinate hnil]
  field_simp; ring

theorem smul_realOrderedSlots_residual (B : ℝ) (hB : B ≠ 0)
    (a : NilpotentLieBCHGroup L s hnil) (b : Fin d → ℤ) :
    B • (realOrderedSlots e hnil B a).residual b =
      e.equivFun (a * realOrderedBasisProduct e hnil (fun k => B * (b k : ℝ))).coord := by
  rw [he.realOrderedSlots_residual hnil B hB]
  funext j
  change B * (_ / B) = _
  exact mul_div_cancel₀ _ hB

end IsRealCentralLieBasis
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Set
open scoped NNReal

variable {ι X : Type*} [Fintype ι] [MetricSpace X]

noncomputable def chartCoordinateKernel (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) : (ι → ℝ) → ℝ := chartCutoff phi.symm F

omit [Fintype ι] in
theorem chartCoordinateKernel_of_mem (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) {v : ι → ℝ} (hv : v ∈ phi.source) :
    chartCoordinateKernel phi F v = F (phi v) := by
  classical
  change (if v ∈ phi.source then F (phi v) else 0) = _
  rw [if_pos hv]

omit [Fintype ι] in
theorem chartCoordinateKernel_of_not_mem (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) {v : ι → ℝ} (hv : v ∉ phi.source) :
    chartCoordinateKernel phi F v = 0 := by
  classical
  change (if v ∈ phi.source then F (phi v) else 0) = _
  rw [if_neg hv]

omit [Fintype ι] in
theorem chartCoordinateKernel_range (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (v : ι → ℝ) :
    0 ≤ chartCoordinateKernel phi F v ∧ chartCoordinateKernel phi F v ≤ 1 :=
  chartCutoff_range phi.symm F hF v

theorem chartCoordinateKernel_support (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) {r : ℝ} (hr : 0 < r)
    (hsource : phi.source = {v | ∀ i, |v i| < r})
    (hinner : tsupport F ⊆ phi '' Metric.closedBall 0 (3 * r / 4)) :
    Function.support (chartCoordinateKernel phi F) ⊆ Metric.closedBall 0 (3 * r / 4) := by
  intro v hv
  change chartCoordinateKernel phi F v ≠ 0 at hv
  have hvs : v ∈ phi.source := by
    by_contra h
    exact hv (chartCoordinateKernel_of_not_mem phi F h)
  have hFv : F (phi v) ≠ 0 := by
    rwa [chartCoordinateKernel_of_mem phi F hvs] at hv
  obtain ⟨u, hu, heq⟩ := hinner (subset_closure hFv)
  have hus := closedBox_subset_chart_source phi hr hsource hu
  have huv : u = v := by
    calc
      u = phi.symm (phi u) := (phi.left_inv hus).symm
      _ = phi.symm (phi v) := congrArg phi.symm heq
      _ = v := phi.left_inv hvs
  exact huv ▸ hu

theorem chartCoordinateKernel_lipschitz (phi : OpenPartialHomeomorph (ι → ℝ) X)
    (F : X → ℝ) (A K r : ℝ≥0) (hr : 0 < r)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hLip : LipschitzWith A F)
    (hsource : phi.source = {v | ∀ i, |v i| < (r : ℝ)})
    (hinner : tsupport F ⊆ phi '' Metric.closedBall 0 (3 * (r : ℝ) / 4))
    (hForward : LipschitzOnWith K phi phi.source) :
    LipschitzWith (A * K + 1 / (r / 4)) (chartCoordinateKernel phi F) := by
  apply lipschitz_chartCutoff phi.symm F A K (r / 4) (by positivity) hF hLip hForward
  intro v hv hFv y hy
  change v ∈ phi.source at hv
  change y ∉ phi.source at hy
  have hvk : chartCoordinateKernel phi F v ≠ 0 := by
    rwa [chartCoordinateKernel_of_mem phi F hv]
  have hball := chartCoordinateKernel_support phi F hr hsource hinner hvk
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  obtain ⟨i, hyi⟩ : ∃ i, (r : ℝ) ≤ |y i| := by
    simpa only [hsource, mem_ofPred_eq, not_forall, not_lt] using hy
  have hvi : |v i| ≤ 3 * (r : ℝ) / 4 := by
    calc
      |v i| = ‖v i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
      _ ≤ _ := hball
  have hd : |y i - v i| ≤ dist v y := by
    simpa only [Real.dist_eq, abs_sub_comm] using dist_le_pi_dist v y i
  have ht : |y i| ≤ |y i - v i| + |v i| := by
    simpa only [sub_add_cancel] using abs_add_le (y i - v i) (v i)
  change (r : ℝ) / 4 ≤ dist v y
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem chartKernelScaling_lipschitz (d B : ℕ) :
    LipschitzWith (B : ℝ≥0) (fun x : Fin d → ℝ => (B : ℝ) • x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B), NNReal.coe_natCast]
  exact le_rfl

variable {X : Type*} [MetricSpace X] {d : ℕ}
  (phi : OpenPartialHomeomorph (Fin d → ℝ) X) (F : X → ℝ)
  (A K r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1)
  (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hLip : LipschitzWith A F)
  (hsource : phi.source = {v | ∀ i, |v i| < (r : ℝ)})
  (hinner : tsupport F ⊆ phi '' Metric.closedBall 0 (3 * (r : ℝ) / 4))
  (hForward : LipschitzOnWith K phi phi.source) (B : ℕ) (hB : 4 ≤ B)

noncomputable def scaledChartKernel : PatchKernel d where
  value x := chartCoordinateKernel phi F ((B : ℝ) • x)
  nonneg x := (chartCoordinateKernel_range phi F hF _).1
  le_one x := (chartCoordinateKernel_range phi F hF _).2
  support x hx i := by
    have hb := chartCoordinateKernel_support phi F hr hsource hinner hx
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have hi : (B : ℝ) * |x i| ≤ 3 * (r : ℝ) / 4 := by
      calc
        (B : ℝ) * |x i| = ‖((B : ℝ) • x) i‖ := by
          simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)]
        _ ≤ ‖(B : ℝ) • x‖ := norm_le_pi_norm ((B : ℝ) • x) i
        _ ≤ _ := hb
    have hBr : (4 : ℝ) ≤ B := by exact_mod_cast hB
    have hsmall := mul_le_mul_of_nonneg_right hBr (abs_nonneg (x i))
    have hr1' : (r : ℝ) ≤ 1 := hr1
    linarith
  lip := (A * K + 1 / (r / 4)) * B
  lipschitz := by
    simpa only [Function.comp_def] using
      (chartCoordinateKernel_lipschitz phi F A K r hr hF hLip hsource hinner hForward).comp
        (chartKernelScaling_lipschitz d B)

theorem chartKernel_log_bound {A K r : ℝ≥0} {B : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hA : (A : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p)
    (hr : 1 / (r : ℝ) ≤ Real.exp p) (hB : (B : ℝ) ≤ Real.exp p) :
    Real.log (2 + (((A * K + 1 / (r / 4)) * B : ℝ≥0) : ℝ)) ≤ 3 * p + 6 := by
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat]
  rw [show 1 / ((r : ℝ) / 4) = 4 * (1 / (r : ℝ)) by ring]
  have he : 1 ≤ Real.exp p := Real.one_le_exp hp
  have he3 : 1 ≤ Real.exp p ^ 3 := one_le_pow₀ he
  have he23 : Real.exp p ^ 2 ≤ Real.exp p ^ 3 := pow_le_pow_right₀ he (by decide)
  have hAK := mul_le_mul hA hK K.coe_nonneg (Real.exp_nonneg p)
  have hfour := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 4)
  have hprod := mul_le_mul (add_le_add hAK hfour) hB (Nat.cast_nonneg B)
    (show 0 ≤ Real.exp p * Real.exp p + 4 * Real.exp p by positivity)
  have hseven : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
  have hlast := mul_le_mul_of_nonneg_left hseven (show 0 ≤ Real.exp p ^ 3 by positivity)
  rw [Real.exp_add]
  have heq : Real.exp (3 * p) = Real.exp p ^ 3 := by
    simpa using Real.exp_nat_mul p 3
  rw [heq]
  nlinarith

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ} (T : D.Niltest w)

theorem realObservable_lipschitz :
    letI := D.metricSpace
    LipschitzWith T.lipBound (fun x => (T.observable x).re) := by
  let := D.metricSpace
  simpa only [one_mul, Function.comp_def, RCLike.re_eq_complex_re] using
    (RCLike.lipschitzWith_re (K := ℂ)).comp T.lipschitz

theorem realObservable_tsupport :
    tsupport (fun x => (T.observable x).re) ⊆ tsupport T.observable := by
  apply closure_mono
  intro x hx
  change T.observable x ≠ 0
  intro hzero
  apply hx
  change (T.observable x).re = 0
  rw [hzero, Complex.zero_re]

variable (hT : T.UnitIntervalValued) (phi : OpenPartialHomeomorph (Fin d → ℝ) D.Space)
  (K r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1)
  (hsource : phi.source = {v | ∀ i, |v i| < (r : ℝ)})
  (hinner : tsupport T.observable ⊆ phi '' Metric.closedBall 0 (3 * (r : ℝ) / 4))
  (hForward : letI := D.metricSpace; LipschitzOnWith K phi phi.source) (hgrid : 4 ≤ D.grid)

noncomputable def chartKernel : PatchKernel d := by
  let := D.metricSpace
  exact scaledChartKernel phi (fun x => (T.observable x).re) T.lipBound K r hr hr1
    (fun x => (hT x).2) T.realObservable_lipschitz hsource
    (T.realObservable_tsupport.trans hinner) hForward D.grid hgrid

theorem chartKernel_lip :
    (T.chartKernel hT phi K r hr hr1 hsource hinner hForward hgrid).lip =
      (T.lipBound * K + 1 / (r / 4)) * D.grid := rfl

theorem chartKernel_value (v : Fin d → ℝ) :
    letI := D.metricSpace
    (T.chartKernel hT phi K r hr hr1 hsource hinner hForward hgrid).value v =
      chartCoordinateKernel phi (fun x => (T.observable x).re) ((D.grid : ℝ) • v) := rfl

theorem chartKernel_log_bound {p : ℝ} (hp : 0 ≤ p) (hcomplexity : T.ComplexityLE p)
    (hK : (K : ℝ) ≤ Real.exp p) (hri : 1 / (r : ℝ) ≤ Real.exp p) :
    Real.log (2 + ((T.chartKernel hT phi K r hr hr1 hsource hinner hForward hgrid).lip : ℝ)) ≤
      3 * p + 6 := by
  rw [T.chartKernel_lip]
  apply Erdos3.chartKernel_log_bound hp ?_ hK hri hcomplexity.1.2.1
  have hb := observable_budget hcomplexity
  linarith [T.normBound.coe_nonneg]

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem triangular_patchValue_eq_chartObservable {G : Type*} [Group G] {d : ℕ}
    (Λ : Subgroup G) [MetricSpace (G ⧸ Λ)] (q : G ≃ (Fin d → ℝ))
    (gamma : (Fin d → ℤ) → G) (hgamma : ∀ b, gamma b ∈ Λ)
    (hsurj : ∀ a ∈ Λ, ∃ b, gamma b = a) (z g : G)
    (phi : OpenPartialHomeomorph (Fin d → ℝ) (G ⧸ Λ))
    (hphi : ∀ v, phi v = QuotientGroup.mk (z * q.symm v))
    (F : (G ⧸ Λ) → ℝ) (hF : Function.support F ⊆ phi.target)
    (A : TriangularSlots d) (Phi : PatchKernel d) (B : ℝ)
    (hPhi : ∀ v, Phi.value v = chartCoordinateKernel phi F (B • v))
    (hA : ∀ b, B • A.residual b = q (z⁻¹ * g * gamma b)) :
    A.patchValue Phi = F (QuotientGroup.mk g) := by
  have hchart (b : Fin d → ℤ) : phi (B • A.residual b) = QuotientGroup.mk g := by
    rw [hphi, hA, q.symm_apply_apply]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
    exact QuotientGroup.mk_mul_of_mem g (hgamma b)
  by_cases hzero : F (QuotientGroup.mk g) = 0
  · rw [hzero]
    apply A.patchValue_eq_zero
    intro b
    rw [hPhi]
    by_cases hb : B • A.residual b ∈ phi.source
    · rw [chartCoordinateKernel_of_mem phi F hb, hchart b, hzero]
    · exact chartCoordinateKernel_of_not_mem phi F hb
  · have hx : QuotientGroup.mk g ∈ phi.target := hF hzero
    let v := phi.symm (QuotientGroup.mk g)
    have hv : v ∈ phi.source := phi.map_target hx
    have heq : (QuotientGroup.mk (z * q.symm v) : G ⧸ Λ) = QuotientGroup.mk g :=
      (hphi v).symm.trans (phi.right_inv hx)
    have hmem : g⁻¹ * (z * q.symm v) ∈ Λ := QuotientGroup.eq.mp heq.symm
    obtain ⟨b, hb⟩ := hsurj _ hmem
    have hcoord : B • A.residual b = v := by
      rw [hA, hb]
      have hcancel : z⁻¹ * g * (g⁻¹ * (z * q.symm v)) = q.symm v := by group
      rw [hcancel, q.apply_symm_apply]
    have hvalue : Phi.value (A.residual b) = F (QuotientGroup.mk g) := by
      rw [hPhi, hcoord, chartCoordinateKernel_of_mem phi F hv, phi.right_inv hx]
    have hnz : Phi.value (A.residual b) ≠ 0 := by rwa [hvalue]
    exact (A.patchValue_eq_of_nonzero Phi hnz).trans hvalue

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.IsCentralLieBasis

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
  (Λ : Subgroup (NilpotentLieBCHGroup L s hnil))
  [MetricSpace (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
    (realification_lowerCentralSeries_eq_bot hnil) ⧸ Λ.map realificationHom)]

include he

theorem realOrderedSlots_patchValue (B : ℕ) (hB : 0 < B)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (z g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (phi : OpenPartialHomeomorph (Fin d → ℝ)
      (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
        (realification_lowerCentralSeries_eq_bot hnil) ⧸ Λ.map realificationHom))
    (hphi : ∀ v, phi v = QuotientGroup.mk
      (z * (⟨(e.baseChange ℝ).equivFun.symm v⟩ : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
        (realification_lowerCentralSeries_eq_bot hnil))))
    (F : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
      (realification_lowerCentralSeries_eq_bot hnil) ⧸ Λ.map realificationHom) → ℝ)
    (hF : Function.support F ⊆ phi.target) (Phi : PatchKernel d)
    (hPhi : ∀ v, Phi.value v = chartCoordinateKernel phi F ((B : ℝ) • v)) :
    (realOrderedSlots (e.baseChange ℝ) (realification_lowerCentralSeries_eq_bot hnil)
      (B : ℝ) (z⁻¹ * g)).patchValue Phi = F (QuotientGroup.mk g) := by
  let q : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ≃
      (Fin d → ℝ) :=
    { toFun := fun a => (e.baseChange ℝ).equivFun a.coord
      invFun := fun v => ⟨(e.baseChange ℝ).equivFun.symm v⟩
      left_inv := fun a => NilpotentLieBCHGroup.ext
        ((e.baseChange ℝ).equivFun.symm_apply_apply a.coord)
      right_inv := fun v => (e.baseChange ℝ).equivFun.apply_symm_apply v }
  apply triangular_patchValue_eq_chartObservable (Λ.map realificationHom)
    q (realIntegralOrderedBasisProduct e hnil B)
    (realIntegralOrderedBasisProduct_mem e hnil Λ B hgrid)
    (he.exists_realIntegralOrderedBasisProduct hnil Λ B hgrid) z g phi hphi F hF
    _ Phi (B : ℝ) hPhi
  intro b
  exact he.real_baseChange.smul_realOrderedSlots_residual
    (realification_lowerCentralSeries_eq_bot hnil) (B : ℝ)
    (by exact_mod_cast hB.ne') (z⁻¹ * g) b

end Erdos3.IsCentralLieBasis

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ τ R S V : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]

theorem eval₂_substitute (f : σ → MvPolynomial τ R) (x : τ → S)
    (p : VectorPolynomial σ R V) :
    eval₂ x (substitute f p) = eval₂ (fun i => MvPolynomial.aeval x (f i)) p := by
  induction p using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [substitute_tmul, eval₂_tmul]
      rw [MvPolynomial.comp_aeval_apply]
  | add p q hp hq => simp only [map_add, hp, hq]

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ} (F : NilpotentLieFiltration L s)

theorem polynomialOrbitSubstitute_realEval {w : σ → ℕ} {v : τ → ℕ}
    (f : σ → MvPolynomial τ ℚ) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (p : F.PolynomialOrbit w) (x : τ → ℝ) :
    F.polynomialOrbitRealEval v x (F.polynomialOrbitSubstitute f hf p) =
      F.polynomialOrbitRealEval w (fun i => MvPolynomial.aeval x (f i)) p := by
  apply NilpotentLieBCHGroup.ext
  exact eval₂_substitute f x p.log

theorem polynomialOrbitRealEval_constant (w : σ → ℕ) (a : F.Group) (x : σ → ℝ) :
    F.polynomialOrbitRealEval w x (F.constantPolynomialOrbit w a) = a := by
  apply NilpotentLieBCHGroup.ext
  change eval₂ x (monomial 0 a.coord) = a.coord
  rw [eval₂_monomial, Finsupp.prod_zero_index, one_smul]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem real_adapted_coordinate_degree (e : Basis ι ℚ L) (omega : ι → ℕ)
    (hlayer : ∀ k, F.layer k = Submodule.span ℚ (e '' {j | k ≤ omega j}))
    {w : σ → ℕ} (p : F.realification.PolynomialOrbit w) (j : ι) :
    coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom p.log ∈
      weightedSupportLE w (omega j) := by
  rw [mem_weightedSupportLE_iff, scalar_weightedDegree_le_iff]
  intro α hα
  rw [coeff_coordinate]
  change (e.baseChange ℝ).repr (coefficients p.log α) j = 0
  have hm := (F.realification.adapted_iff_coefficients w p.log).mp p.adapted α
  change coefficients p.log α ∈ (F.realLayer (Finsupp.weight w α)).toSubmodule at hm
  rw [F.realLayer_eq_span_basis e _ _ (hlayer _), (e.baseChange ℝ).mem_span_image] at hm
  by_contra h
  exact (not_le_of_gt hα) (hm (Finsupp.mem_support_iff.mpr h))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis (Fin d) ℚ L) (omega : Fin d → ℕ)
  (hlayer : ∀ k, F.layer k = Submodule.span ℚ (e '' {j | k ≤ omega j}))

include hlayer

theorem real_scaled_adapted_basis_mem (B : ℝ) (j : Fin d) :
    B • (e.baseChange ℝ) j ∈ F.realification.layer (omega j) := by
  change B • (e.baseChange ℝ) j ∈ (F.realLayer (omega j)).toSubmodule
  rw [F.realLayer_eq_span_basis e _ _ (hlayer _)]
  exact Submodule.smul_mem _ B (Submodule.subset_span ⟨j, by simp, rfl⟩)

noncomputable def orderedSlotFactor (B : ℝ) (i j : Fin d) :
    F.realification.PolynomialOrbit (patchVariableWeight (σ := σ) omega i) := by
  classical
  exact if h : j.val < i.val then
    polynomialOrbitOfLog
      (monomial (Finsupp.single (Sum.inr (⟨j.val, h⟩ : Fin i.val)) 1)
        (B • (e.baseChange ℝ) j)) (by
      apply (F.realification.mem_adaptedSubmodule _ _).mp
      apply F.realification.monomial_mem_adaptedSubmodule
      simpa only [Finsupp.weight_single, one_smul, patchVariableWeight,
        Sum.elim_inr, earlierSlot, Fin.eta] using
        F.real_scaled_adapted_basis_mem e omega hlayer B j)
  else 1

theorem orderedSlotFactor_realEval (B : ℝ) (i j : Fin d)
    (u : σ → ℝ) (v : Fin d → ℝ) :
    F.realification.polynomialOrbitRealEval (patchVariableWeight omega i)
      (Sum.elim u (fun k => v (earlierSlot i k)))
      (F.orderedSlotFactor e omega hlayer B i j) =
      (⟨(if j.val < i.val then B * v j else 0) • (e.baseChange ℝ) j⟩ :
        F.realification.Group) := by
  classical
  by_cases h : j.val < i.val
  · apply NilpotentLieBCHGroup.ext
    simp only [orderedSlotFactor, dif_pos h, polynomialOrbitRealEval_coord,
      polynomialOrbitOfLog_log, eval₂_monomial, pow_zero, Finsupp.prod_single_index,
      pow_one, Sum.elim_inr, earlierSlot, Fin.eta, if_pos h, smul_smul]
    rw [mul_comm]
  · simp only [orderedSlotFactor, dif_neg h, map_one, if_neg h, zero_smul]
    rfl

noncomputable def orderedSlotOrbit (B : ℝ) (a : F.realification.Group)
    (p : F.realification.PolynomialOrbit (fun _ : σ => 1)) (i : Fin d) :
    F.realification.PolynomialOrbit (patchVariableWeight (σ := σ) omega i) :=
  F.realification.constantPolynomialOrbit _ a *
    F.realification.polynomialOrbitSubstitute
      (w := fun _ : σ => 1) (v := patchVariableWeight omega i)
      (fun x => (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ Fin i.val) ℚ))
      (by
        intro x
        simpa only [patchVariableWeight, Sum.elim_inl] using
          (weightedSupportLE_X (R := ℚ) (patchVariableWeight (σ := σ) omega i) (Sum.inl x))) p *
    ((List.finRange d).map (F.orderedSlotFactor e omega hlayer B i)).prod

theorem orderedSlotOrbit_realEval (B : ℝ) (a : F.realification.Group)
    (p : F.realification.PolynomialOrbit (fun _ : σ => 1)) (i : Fin d)
    (u : σ → ℝ) (v : Fin d → ℝ) :
    F.realification.polynomialOrbitRealEval (patchVariableWeight omega i)
      (Sum.elim u (fun k => v (earlierSlot i k)))
      (F.orderedSlotOrbit e omega hlayer B a p i) =
      a * F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p *
        realOrderedBasisProduct (e.baseChange ℝ) F.realification.lowerCentralSeries_eq_bot
          (fun j => if j.val < i.val then B * v j else 0) := by
  classical
  simp only [orderedSlotOrbit, map_mul, polynomialOrbitRealEval_constant,
    map_list_prod, List.map_map, Function.comp_def, orderedSlotFactor_realEval]
  rw [F.realification.polynomialOrbitSubstitute_realEval]
  simp only [MvPolynomial.aeval_X, Sum.elim_inl]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis (Fin d) ℚ L) (omega : Fin d → ℕ)
  (hlayer : ∀ k, F.layer k = Submodule.span ℚ (e '' {j | k ≤ omega j}))

theorem orderedSlotOrbit_coordinate (he : IsCentralLieBasis e) (B : ℝ)
    (a : F.realification.Group) (p : F.realification.PolynomialOrbit (fun _ : σ => 1))
    (i : Fin d) (u : σ → ℝ) (v : Fin d → ℝ) :
    MvPolynomial.eval (Sum.elim u (fun k => v (earlierSlot i k)))
      (coordinate ((e.baseChange ℝ).coord i).toAddMonoidHom
        (F.orderedSlotOrbit e omega hlayer B a p i).log) =
      (e.baseChange ℝ).repr
        ((a * F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p) *
          realOrderedBasisPrefixProduct (e.baseChange ℝ)
            F.realification.lowerCentralSeries_eq_bot i.val (fun j => B * v j)).coord i := by
  rw [← coordinate_eval₂]
  change (e.baseChange ℝ).repr
    (F.realification.polynomialOrbitRealEval _ _
      (F.orderedSlotOrbit e omega hlayer B a p i)).coord i = _
  rw [F.orderedSlotOrbit_realEval,
    he.real_baseChange.mul_realOrderedBasisProduct_coordinate,
    if_neg (lt_irrefl i.val), add_zero]
  have hp : realOrderedBasisPrefixProduct (e.baseChange ℝ)
      F.realification.lowerCentralSeries_eq_bot i.val
      (fun j => if j.val < i.val then B * v j else 0) =
      realOrderedBasisPrefixProduct (e.baseChange ℝ)
        F.realification.lowerCentralSeries_eq_bot i.val (fun j => B * v j) := by
    apply realOrderedBasisPrefixProduct_congr
    intro j hj
    exact if_pos hj
  rw [hp]

noncomputable def orderedPolynomialSlots (B : ℝ) (a : F.realification.Group)
    (p : F.realification.PolynomialOrbit (fun _ : σ => 1)) : PolynomialSlots σ d omega where
  center i := MvPolynomial.C (-1 / B) *
    coordinate ((e.baseChange ℝ).coord i).toAddMonoidHom
      (F.orderedSlotOrbit e omega hlayer B a p i).log
  degree i := by
    simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (patchVariableWeight omega i) 0 (-1 / B))
      (F.real_adapted_coordinate_degree e omega hlayer
        (F.orderedSlotOrbit e omega hlayer B a p i) i)

theorem orderedPolynomialSlots_slots (he : IsCentralLieBasis e) (B : ℝ)
    (a : F.realification.Group) (p : F.realification.PolynomialOrbit (fun _ : σ => 1))
    (u : σ → ℝ) :
    (F.orderedPolynomialSlots e omega hlayer B a p).slots u =
      realOrderedSlots (e.baseChange ℝ) F.realification.lowerCentralSeries_eq_bot B
        (a * F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p) := by
  apply TriangularSlots.ext
  intro v i
  change MvPolynomial.aeval (Sum.elim u (fun k => v (earlierSlot i k)))
    (MvPolynomial.C (-1 / B) * coordinate ((e.baseChange ℝ).coord i).toAddMonoidHom
      (F.orderedSlotOrbit e omega hlayer B a p i).log) = _
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_eq_eval,
    F.orderedSlotOrbit_coordinate e omega hlayer he]
  dsimp only [realOrderedSlots]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
  ring

noncomputable def orderedPolynomialPatch (hpos : ∀ i, 1 ≤ omega i)
    (hmax : ∀ i, omega i ≤ s) (hmono : Monotone omega) (B : ℝ)
    (a : F.realification.Group) (p : F.realification.PolynomialOrbit (fun _ : σ => 1))
    (Phi : PatchKernel d) : PolynomialPatch σ s d where
  weight := omega
  weight_pos := hpos
  weight_le := hmax
  weight_mono := hmono
  form := F.orderedPolynomialSlots e omega hlayer B a p
  kernel := Phi

theorem orderedPolynomialPatch_value (he : IsCentralLieBasis e)
    (hpos : ∀ i, 1 ≤ omega i) (hmax : ∀ i, omega i ≤ s) (hmono : Monotone omega)
    (B : ℝ) (a : F.realification.Group)
    (p : F.realification.PolynomialOrbit (fun _ : σ => 1)) (Phi : PatchKernel d)
    (u : σ → ℝ) :
    (F.orderedPolynomialPatch e omega hlayer hpos hmax hmono B a p Phi).value u =
      (realOrderedSlots (e.baseChange ℝ) F.realification.lowerCentralSeries_eq_bot B
        (a * F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p)).patchValue Phi := by
  change ((F.orderedPolynomialSlots e omega hlayer B a p).slots u).patchValue Phi = _
  rw [F.orderedPolynomialSlots_slots e omega hlayer he]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis (Fin d) ℚ L) (omega : Fin d → ℕ)
  (hlayer : ∀ k, F.layer k = Submodule.span ℚ (e '' {j | k ≤ omega j}))
  (Λ : Subgroup F.Group) [MetricSpace (F.realification.Group ⧸ Λ.map realificationHom)]

theorem orderedPolynomialPatch_chart_value (he : IsCentralLieBasis e)
    (hpos : ∀ i, 1 ≤ omega i) (hmax : ∀ i, omega i ≤ s) (hmono : Monotone omega)
    (B : ℕ) (hB : 0 < B) (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (z : F.realification.Group) (p : F.realification.PolynomialOrbit (fun _ : σ => 1))
    (phi : OpenPartialHomeomorph (Fin d → ℝ) (F.realification.Group ⧸ Λ.map realificationHom))
    (hphi : ∀ v, phi v = QuotientGroup.mk
      (z * (⟨(e.baseChange ℝ).equivFun.symm v⟩ : F.realification.Group)))
    (f : (F.realification.Group ⧸ Λ.map realificationHom) → ℝ)
    (hf : Function.support f ⊆ phi.target) (Phi : PatchKernel d)
    (hPhi : ∀ v, Phi.value v = chartCoordinateKernel phi f ((B : ℝ) • v)) (u : σ → ℝ) :
    (F.orderedPolynomialPatch e omega hlayer hpos hmax hmono (B : ℝ) z⁻¹ p Phi).value u =
      f (QuotientGroup.mk (F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p)) := by
  rw [F.orderedPolynomialPatch_value e omega hlayer he]
  exact he.realOrderedSlots_patchValue F.lowerCentralSeries_eq_bot Λ B hB hgrid z
    (F.realification.polynomialOrbitRealEval (fun _ : σ => 1) u p) phi hphi f hf Phi hPhi

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

noncomputable def adaptedLayerBasis (j : ℕ) :
    Basis (Fin (finrank ℚ (F.layer j))) ℚ (F.layer j) := by
  classical
  let c := supportedSubmoduleBasis b (F.layer j) {i | j ≤ w i} (hlayers j)
  exact c.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis c).symm)

theorem adaptedLayerBasis_height (j : ℕ) (i : Fin (finrank ℚ (F.layer j))) (k : Fin d) :
    RationalHeightLE (b.repr (F.adaptedLayerBasis b w hlayers j i) k) 1 := by
  classical
  unfold adaptedLayerBasis
  rw [Basis.reindex_apply, supportedSubmoduleBasis_coe]
  exact basis_repr_height_one b _ k

noncomputable def ofAdaptedBasis (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N) :
    RationalFilteredNilmanifold L s d where
  filtration := F
  basis := b
  layerBasis i := F.adaptedLayerBasis b w hlayers (i.val + 1)
  lattice := Γ
  grid := N
  grid_pos := hN
  inner_grid := hin
  outer_grid := hout

theorem ofAdaptedBasis_geometry (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N)
    {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hNp : (N : ℝ) ≤ Real.exp p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ p) :
    (F.ofAdaptedBasis b w hlayers Γ N hN hin hout).GeometryComplexityLE p := by
  refine ⟨hd, hNp, hc, ?_⟩
  intro i j k
  exact rationalLogHeight_le_of_height (F.adaptedLayerBasis_height b w hlayers _ j k)
    (by simpa only [Nat.cast_one] using Real.one_le_exp hp)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def scaleComplex (T : D.Niltest w) (c : ℂ) : D.Niltest w where
  orbit := T.orbit
  observable := fun x => c * T.observable x
  normBound := ‖c‖₊ * T.normBound
  lipBound := ‖c‖₊ * T.lipBound
  norm_le x := by
    simpa only [norm_mul, NNReal.coe_mul, coe_nnnorm] using
      mul_le_mul_of_nonneg_left (T.norm_le x) (norm_nonneg c)
  lipschitz := by
    let := D.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mul, coe_nnnorm, mul_assoc] using
      mul_le_mul_of_nonneg_left (T.lipschitz.dist_le_mul x y) (norm_nonneg c)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct Manifold ContDiff

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def evalReal (T : D.Niltest w) (x : σ → ℝ) : ℂ :=
  T.observable (QuotientGroup.mk (D.filtration.realification.polynomialOrbitRealEval w x T.orbit))

theorem evalReal_integer (T : D.Niltest w) (x : σ → ℤ) :
    T.evalReal (fun i => (x i : ℝ)) = T.eval x := by
  unfold evalReal eval
  rw [NilpotentLieFiltration.polynomialOrbitRealEval_integer]

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem exists_controlled_adapted_basis {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ) (N : ℕ),
      Monotone w ∧ IsCentralLieBasis b ∧
      (∀ i, D.filtration.layer i = Submodule.span ℚ (b '' {j | i ≤ w j})) ∧
      (∀ j i, rationalLogHeight (D.basis.repr (b j) i) ≤ p + 1) ∧
      (∀ i j, rationalLogHeight (b.repr (D.basis i) j) ≤ (p + 3) ^ 5) ∧
      (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + 3) ^ 11) ∧
      0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 3) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b D.lattice ∧
      bchSubgroupCoordinates b D.lattice ⊆ denominatorGrid N := by
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hp1 : 0 ≤ p + 1 := by linarith
  have hdp : (Fintype.card (Fin d) : ℝ) ≤ p + 1 := by
    simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith)
  have hlp : (D.grid : ℝ) ≤ Real.exp (p + 1) :=
    hD.2.1.trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨b, w, N, hw, hc, hlayers, hb, hbinv, hbracket, hN, hNp, hin, hout⟩ :=
    D.filtration.exists_adapted_basis_and_grid D.basis (fun i => D.layerBasis i)
      (fun i => (D.layerBasis i).span_eq) D.lattice hH D.grid_pos
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.2 i j k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid hp1 hdp hHp hlp
  have hdr : (finrank ℚ L : ℝ) ≤ p + 1 := by
    simpa only [finrank_eq_card_basis D.basis] using hdp
  have hshift : p + 1 + 2 = p + 3 := by ring
  have hinvBudget : (rationalSolveHeight (finrank ℚ L) H : ℝ) ≤ Real.exp ((p + 3) ^ 5) := by
    simpa only [hshift] using rationalSolveHeight_le_budget (finrank ℚ L) H hp1 hdr hHp
  refine ⟨b, w, N, hw, hc, hlayers, ?_, ?_, ?_, hN, ?_, hin, hout⟩
  · exact fun j i => rationalLogHeight_le_of_height (hb j i) hHp
  · exact fun i j => rationalLogHeight_le_of_height (hbinv i j) hinvBudget
  · intro i j k
    apply (rationalLogHeight_le_iff _ _).mpr
    simpa only [hshift] using hbracket i j k
  · simpa only [hshift] using hNp

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem realificationLieHom_id_apply {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (x : ℝ ⊗[ℚ] L) : realificationLieHom (LieHom.id : L →ₗ⁅ℚ⁆ L) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

namespace RationalFilteredNilmanifold

open Module
open scoped NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (hst : s ≤ t)

noncomputable def raiseStepProjection : (D.raiseStep hst).Space → D.Space :=
  cosetMap (D.raiseStep hst).realLattice D.realLattice
    (NilpotentLieBCHGroup.realificationMap
      (hnil := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L))
    (NilpotentLieBCHGroup.realificationMap_subgroup (LieHom.id : L →ₗ⁅ℚ⁆ L)
      (D.raiseStep hst).lattice D.lattice (D.raiseStep_lattice_back hst))

theorem raiseStepProjection_mk (x : (D.raiseStep hst).RealGroup) :
    D.raiseStepProjection hst (QuotientGroup.mk x) =
      QuotientGroup.mk (NilpotentLieBCHGroup.realificationMap
        (hnil := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L) x) := rfl

section Metric

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem raiseStepProjection_lipschitz :
    let := (D.raiseStep hst).metricSpace
    let := D.metricSpace
    LipschitzWith (coordinateLipschitzBound d d 1) (D.raiseStepProjection hst) := by
  let := realificationQuotientMetricSpace (D.raiseStep hst).basis (D.raiseStep hst).lattice
    (D.raiseStep hst).grid (D.raiseStep hst).grid_pos (D.raiseStep hst).outer_grid
  let := realificationQuotientMetricSpace D.basis D.lattice D.grid D.grid_pos D.outer_grid
  have hentry (k i : Fin d) :
      RationalHeightLE (D.basis.repr ((LieHom.id : L →ₗ⁅ℚ⁆ L) ((D.raiseStep hst).basis i)) k) 1 := by
    change RationalHeightLE (D.basis.repr (D.basis i) k) 1
    rw [Basis.repr_self]
    by_cases h : i = k <;> simp [h, RationalHeightLE]
  have h := NilpotentLieBCHGroup.lipschitz_realificationMap_quotient
    (D.raiseStep hst).basis D.basis (LieHom.id : L →ₗ⁅ℚ⁆ L)
    (D.raiseStep hst).lattice D.lattice (D.raiseStep_lattice_back hst)
    (D.raiseStep hst).grid D.grid (D.raiseStep hst).grid_pos D.grid_pos
    (D.raiseStep hst).outer_grid D.outer_grid 1 hentry
  exact h.weaken (by simp only [Fintype.card_fin, Nat.cast_one, le_refl])

end Metric

noncomputable def raiseStepRealOrbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) :
    (D.raiseStep hst).filtration.realification.PolynomialOrbit w :=
  NilpotentLieFiltration.polynomialOrbitOfLog g.log g.adapted

theorem raiseStepProjection_orbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    D.raiseStepProjection hst (QuotientGroup.mk
      ((D.raiseStep hst).filtration.realification.polynomialOrbitEval w x
        (D.raiseStepRealOrbit hst g))) =
      QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g) := by
  rw [D.raiseStepProjection_mk]
  apply congrArg (QuotientGroup.mk : D.RealGroup → D.Space)
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (LieHom.id : L →ₗ⁅ℚ⁆ L)
    (VectorPolynomial.eval (fun i => (x i : ℚ)) g.log) =
      VectorPolynomial.eval (fun i => (x i : ℚ)) g.log
  exact realificationLieHom_id_apply _

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

def raisedNiltestBudget (p : ℝ) : ℝ := p + (p + 2) ^ 2 + 3

theorem le_raisedNiltestBudget (p : ℝ) : p ≤ raisedNiltestBudget p := by
  unfold raisedNiltestBudget
  nlinarith [sq_nonneg (p + 2)]

namespace RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def raiseStep (T : D.Niltest w) (hst : s ≤ t) : (D.raiseStep hst).Niltest w where
  orbit := D.raiseStepRealOrbit hst T.orbit
  observable := fun z => T.observable (D.raiseStepProjection hst z)
  normBound := T.normBound
  lipBound := T.lipBound * coordinateLipschitzBound d d 1
  norm_le z := T.norm_le _
  lipschitz := by
    let := (D.raiseStep hst).metricSpace
    let := D.metricSpace
    exact T.lipschitz.comp (D.raiseStepProjection_lipschitz hst)

theorem raiseStep_eval (T : D.Niltest w) (hst : s ≤ t) (x : σ → ℤ) :
    (T.raiseStep hst).eval x = T.eval x := by
  change T.observable (D.raiseStepProjection hst (QuotientGroup.mk
    ((D.raiseStep hst).filtration.realification.polynomialOrbitEval w x
      (D.raiseStepRealOrbit hst T.orbit)))) = T.eval x
  rw [D.raiseStepProjection_orbit]
  rfl

theorem raiseStep_unit_interval (T : D.Niltest w) (hst : s ≤ t) (hT : T.UnitIntervalValued) :
    (T.raiseStep hst).UnitIntervalValued := fun z => hT (D.raiseStepProjection hst z)

theorem raiseStep_complexity (T : D.Niltest w) (hst : s ≤ t) {p : ℝ}
    (hp : 0 ≤ p) (hT : T.ComplexityLE p) :
    (T.raiseStep hst).ComplexityLE (raisedNiltestBudget p) := by
  refine ⟨GeometryComplexityLE.mono (D.raiseStep hst)
    (D.raiseStep_geometry hst hT.1) (le_raisedNiltestBudget p), ?_⟩
  have hraw := T.observable_budget hT
  have hn : (T.normBound : ℝ) ≤ Real.exp p := by linarith [T.lipBound.coe_nonneg]
  have hl : (T.lipBound : ℝ) ≤ Real.exp p := by linarith [T.normBound.coe_nonneg]
  have hK := coordinateLipschitzBound_le_exp d d 1 hp hT.1.1 hT.1.1
    (by simpa using Real.one_le_exp_iff.mpr hp)
  have hn' : (T.normBound : ℝ) ≤ Real.exp (p + (p + 2) ^ 2) :=
    hn.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (p + 2)]))
  have hl' : (T.lipBound : ℝ) * (coordinateLipschitzBound d d 1 : ℝ) ≤
      Real.exp (p + (p + 2) ^ 2) := by
    rw [Real.exp_add]
    exact mul_le_mul hl hK (by positivity) (Real.exp_nonneg _)
  have hone : 1 ≤ Real.exp (p + (p + 2) ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hfour : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hsum : 2 + (T.normBound : ℝ) +
      (T.lipBound : ℝ) * (coordinateLipschitzBound d d 1 : ℝ) ≤
        Real.exp (raisedNiltestBudget p) := by
    calc
      _ ≤ 4 * Real.exp (p + (p + 2) ^ 2) := by linarith
      _ ≤ Real.exp 3 * Real.exp (p + (p + 2) ^ 2) :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold raisedNiltestBudget; ring
  change Real.log (2 + (T.normBound : ℝ) +
    (T.lipBound : ℝ) * (coordinateLipschitzBound d d 1 : ℝ)) ≤ raisedNiltestBudget p
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hsum

end RationalFilteredNilmanifold.Niltest
end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

inductive PositiveCyclicNiltest.{u} (degree N : ℕ) [NeZero N] (p : ℝ)
    (f : ZMod N → ℝ) : Prop where
  | of_test {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s dim : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s dim) (hdegree : s ≤ degree)
      (T : D.Niltest (fun _ : Unit => 1)) (hpositive : T.UnitIntervalValued)
      (hcomplexity : T.ComplexityLE p)
      (heval : ∀ x, f x = (T.evalCyclic N (fun _ => x)).re) :
      PositiveCyclicNiltest degree N p f

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup

noncomputable def withLattice {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (Λ : Subgroup D.filtration.Group)
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N) :
    RationalFilteredNilmanifold L s d :=
  { D with lattice := Λ, grid := N, grid_pos := hN, inner_grid := hin, outer_grid := hout }

theorem withLattice_geometry {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (Λ : Subgroup D.filtration.Group)
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)
    {p q : ℝ} (hD : D.GeometryComplexityLE p) (hpq : p ≤ q) (hNb : (N : ℝ) ≤ Real.exp q) :
    (D.withLattice Λ N hN hin hout).GeometryComplexityLE q :=
  ⟨hD.1.trans hpq, hNb, fun i j k => (hD.2.2.1 i j k).trans hpq,
    fun i j k => (hD.2.2.2 i j k).trans hpq⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D E : RationalFilteredNilmanifold L s d)

noncomputable def sublatticeProjection (h : E.lattice ≤ D.lattice) : E.Space → D.Space :=
  cosetMap E.realLattice D.realLattice (MonoidHom.id _) (Subgroup.map_mono h)

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem sublatticeProjection_lipschitz (h : E.lattice ≤ D.lattice) (hb : E.basis = D.basis) :
    letI := E.metricSpace
    letI := D.metricSpace
    LipschitzWith 1 (sublatticeProjection D E h) := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hLip : LipschitzWith 1 (MonoidHom.id D.RealGroup) := LipschitzWith.id
  have hc := lipschitz_cosetMap E.realLattice D.realLattice E.realLattice_closed_discrete.1
    D.realLattice_closed_discrete.1 (MonoidHom.id _) (Subgroup.map_mono h) hLip
  change @LipschitzWith E.Space D.Space
    (quotientMetricSpace (E.basis.baseChange ℝ) E.realLattice
      E.realLattice_closed_discrete.1).toEMetricSpace.toPseudoEMetricSpace
    (quotientMetricSpace (D.basis.baseChange ℝ) D.realLattice
      D.realLattice_closed_discrete.1).toEMetricSpace.toPseudoEMetricSpace
    1 (sublatticeProjection D E h)
  rw [hb]
  exact hc

theorem sublattice_pullback_lipschitz (h : E.lattice ≤ D.lattice) (hb : E.basis = D.basis)
    (u : D.Space → ℂ) {K : ℝ≥0} (hu : letI := D.metricSpace; LipschitzWith K u) :
    letI := E.metricSpace
    LipschitzWith K (u ∘ sublatticeProjection D E h) := by
  let := E.metricSpace
  let := D.metricSpace
  simpa only [mul_one] using hu.comp (sublatticeProjection_lipschitz D E h hb)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

structure AdaptedModelData (D : RationalFilteredNilmanifold L s d) where
  basis : Basis (Fin (finrank ℚ L)) ℚ L
  weight : Fin (finrank ℚ L) → ℕ
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (basis '' {i | j ≤ weight i})
  grid : ℕ
  grid_pos : 0 < grid
  inner : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates basis D.lattice
  outer : bchSubgroupCoordinates basis D.lattice ⊆ denominatorGrid grid

namespace AdaptedModelData

variable {D : RationalFilteredNilmanifold L s d}

noncomputable def model (F : D.AdaptedModelData) : RationalFilteredNilmanifold L s (finrank ℚ L) :=
  D.filtration.ofAdaptedBasis F.basis F.weight F.layers D.lattice F.grid F.grid_pos F.inner F.outer

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem original_dist_le (F : D.AdaptedModelData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H) (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      coordinateLipschitzBound d (finrank ℚ L) H * @dist F.model.Space F.model.metricSpace.toDist x y := by
  have hreal (j i) : |(D.basis.baseChange ℝ).repr ((F.basis.baseChange ℝ) i) j| ≤ (H : ℝ≥0) := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simpa only [Rat.smul_def, mul_one, NNReal.coe_natCast] using (hH i j).abs_real_le
  have h := NilpotentLieBCHGroup.basisQuotientDist_change_le
    (F.basis.baseChange ℝ) (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 H hreal x y
  simp only [Fintype.card_fin] at h
  convert h using 1 <;> rfl

end AdaptedModelData

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.AdaptedModelData

open Module
open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} (F : D.AdaptedModelData) (H : ℕ)
  (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H) {w : σ → ℕ}

noncomputable def rebaseNiltest (T : D.Niltest w) : F.model.Niltest w where
  orbit := T.orbit
  observable := T.observable
  normBound := T.normBound
  lipBound := T.lipBound * coordinateLipschitzBound d (finrank ℚ L) H
  norm_le := T.norm_le
  lipschitz := by
    let := F.model.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hT : dist (T.observable x) (T.observable y) ≤
        (T.lipBound : ℝ) * @dist D.Space D.metricSpace.toDist x y := by
      let := D.metricSpace
      exact T.lipschitz.dist_le_mul x y
    calc
      dist (T.observable x) (T.observable y) ≤
          (T.lipBound : ℝ) * @dist D.Space D.metricSpace.toDist x y := hT
      _ ≤ (T.lipBound : ℝ) *
          (coordinateLipschitzBound d (finrank ℚ L) H * dist x y) :=
        mul_le_mul_of_nonneg_left (F.original_dist_le H hH x y) T.lipBound.coe_nonneg
      _ = ↑(T.lipBound * coordinateLipschitzBound d (finrank ℚ L) H) * dist x y := by
        rw [NNReal.coe_mul]
        ring

theorem rebaseNiltest_complexity (T : D.Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hT : T.ComplexityLE p) (hF : F.model.GeometryComplexityLE p) (hHp : (H : ℝ) ≤ Real.exp p) :
    (F.rebaseNiltest H hH T).ComplexityLE (p + (p + 2) ^ 2) := by
  have hK : (coordinateLipschitzBound d (finrank ℚ L) H : ℝ) ≤ Real.exp ((p + 2) ^ 2) :=
    coordinateLipschitzBound_le_exp d (finrank ℚ L) H hp hT.1.1 hF.1 hHp
  have h1 : 1 ≤ Real.exp ((p + 2) ^ 2) := Real.one_le_exp_iff.mpr (sq_nonneg _)
  refine ⟨hF.mono F.model (le_add_of_nonneg_right (sq_nonneg _)), ?_⟩
  change Real.log (2 + (T.normBound : ℝ) +
    (T.lipBound : ℝ) * coordinateLipschitzBound d (finrank ℚ L) H) ≤ p + (p + 2) ^ 2
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    2 + (T.normBound : ℝ) + (T.lipBound : ℝ) * coordinateLipschitzBound d (finrank ℚ L) H ≤
        (2 + (T.normBound : ℝ)) * Real.exp ((p + 2) ^ 2) +
          (T.lipBound : ℝ) * Real.exp ((p + 2) ^ 2) :=
      add_le_add (le_mul_of_one_le_right (by positivity) h1)
        (mul_le_mul_of_nonneg_left hK T.lipBound.coe_nonneg)
    _ = (2 + (T.normBound : ℝ) + (T.lipBound : ℝ)) * Real.exp ((p + 2) ^ 2) := by ring
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ 2) :=
      mul_le_mul_of_nonneg_right (Niltest.observable_budget hT) (Real.exp_pos _).le
    _ = Real.exp (p + (p + 2) ^ 2) := (Real.exp_add _ _).symm

end Erdos3.RationalFilteredNilmanifold.AdaptedModelData

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem NilpotentLieFiltration.adapted_basis_weight_bounds
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
    (hlayers : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ w i})) (i : Fin d) :
    1 ≤ w i ∧ w i ≤ s := by
  constructor
  · have h : b i ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
    rw [hlayers] at h
    exact b.self_mem_span_image.mp h
  · by_contra h
    have hi : s + 1 ≤ w i := by omega
    have hmem : b i ∈ F.layer (s + 1) := by
      rw [hlayers]
      exact b.self_mem_span_image.mpr hi
    rw [F.terminal, Submodule.mem_bot] at hmem
    exact b.ne_zero i hmem

namespace RationalFilteredNilmanifold

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

theorem exists_central_adapted_model_data (D : RationalFilteredNilmanifold L s d)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ F : D.AdaptedModelData, Monotone F.weight ∧ IsCentralLieBasis F.basis ∧
      (∀ i, 1 ≤ F.weight i ∧ F.weight i ≤ s) ∧
      F.model.GeometryComplexityLE ((p + 3) ^ 11) ∧
      ∀ i j, rationalLogHeight (D.basis.repr (F.basis i) j) ≤ p + 1 := by
  obtain ⟨b, w, N, hw, hc, hlayers, hb, _, hbracket, hN, hNp, hin, hout⟩ :=
    D.exists_controlled_adapted_basis hp hD
  let F : D.AdaptedModelData := ⟨b, w, hlayers, N, hN, hin, hout⟩
  have hbase : 1 ≤ p + 3 := by linarith
  have hpq : p ≤ (p + 3) ^ 11 := by
    calc
      p ≤ p + 3 := by linarith
      _ ≤ (p + 3) ^ 11 := by
        simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 11)
  have hdim : (finrank ℚ L : ℝ) ≤ (p + 3) ^ 11 := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using hD.1.trans hpq
  refine ⟨F, hw, hc, D.filtration.adapted_basis_weight_bounds b w hlayers, ?_, hb⟩
  exact D.filtration.ofAdaptedBasis_geometry b w hlayers D.lattice N hN hin hout
    (by positivity) hdim
    (hNp.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (by decide : 9 ≤ 11)))) hbracket

theorem exists_controlled_central_rebase :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      ∃ (F : D.AdaptedModelData) (H : ℕ)
        (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H),
        Monotone F.weight ∧ IsCentralLieBasis F.basis ∧
        (∀ i, 1 ≤ F.weight i ∧ F.weight i ≤ s) ∧
        p ≤ (p + 2) ^ C ∧ F.model.GeometryComplexityLE ((p + 2) ^ C) ∧
        ∀ {σ : Type*} {w : σ → ℕ} (T : D.Niltest w), T.ComplexityLE p →
          (F.rebaseNiltest H hH T).ComplexityLE ((p + 2) ^ C) := by
  let R : Polynomial ℕ := (Polynomial.X + 3) ^ 11 + Polynomial.X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget (R + (R + 2) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro L _ _ s d _ _ _ _ D p hp hD
  obtain ⟨F, hw, hc, hweights, hF, hb⟩ := D.exists_central_adapted_model_data hp hD
  let H := ⌈Real.exp (p + 1)⌉₊
  have hH (i j) : RationalHeightLE (D.basis.repr (F.basis i) j) H :=
    rationalHeightLE_ceil_exp (hb i j)
  let r := (p + 3) ^ 11 + p + 2
  have hpow : 0 ≤ (p + 3) ^ 11 := by positivity
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hfr : (p + 3) ^ 11 ≤ r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hp.trans hpr
  have hHbound : (H : ℝ) ≤ Real.exp r :=
    (ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)).trans
      (Real.exp_le_exp.mpr (by dsimp [r]; linarith))
  have hbud : r + (r + 2) ^ 2 ≤ (p + 2) ^ C := by
    simpa [R, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + 2) ^ C := (le_add_of_nonneg_right (sq_nonneg _)).trans hbud
  have hgeom : F.model.GeometryComplexityLE r := hF.mono F.model hfr
  refine ⟨F, H, hH, hw, hc, hweights, hpr.trans hrC, hgeom.mono F.model hrC, ?_⟩
  intro σ w T hT
  exact (F.rebaseNiltest_complexity H hH T hr (hT.mono hpr) hgeom hHbound).mono hbud

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem exists_openPartialHomeomorph_of_metric_bounds
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Nonempty X]
    (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f) (U : Set X) (hU : IsOpen U) (K : ℝ≥0)
    (hupper : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ K * dist x y)
    (hlower : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ K * dist (f x) (f y)) :
    ∃ e : OpenPartialHomeomorph X Y, (∀ x, e x = f x) ∧ e.source = U ∧ e.target = f '' U ∧
      LipschitzOnWith K e e.source ∧ LipschitzOnWith K e.symm e.target := by
  have hinj : Set.InjOn f U := by
    intro x hx y hy hxy
    apply dist_eq_zero.mp
    exact le_antisymm (by simpa only [hxy, dist_self, mul_zero] using hlower x hx y hy) dist_nonneg
  let e := OpenPartialHomeomorph.ofContinuousOpen (hinj.toPartialEquiv f U) hf.continuousOn ho hU
  refine ⟨e, fun _ => rfl, rfl, rfl, ?_, ?_⟩
  · exact LipschitzOnWith.of_dist_le_mul hupper
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hlower (e.symm x) (e.map_target hx) (e.symm y) (e.map_target hy)
    change dist (e.symm x) (e.symm y) ≤ K * dist (e (e.symm x)) (e (e.symm y)) at h
    simpa only [e.right_inv hx, e.right_inv hy] using h

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal

theorem exists_realification_quotient_chart_metric_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ)
      (hl : 0 < l) (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := realificationQuotientMetricSpace e Γ l hl houter
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
          ∀ z : G,
            (∀ i, |(e.baseChange ℝ).repr z.coord i| ≤ Real.exp ((p + 2) ^ a)) →
            ∀ v w : ι → ℝ, (∀ i, |v i| ≤ r) → (∀ i, |w i| ≤ r) →
              let q := fun u => (QuotientGroup.mk
                (z * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm u) : G ⧸ ΓR)
              dist (q v) (q w) ≤ K * dist v w ∧ dist v w ≤ K * dist (q v) (q w) := by
  obtain ⟨D, hD, hchart⟩ := NilpotentLieBCHGroup.exists_uniform_quotient_chart_metric_exp_bound s a
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl houter hc hp hd hH hlp
  exact hchart (e.baseChange ℝ) (lieStructureConstants e) H p
    (realification_lowerCentralSeries_eq_bot hnil) (Γ.map NilpotentLieBCHGroup.realificationHom)
    (NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl houter).1 l hl
    (NilpotentLieBCHGroup.realification_subgroup_grid e Γ l houter)
    (fun i j k => (realLieBasis_structure e i j k).symm) hc hp hd hH hlp

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal

theorem exists_realification_bilipschitz_charts_exp_bound (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ)
      (hl : 0 < l) (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := realificationQuotientMetricSpace e Γ l hl houter
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
          ∀ z : G, (∀ i, |(e.baseChange ℝ).repr z.coord i| ≤ Real.exp ((p + 2) ^ a)) →
            ∃ φ : OpenPartialHomeomorph (ι → ℝ) (G ⧸ ΓR),
              (∀ v, φ v = (QuotientGroup.mk
                (z * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) : G ⧸ ΓR)) ∧
              φ.source = {v | ∀ i, |v i| < r} ∧
              LipschitzOnWith K φ φ.source ∧ LipschitzOnWith K φ.symm φ.target := by
  obtain ⟨D, hD, hmetric⟩ := exists_realification_quotient_chart_metric_exp_bound s a
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl houter hc hp hd hH hlp
  let := realificationQuotientMetricSpace e Γ l hl houter
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (e.baseChange ℝ).finiteDimensional_of_finite
  obtain ⟨r, hr, hr1, hrp, K, hK, hcharts⟩ := hmetric e hnil Γ l H p hl houter hc hp hd hH hlp
  refine ⟨r, hr, hr1, hrp, K, hK, ?_⟩
  intro z hz
  let q := fun v : ι → ℝ => (QuotientGroup.mk
    (z * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) :
      _ ⧸ Γ.map NilpotentLieBCHGroup.realificationHom)
  have hq : Continuous q := QuotientGroup.continuous_mk.comp
    (continuous_const.mul (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm.continuous)
  have hqo : IsOpenMap q := QuotientGroup.isOpenMap_coe.comp
    ((Homeomorph.mulLeft z).isOpenMap.comp (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm.isOpenMap)
  have hU : IsOpen {v : ι → ℝ | ∀ i, |v i| < r} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i).abs continuous_const)
  obtain ⟨φ, hφ, hsource, _, hLip, hInv⟩ := exists_openPartialHomeomorph_of_metric_bounds q hq hqo
    {v : ι → ℝ | ∀ i, |v i| < r} hU K
    (fun v hv w hw => (hcharts z hz v w (fun i => (hv i).le) (fun i => (hw i).le)).1)
    (fun v hv w hw => (hcharts z hz v w (fun i => (hv i).le) (fun i => (hw i).le)).2)
  exact ⟨φ, hφ, hsource, hLip, hInv⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal

theorem exists_realification_finite_bilipschitz_atlas_exp_bound (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ)
      (hl : 0 < l) (_hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := realificationQuotientMetricSpace e Γ l hl houter
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 / r ≤ Real.exp ((p + D) ^ D) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ centers : Fin n → G, ∃ φ : Fin n → OpenPartialHomeomorph (ι → ℝ) (G ⧸ ΓR),
          (∀ j i, |(e.baseChange ℝ).repr (centers j).coord i| ≤ Real.exp ((p + D) ^ D)) ∧
          (∀ j v, φ j v = (QuotientGroup.mk
            (centers j * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) : G ⧸ ΓR)) ∧
          (∀ j, (φ j).source = {v | ∀ i, |v i| < r}) ∧
          (∀ j, LipschitzOnWith K (φ j) (φ j).source) ∧
          (∀ j, LipschitzOnWith K (φ j).symm (φ j).target) ∧
          (∀ x : G ⧸ ΓR, ∃ j, ∃ u : ι → ℝ, (∀ i, |u i| ≤ r / 2) ∧ φ j u = x) := by
  obtain ⟨C₀, hC₀, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨C₁, hC₁, hcharts⟩ := exists_realification_bilipschitz_charts_exp_bound s C₀
  let Cᵣ := C₀ + C₁ + 2
  have hCᵣ : 2 ≤ Cᵣ := by dsimp [Cᵣ]; omega
  obtain ⟨C₂, hC₂, hcount⟩ := exists_bch_flexible_cover_exp_bound s C₀ Cᵣ hC₀ hCᵣ
  let D := Cᵣ + C₂ + 2
  have hD : 2 ≤ D := by dsimp [D]; omega
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl hinner houter hc hp hd hH hlp
  let := realificationQuotientMetricSpace e Γ l hl houter
  have hpq : 0 ≤ p + C₀ := by positivity
  have hdq : (Fintype.card ι : ℝ) ≤ p + C₀ := hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) C₀])
  have hep : Real.exp p ≤ Real.exp (p + C₀) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) C₀])
  obtain ⟨r, hr, hr1, hrp, K, hKp, hcharts⟩ :=
    hcharts e hnil Γ l H (p + C₀) hl houter hc hpq hdq (hH.trans hep) (hlp.trans hep)
  have hshift : Real.exp (((p + C₀) + C₁) ^ C₁) ≤ Real.exp ((p + Cᵣ) ^ Cᵣ) :=
    Real.exp_le_exp.mpr (shifted_center_power_bound C₀ C₁ hp)
  have hrC := hrp.trans hshift
  have hKC := hKp.trans hshift
  have hRD := Real.exp_le_exp.mpr (shifted_power_self_mono (C := Cᵣ) (D := D)
    hp (by omega) (by dsimp [D]; omega))
  let B := Real.exp ((p + C₀) ^ C₀)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hBD : B ≤ Real.exp ((p + D) ^ D) := Real.exp_le_exp.mpr
    (shifted_power_self_mono (C := C₀) (D := D) hp (by omega) (by dsimp [D, Cᵣ]; omega))
  have hBZ : B ≤ Real.exp (((p + C₀) + 2) ^ C₀) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) C₀)
  obtain ⟨centers, hcenters, hcover⟩ := NilpotentLieBCHGroup.finite_quotient_coordinate_cover
    (e.baseChange ℝ) (lieStructureConstants e) (fun i j k => (realLieBasis_structure e i j k).symm) hc
    (Γ.map NilpotentLieBCHGroup.realificationHom) B hB
    (hrep e hnil Γ l H p hl hinner hc hp hd hH hlp) r hr
  choose φ hφ hsource hLip hInv using fun j => hcharts (centers j) (fun i => (hcenters j i).trans hBZ)
  have hn := (hcount (Fintype.card ι) H p r hp hd hH hr hrC).trans
    (Real.exp_le_exp.mpr (shifted_power_self_mono (C := C₂) (D := D)
      hp (by omega) (by dsimp [D]; omega)))
  refine ⟨r, hr, hr1, hrC.trans hRD, K, hKC.trans hRD, _, by positivity, hn,
    centers, φ, fun j i => (hcenters j i).trans hBD, hφ, hsource, hLip, hInv, ?_⟩
  intro x
  obtain ⟨j, u, hu, heq⟩ := hcover x
  exact ⟨j, u, hu, (hφ j u).trans heq⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct NNReal Manifold ContDiff

theorem exists_realification_smooth_partition_exp_bound (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ)
      (hl : 0 < l) (_hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
      (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      letI := realificationQuotientMetricSpace e Γ l hl houter
      letI := realificationQuotientChartedSpace e Γ l hl houter hc
      let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
      let ΓR : Subgroup G := Γ.map NilpotentLieBCHGroup.realificationHom
      ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ 1 / (r : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
        ∃ centers : Fin n → G, ∃ φ : Fin n → OpenPartialHomeomorph (ι → ℝ) (G ⧸ ΓR),
          (∀ j i, |(e.baseChange ℝ).repr (centers j).coord i| ≤ Real.exp ((p + D) ^ D)) ∧
          (∀ j v, φ j v = (QuotientGroup.mk
            (centers j * (NilpotentLieBCHGroup.basisHomeomorph (e.baseChange ℝ)).symm v) : G ⧸ ΓR)) ∧
          (∀ j, (φ j).source = {v | ∀ i, |v i| < (r : ℝ)}) ∧
          (∀ j, (φ j).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) ∞ (G ⧸ ΓR)) ∧
          ∃ P : ℝ≥0, (P : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
          ∃ f : Fin n → (G ⧸ ΓR) → ℝ,
            (∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) ∧ (∀ x, ∑ j, f j x = 1) ∧
            (∀ j, HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (φ j).target) ∧
            (∀ j, ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞ (f j)) ∧
            (∀ j, LipschitzWith P (f j)) ∧
            (∀ j, tsupport (f j) ⊆ φ j '' Metric.closedBall 0 (3 * (r : ℝ) / 4)) ∧
            ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + D) ^ D) ∧
              ∀ j, LipschitzOnWith K (φ j) (φ j).source := by
  obtain ⟨D₀, hD₀, hatlas⟩ := exists_realification_finite_bilipschitz_atlas_exp_bound s
  obtain ⟨D₁, hD₁, hleft⟩ := NilpotentLieBCHGroup.exists_uniform_left_lipschitz_exp_bound s D₀
  obtain ⟨D₂, hD₂, hinverse⟩ := exists_bchInverseBoxConstant_exp_bound s 0
  obtain ⟨A, _, hcutoff⟩ := exists_smooth_box_cutoffs
  obtain ⟨N, hN⟩ := exists_nat_ge (A : ℝ)
  let T := D₀ + D₁ + D₂ + N + 5
  let D := T + 21
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hD : 2 ≤ D := by dsimp [D]; omega
  refine ⟨D, hD, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl hinner houter hc hp hd hH hlp
  let := realificationQuotientMetricSpace e Γ l hl houter
  let := realificationQuotientChartedSpace e Γ l hl houter hc
  let := NilpotentLieBCHGroup.basisChartedSpace
    (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  let := NilpotentLieBCHGroup.rightMetricSpace
    (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  obtain ⟨r, hr, hr1, hri, K, hK, n, hn, hnb, centers, φ,
    hcenters, hφ, hsource, hForward, hInv, hcover⟩ :=
    hatlas e hnil Γ l H p hl hinner houter hc hp hd hH hlp
  let rN : ℝ≥0 := ⟨r, hr.le⟩
  have hstructure := fun i j k => (realLieBasis_structure e i j k).symm
  have hpq : 0 ≤ p + D₀ := by positivity
  have hdq : (Fintype.card ι : ℝ) ≤ p + D₀ := hd.trans (by linarith [Nat.cast_nonneg (α := ℝ) D₀])
  have hHq : (H : ℝ) ≤ Real.exp (p + D₀) :=
    hH.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) D₀]))
  obtain ⟨C, hC, hCb, hleft⟩ := hleft (e.baseChange ℝ) (lieStructureConstants e) H (p + D₀)
    (realification_lowerCentralSeries_eq_bot hnil) hstructure hpq hdq hHq hc
  have hcenterInv (j) : LipschitzWith C (fun x => (centers j)⁻¹ * x) := by
    apply hleft
    intro i
    have hi := (hcenters j i).trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by positivity) (show p + D₀ ≤ (p + D₀) + 2 by linarith) D₀))
    simpa only [NilpotentLieBCHGroup.coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hi
  have hclosed := (NilpotentLieBCHGroup.realification_subgroup_closed_discrete e Γ l hl houter).1
  obtain ⟨ψ, hsmooth, _, hrange, hone, hzero, hLip⟩ := hcutoff (ι := ι) rN hr
  obtain ⟨f, hfrange, hfsum, hfsupport, hfsmooth, hfLip, hfInner⟩ :=
    NilpotentLieBCHGroup.exists_smooth_quotient_chart_partition (e.baseChange ℝ) (lieStructureConstants e)
      hstructure hc (Γ.map NilpotentLieBCHGroup.realificationHom) hclosed C hC centers hcenterInv
      rN hr hr1 φ K hφ hsource hInv hcover ψ (Fintype.card ι * A / rN) hsmooth hrange hone hzero hLip
  have hmono (B : ℕ) (hB : 2 ≤ B) (hBT : B ≤ T) :
      Real.exp ((p + B) ^ B) ≤ Real.exp ((p + T) ^ T) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hp (by omega) hBT)
  have hDT : D₀ ≤ T := by dsimp [T]; omega
  have h0T := hmono D₀ hD₀ hDT
  have hshift := shifted_center_power_bound D₀ D₁ hp
  have hCT : (C : ℝ) ≤ Real.exp ((p + T) ^ T) :=
    (hCb.trans (Real.exp_le_exp.mpr hshift)).trans
      (hmono (D₀ + D₁ + 2) (by omega) (by dsimp [T]; omega))
  have hBunit : ((1 : ℝ≥0) : ℝ) ≤ Real.exp ((p + 2) ^ 0) := by
    simpa only [NNReal.coe_one, pow_zero] using Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hBT : (bchLogMetricConstant s (Fintype.card ι) H 1 : ℝ) ≤ Real.exp ((p + T) ^ T) :=
    (NNReal.coe_le_coe.mpr (bchLogMetricConstant_le_inverseBoxConstant _ _ _)).trans
      ((hinverse _ H 1 p hp hd hH hBunit).trans (hmono D₂ hD₂ (by dsimp [T]; omega)))
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hbase : p + T ≤ (p + T) ^ T := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + T) (by omega : 1 ≤ T)
  have hdT : (Fintype.card ι : ℝ) ≤ Real.exp ((p + T) ^ T) := by
    linarith [Real.add_one_le_exp ((p + T) ^ T)]
  have hAT : (A : ℝ) ≤ Real.exp ((p + T) ^ T) := by
    have hNT : (N : ℝ) ≤ T := by exact_mod_cast (show N ≤ T by dsimp [T]; omega)
    linarith [Real.add_one_le_exp ((p + T) ^ T)]
  let P : ℝ≥0 := (n + 1) * ((Fintype.card ι * A / rN) * K +
    1 / (rN / (4 * (C * bchLogMetricConstant s (Fintype.card ι) H 1 ^ 2))))
  have hP : (P : ℝ) ≤ Real.exp ((p + D) ^ D) :=
    smooth_partition_power_budget T n (Fintype.card ι) hT A K C _ rN hp
      (hnb.trans h0T) hdT hAT (hK.trans h0T) hCT hBT (hri.trans h0T)
  have h0D : Real.exp ((p + D₀) ^ D₀) ≤ Real.exp ((p + D) ^ D) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hp (by omega) (by dsimp [D]; omega))
  refine ⟨rN, hr, hr1, hri.trans h0D, n, hn, hnb.trans h0D, centers, φ,
    fun j i => (hcenters j i).trans h0D, hφ, hsource, ?_, P, hP, f,
    hfrange, hfsum, hfsupport, ?_, ?_, hfInner, K, hK.trans h0D, hForward⟩
  · exact fun j => realification_quotient_chart_mem_maximalAtlas e Γ l hl houter hc
      (centers j) (φ j) (hφ j) ∞
  · exact fun j => (contMDiff_realification_quotient_iff e Γ l hl houter hc ∞ (f j)).mpr (hfsmooth j)
  · simpa only [Fintype.card_fin] using hfLip

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct NNReal

theorem exists_native_chart_partition (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      letI := D.metricSpace
      ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ 1 / (r : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        ∃ centers : Fin n → D.RealGroup,
        ∃ phi : Fin n → OpenPartialHomeomorph (Fin d → ℝ) D.Space,
          (∀ j i, |(D.basis.baseChange ℝ).repr (centers j).coord i| ≤ Real.exp ((p + 2) ^ C)) ∧
          (∀ j v, phi j v = QuotientGroup.mk
            (centers j * (NilpotentLieBCHGroup.basisHomeomorph (D.basis.baseChange ℝ)).symm v)) ∧
          (∀ j, (phi j).source = {v | ∀ i, |v i| < (r : ℝ)}) ∧
          ∃ P : ℝ≥0, (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
          ∃ f : Fin n → D.Space → ℝ,
            (∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) ∧ (∀ x, ∑ j, f j x = 1) ∧
            (∀ j, HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (phi j).target) ∧
            (∀ j, LipschitzWith P (f j)) ∧
            (∀ j, tsupport (f j) ⊆ phi j '' Metric.closedBall 0 (3 * (r : ℝ) / 4)) ∧
            ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
              ∀ j, LipschitzOnWith K (phi j) (phi j).source := by
  obtain ⟨A, _, hpartition⟩ := exists_realification_smooth_partition_exp_bound s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    ((Polynomial.X + 1 + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D p hp hD
  let := D.metricSpace
  let H := ⌈Real.exp p⌉₊
  have hc (i j k) : RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  obtain ⟨r, hr, hr1, hri, n, hn, hnb, centers, phi, hcenters, hphi, hsource, _,
    P, hP, f, hfrange, hfsum, hfsupport, _, hfLip, hfInner, K, hK, hForward⟩ :=
    hpartition D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid H (p + 1)
      D.grid_pos D.inner_grid D.outer_grid hc (by linarith)
      (by simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith))
      (ceil_exp_le_exp_add_one hp)
      (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
  have hb : (p + 1 + A) ^ A ≤ (p + 2) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  have heb := Real.exp_le_exp.mpr hb
  exact ⟨r, hr, hr1, hri.trans heb, n, hn, hnb.trans heb, centers, phi,
    fun j i => (hcenters j i).trans heb, hphi, hsource, P, hP.trans heb,
    f, hfrange, hfsum, hfsupport, hfLip, hfInner, K, hK.trans heb, hForward⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  (T : D.Niltest w) (Λ : Subgroup D.filtration.Group) (m : ℕ) (hm : 0 < m)
  (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis Λ)
  (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid m) (hΛ : Λ ≤ D.lattice)

noncomputable def onSublattice : (D.withLattice Λ m hm hin hout).Niltest w where
  orbit := T.orbit
  observable := T.observable ∘ sublatticeProjection D (D.withLattice Λ m hm hin hout) hΛ
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le _ := T.norm_le _
  lipschitz := sublattice_pullback_lipschitz D (D.withLattice Λ m hm hin hout) hΛ rfl
    T.observable T.lipschitz

theorem onSublattice_complexity {p : ℝ} (hT : T.ComplexityLE p)
    (hD : (D.withLattice Λ m hm hin hout).GeometryComplexityLE p) :
    (T.onSublattice Λ m hm hin hout hΛ).ComplexityLE p := ⟨hD, hT.2⟩

theorem onSublattice_unit_interval (hT : T.UnitIntervalValued) :
    (T.onSublattice Λ m hm hin hout hΛ).UnitIntervalValued := fun _ => hT _

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct

theorem exists_integral_central_niltest_lift (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w) {p : ℝ},
      0 ≤ p → T.ComplexityLE p → T.UnitIntervalValued →
      ∃ (E : RationalFilteredNilmanifold L s (finrank ℚ L)) (omega : Fin (finrank ℚ L) → ℕ),
        E.filtration = D.filtration ∧ Monotone omega ∧ IsCentralLieBasis E.basis ∧
        (∀ i, 1 ≤ omega i ∧ omega i ≤ s) ∧
        (∀ k, E.filtration.layer k = Submodule.span ℚ (E.basis '' {i | k ≤ omega i})) ∧
        4 ≤ E.grid ∧ E.lattice ≤ D.lattice ∧ (E.lattice.subgroupOf D.lattice).FiniteIndex ∧
        bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
        (∀ g ∈ E.lattice, ∃! z : Fin (finrank ℚ L) → ℤ,
          integralOrderedBasisProduct E.basis E.filtration.lowerCentralSeries_eq_bot E.grid z = g) ∧
        ∃ U : E.Niltest w, U.UnitIntervalValued ∧ U.ComplexityLE ((p + 2) ^ C) ∧
          ∀ x : σ → ℤ, U.eval x = T.eval x := by
  obtain ⟨A, _, hrebase⟩ := exists_controlled_central_rebase
  obtain ⟨B, _, hcover⟩ := exists_controlled_integral_coordinates s
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ A + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_fixed_power_budget
    (Q + (Q + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ _ D w T p hp hT hpositive
  obtain ⟨F, H, hH, hmono, hcentral, hweights, hpA, hF, htests⟩ := hrebase D hp hT.1
  let U₀ := F.rebaseNiltest H hH T
  have hU₀ : U₀.ComplexityLE ((p + 2) ^ A) := htests T hT
  let q₀ : ℝ := (p + 2) ^ A
  let q : ℝ := q₀ + 4
  let Hc := ⌈Real.exp q₀⌉₊
  have hq₀ : 0 ≤ q₀ := by dsimp [q₀]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₀q : q₀ ≤ q := by dsimp [q]; linarith
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlp : ((4 * F.grid : ℕ) : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 4 * Real.exp q₀ := mul_le_mul_of_nonneg_left hF.2.1 (by norm_num)
      _ ≤ Real.exp 4 * Real.exp q₀ := mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
      _ = Real.exp q := by rw [← Real.exp_add]; congr 1; dsimp [q]; ring
  have hHcp : (Hc : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one hq₀).trans (Real.exp_le_exp.mpr (by dsimp [q]; linarith))
  have hdivgrid : F.grid ∣ 4 * F.grid := dvd_mul_left _ _
  have hinner : scaledIntegerGrid (4 * F.grid) ⊆ bchSubgroupCoordinates F.basis D.lattice :=
    (scaledIntegerGrid_subset_of_dvd hdivgrid).trans F.inner
  have houter : bchSubgroupCoordinates F.basis D.lattice ⊆ denominatorGrid (4 * F.grid) :=
    F.outer.trans (denominatorGrid_subset_of_dvd hdivgrid)
  obtain ⟨m, Λ, hm, hdiv, hmb, hΛ, hfinite, hcoords, hordered⟩ :=
    hcover F.basis hcentral D.filtration.lowerCentralSeries_eq_bot D.lattice
      (4 * F.grid) Hc q (Nat.mul_pos (by decide) F.grid_pos)
      (fun i j k => rationalHeightLE_ceil_exp (hF.2.2.1 i j k)) hinner houter hq
      (hF.1.trans hq₀q) hHcp hlp
  have hm4 : 4 ≤ m := by
    have hn := F.grid_pos
    have hle : 4 * F.grid ≤ m := Nat.le_of_dvd hm hdiv
    omega
  have hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates F.model.basis Λ := hcoords.symm.le
  have hout : bchSubgroupCoordinates F.model.basis Λ ⊆ denominatorGrid m := by
    change bchSubgroupCoordinates F.basis Λ ⊆ denominatorGrid m
    rw [hcoords]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid m m hx
  let E := F.model.withLattice Λ m hm hin hout
  let U : E.Niltest w := U₀.onSublattice Λ m hm hin hout hΛ
  have hcost : q + (q + B) ^ B ≤ (p + 2) ^ C := by
    simpa [Q, q, q₀, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + 2) ^ C := (le_add_of_nonneg_right (by positivity)).trans hcost
  have hBC : (q + B) ^ B ≤ (p + 2) ^ C := (le_add_of_nonneg_left hq).trans hcost
  have hE : E.GeometryComplexityLE ((p + 2) ^ C) :=
    F.model.withLattice_geometry Λ m hm hin hout hF (hq₀q.trans hqC)
      (hmb.trans (Real.exp_le_exp.mpr hBC))
  refine ⟨E, F.weight, rfl, hmono, hcentral, hweights, F.layers, hm4, hΛ, hfinite,
    hcoords, hordered, U, ?_, ?_, ?_⟩
  · exact U₀.onSublattice_unit_interval Λ m hm hin hout hΛ hpositive
  · exact U₀.onSublattice_complexity Λ m hm hin hout hΛ (hU₀.mono (hq₀q.trans hqC)) hE
  · intro x
    rfl

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

/-! Pointwise finite atlas of a positive cyclic niltest. Thomas Fredrickson with
Codex combines OpenAI's integral-central lift, finite chart partition and
ordered polynomial-coordinate value formula before a signed weight is chosen. -/
open Real Set OAI.Erdos3 MvPolynomial Module
open scoped BigOperators NNReal TensorProduct Classical
namespace Erdos142Uniform

def IntegralModel (s : ℕ) : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {w : σ → ℕ} (T : D.Niltest w) {p : ℝ},
      0 ≤ p → T.ComplexityLE p → T.UnitIntervalValued →
      ∃ (E : RationalFilteredNilmanifold L s (finrank ℚ L)) (omega : Fin (finrank ℚ L) → ℕ),
        E.filtration = D.filtration ∧ Monotone omega ∧ IsCentralLieBasis E.basis ∧
        (∀ i, 1 ≤ omega i ∧ omega i ≤ s) ∧
        (∀ k, E.filtration.layer k = Submodule.span ℚ (E.basis '' {i | k ≤ omega i})) ∧
        4 ≤ E.grid ∧ E.lattice ≤ D.lattice ∧ (E.lattice.subgroupOf D.lattice).FiniteIndex ∧
        bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
        (∀ g ∈ E.lattice, ∃! z : Fin (finrank ℚ L) → ℤ,
          integralOrderedBasisProduct E.basis E.filtration.lowerCentralSeries_eq_bot E.grid z = g) ∧
        ∃ U : E.Niltest w, U.UnitIntervalValued ∧ U.ComplexityLE ((p + 2) ^ C) ∧
          ∀ x : σ → ℤ, U.eval x = T.eval x

def ChartPartition (s : ℕ) : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      letI := D.metricSpace
      ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ 1 / (r : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
        ∃ centers : Fin n → D.RealGroup,
        ∃ phi : Fin n → OpenPartialHomeomorph (Fin d → ℝ) D.Space,
          (∀ j i, |(D.basis.baseChange ℝ).repr (centers j).coord i| ≤ Real.exp ((p + 2) ^ C)) ∧
          (∀ j v, phi j v = QuotientGroup.mk
            (centers j * (NilpotentLieBCHGroup.basisHomeomorph (D.basis.baseChange ℝ)).symm v)) ∧
          (∀ j, (phi j).source = {v | ∀ i, |v i| < (r : ℝ)}) ∧
          ∃ P : ℝ≥0, (P : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
          ∃ f : Fin n → D.Space → ℝ,
            (∀ j x, 0 ≤ f j x ∧ f j x ≤ 1) ∧ (∀ x, ∑ j, f j x = 1) ∧
            (∀ j, HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (phi j).target) ∧
            (∀ j, LipschitzWith P (f j)) ∧
            (∀ j, tsupport (f j) ⊆ phi j '' Metric.closedBall 0 (3 * (r : ℝ) / 4)) ∧
            ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + 2) ^ C) ∧
              ∀ j, LipschitzOnWith K (phi j) (phi j).source

theorem atlasOfGeometry (s : ℕ) (model : IntegralModel s) (charts : ChartPartition s) : ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {p : ℝ}, 0 ≤ p →
    ∀ v, PositiveCyclicNiltest.{0} s N p v →
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ exp ((p+2)^C) ∧
    ∃ d : ℕ, ∃ Q : Fin n → PolynomialPatch Unit s d,
    (∀ j, (d:ℝ)+log (2+((Q j).kernel.lip:ℝ)) ≤ (p+2)^C) ∧
    (∀ j z, (Q j).kernel.value z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧
    ∀ u, ∑ j, (Q j).value (fun _ => ((u : ZMod N).val:ℝ)) = v u := by
  obtain ⟨A,hA,lift⟩ := model
  obtain ⟨B,hB,part⟩ := charts
  let R : Polynomial ℕ := Polynomial.X + (Polynomial.X+2)^2+3
  let U : Polynomial ℕ := (R+2)^A
  let V : Polynomial ℕ := (U+2)^B
  obtain ⟨C,hC,bd⟩ := exists_natPolynomial_fixed_power_budget (4*V+24)
  refine ⟨C,hC,?_⟩
  intro N _ p hp v hv
  rcases hv with @⟨L,lie,alg,s₀,dim,top,add,smul,t2,D,ht,T,hpos,hcost,heval⟩
  let T' := T.raiseStep ht
  let r₀ := raisedNiltestBudget p
  have hr₀ : 0 ≤ r₀ := hp.trans (le_raisedNiltestBudget p)
  obtain ⟨E,w,_,hw,hcentral,hws,hlayer,hgrid,_,_,hcoords,_,W,hWpos,hWcost,hWeq⟩ :=
    lift (D.raiseStep ht) T' hr₀ (T.raiseStep_complexity ht hp hcost) (T.raiseStep_unit_interval ht hpos)
  let a := (r₀+2)^A
  let b := (a+2)^B
  have ha : 0 ≤ a := pow_nonneg (by linarith) _
  have hb : 0 ≤ b := pow_nonneg (by linarith) _
  have hab : a ≤ b := le_power_budget ha (by omega)
  have hbig : 4*b+24 ≤ (p+2)^C := by
    simpa [R,U,V,Polynomial.eval₂_pow,b,a,r₀,raisedNiltestBudget] using bd p hp
  let := E.metricSpace
  obtain ⟨r,hr,hr1,hri,n,hn,hnb,cent,φ,_,hφ,hsource,P,hP,f,hfr,hfs,hft,hfLip,hinner,K,hK,hforward⟩ :=
    part E ha hWcost.1
  let Wj := fun j => W.positiveLocalization hWpos (f j) (hfr j) P (hfLip j)
  have pos (j : Fin n) := W.positiveLocalization_unit_interval hWpos (f j) (hfr j) P (hfLip j)
  have cost (j : Fin n) := W.positiveLocalization_complexity hWpos (f j) (hfr j) P (hfLip j) hb (hWcost.mono hab) hP
  have inner (j : Fin n) : tsupport (Wj j).observable ⊆ φ j '' Metric.closedBall 0 (3*(r:ℝ)/4) :=
    (W.positiveLocalization_support hWpos (f j) (hfr j) P (hfLip j)).trans (hinner j)
  let kernel := fun j => (Wj j).chartKernel (pos j) (φ j) K r hr hr1 (hsource j) (inner j) (hforward j) hgrid
  let Q := fun j => E.filtration.orderedPolynomialPatch E.basis w hlayer
    (fun i => (hws i).1) (fun i => (hws i).2) hw (E.grid:ℝ) (cent j)⁻¹ (Wj j).orbit (kernel j)
  have value (j : Fin n) (u : Unit → ℤ) : (Q j).value (fun i => (u i:ℝ)) = ((Wj j).eval u).re := by
    have hsup : Function.support (fun x => ((Wj j).observable x).re) ⊆ (φ j).target := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := inner j ((Wj j).realObservable_tsupport (subset_closure hx))
      exact (φ j).map_source (closedBox_subset_chart_source (φ j) hr (hsource j) hz)
    let : MetricSpace (E.filtration.realification.Group ⧸ E.lattice.map NilpotentLieBCHGroup.realificationHom) := E.metricSpace
    have eq := E.filtration.orderedPolynomialPatch_chart_value E.basis w hlayer E.lattice hcentral
      (fun i => (hws i).1) (fun i => (hws i).2) hw E.grid (by omega) hcoords (cent j) (Wj j).orbit (φ j)
      (hφ j) (fun x => ((Wj j).observable x).re) hsup (kernel j)
      ((Wj j).chartKernel_value (pos j) (φ j) K r hr hr1 (hsource j) (inner j) (hforward j) hgrid)
      (fun i => (u i:ℝ))
    exact eq.trans (congrArg Complex.re ((Wj j).evalReal_integer u))
  refine ⟨n,hn,hnb.trans (exp_le_exp.mpr (by linarith)),_,Q,?_,?_,?_⟩
  · intro j
    have dim := (cost j).1.1
    change (finrank ℚ L:ℝ) ≤ b+4 at dim
    have kl := (Wj j).chartKernel_log_bound (pos j) (φ j) K r hr hr1 (hsource j) (inner j)
      (hforward j) hgrid (by linarith : 0 ≤ b+4) (cost j)
      (hK.trans (exp_le_exp.mpr (by linarith))) (hri.trans (exp_le_exp.mpr (by linarith)))
    change (finrank ℚ L:ℝ)+log (2+((kernel j).lip:ℝ)) ≤ _
    change log (2+((kernel j).lip:ℝ)) ≤ _ at kl
    linarith only [dim,kl,hbig]
  · intro j z hnz i
    have hsupp := (Wj j).realObservable_tsupport.trans (inner j)
    have hsv := chartCoordinateKernel_support (φ j) (fun x => ((Wj j).observable x).re) hr (hsource j) hsupp
      (show chartCoordinateKernel (φ j) (fun x => ((Wj j).observable x).re) ((E.grid:ℝ) • z) ≠ 0 from hnz)
    rw [Metric.mem_closedBall,dist_zero_right] at hsv
    have hi := (norm_le_pi_norm ((E.grid:ℝ) • z) i).trans hsv
    simp only [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hi
    have hg : (4:ℝ) ≤ E.grid := by exact_mod_cast hgrid
    have hr' : (r:ℝ) ≤ 1 := hr1
    have hsmall : (4:ℝ)*|z i| ≤ (E.grid:ℝ)*|z i| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
    have hfour : 4 * |z i| ≤ 3 * (r:ℝ) / 4 := hsmall.trans hi
    have hfour' : 4 * |z i| ≤ 3 / 4 := hfour.trans (by linarith only [hr'])
    linarith only [hfour']
  · intro u
    let x : Unit → ℤ := fun _ => (u.val:ℤ)
    have eq (j : Fin n) : (Q j).value (fun _ => (u.val:ℝ)) =
        (W.eval x).re * f j (QuotientGroup.mk (E.filtration.realification.polynomialOrbitEval _ x W.orbit)) := by
      simpa only [x,Int.cast_natCast] using (value j x).trans
        (W.positiveLocalization_eval_re hWpos (f j) (hfr j) P (hfLip j) x)
    simp_rw [eq]
    rw [← Finset.mul_sum,hfs,mul_one,hWeq]
    change (T'.eval x).re = v u
    rw [show T'.eval x = T.eval x from T.raiseStep_eval ht x]
    exact (heval u).symm

theorem atlas (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] {p : ℝ}, 0 ≤ p →
    ∀ v, PositiveCyclicNiltest.{0} s N p v →
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ exp ((p+2)^C) ∧
    ∃ d : ℕ, ∃ Q : Fin n → PolynomialPatch Unit s d,
    (∀ j, (d:ℝ)+log (2+((Q j).kernel.lip:ℝ)) ≤ (p+2)^C) ∧
    (∀ j z, (Q j).kernel.value z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧
    ∀ u, ∑ j, (Q j).value (fun _ => ((u : ZMod N).val:ℝ)) = v u :=
  atlasOfGeometry s (RationalFilteredNilmanifold.exists_integral_central_niltest_lift s)
    (RationalFilteredNilmanifold.exists_native_chart_partition s)
end Erdos142Uniform

namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

def complexMaskComponent (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

def complexMaskSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def complexPositiveMask (t : Bool × Bool) (z : ℂ) : ℝ :=
  (1 + complexMaskSign t.2 * complexMaskComponent t.1 z) / 2

def complexMaskCoefficient (t : Bool × Bool) : ℂ :=
  (complexMaskSign t.2 : ℂ) * (if t.1 then 1 else Complex.I)

theorem complexMaskComponent_abs_le (b : Bool) (z : ℂ) :
    |complexMaskComponent b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

theorem complexPositiveMask_bounds (t : Bool × Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ complexPositiveMask t z ∧ complexPositiveMask t z ≤ 1 := by
  have hs : |complexMaskSign t.2| = 1 := by cases t.2 <;> norm_num [complexMaskSign]
  have h : |complexMaskSign t.2 * complexMaskComponent t.1 z| ≤ 1 := by
    rw [abs_mul, hs, one_mul]
    exact (complexMaskComponent_abs_le t.1 z).trans hz
  obtain ⟨hl, hu⟩ := abs_le.mp h
  dsimp [complexPositiveMask]
  constructor <;> linarith

theorem complexPositiveMask_lipschitz (t : Bool × Bool) :
    LipschitzWith 1 (complexPositiveMask t) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hs : |complexMaskSign t.2| = 1 := by cases t.2 <;> norm_num [complexMaskSign]
  have hc : complexMaskComponent t.1 (z - w) =
      complexMaskComponent t.1 z - complexMaskComponent t.1 w := by
    cases t.1 <;> rfl
  have he : complexPositiveMask t z - complexPositiveMask t w =
      complexMaskSign t.2 * complexMaskComponent t.1 (z - w) / 2 := by
    rw [hc]
    dsimp [complexPositiveMask]
    ring
  rw [NNReal.coe_one, one_mul, Real.dist_eq, he, abs_div, abs_mul, hs, one_mul]
  norm_num only [show |(2 : ℝ)| = 2 by norm_num]
  rw [dist_eq_norm]
  linarith [complexMaskComponent_abs_le t.1 (z - w), norm_nonneg (z - w)]

theorem complexMaskCoefficient_norm (t : Bool × Bool) : ‖complexMaskCoefficient t‖ = 1 := by
  rcases t with ⟨b, c⟩
  cases b <;> cases c <;> norm_num [complexMaskCoefficient, complexMaskSign]

theorem complexPositiveMask_expansion (z : ℂ) :
    z = ∑ t : Bool × Bool, complexMaskCoefficient t * (complexPositiveMask t z : ℂ) := by
  apply Complex.ext <;>
    simp [Fintype.sum_prod_type, complexMaskCoefficient,
      complexPositiveMask, complexMaskSign, complexMaskComponent] <;> ring

end Erdos3

end

end OAI

namespace OAI

section

namespace Erdos3

open scoped TensorProduct Pointwise

structure NativeCyclicModel (degree N : ℕ) [NeZero N] (p : ℝ) (f : ZMod N → ℂ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L degree dim
  test : model.Niltest (fun _ : Unit => 1)
  norm : test.normBound ≤ 1
  complexity : test.ComplexityLE p
  eval : ∀ x, f x = test.evalCyclic N (fun _ => x)

end Erdos3
end
end OAI

/-! OpenAI’s four positive masks and finite polynomial chart partition, applied to a complex inverse witness. Registry extraction by Thomas Fredrickson with Codex. -/
namespace Erdos142Scalar
open Real Set OAI.Erdos3
open scoped TensorProduct BigOperators NNReal
theorem mask {n s : ℕ} [NeZero n] {p : ℝ} (hp : 0 ≤ p) {g : ZMod n → ℂ}
    (M : NativeCyclicModel s n p g) (t : Bool × Bool) :
    PositiveCyclicNiltest.{0} s n (p+1) (fun x => complexPositiveMask t (g x)) := by
  rcases M with @⟨L,lie,alg,d,top,add,smul,t2,D,T,hn,hTc,he⟩
  have hb (z) := complexPositiveMask_bounds t ((T.norm_le z).trans (by exact_mod_cast hn))
  let S : D.Niltest (fun _ : Unit => 1) := {
    orbit := T.orbit
    observable := fun z => (complexPositiveMask t (T.observable z) : ℂ)
    normBound := 1
    lipBound := T.lipBound
    norm_le := fun z => by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb z).1, NNReal.coe_one] using (hb z).2
    lipschitz := by
      let := D.metricSpace
      simpa only [one_mul,Function.comp_def] using
        Complex.isometry_ofReal.lipschitz.comp ((complexPositiveMask_lipschitz t).comp T.lipschitz) }
  refine .of_test D le_rfl S (fun z => ⟨rfl,hb z⟩) ⟨hTc.1.mono _ (by linarith),?_⟩ ?_
  · change log (2+1+(T.lipBound:ℝ)) ≤ p+1
    apply (log_le_iff_le_exp (by positivity)).2
    have h := T.observable_budget hTc
    rw [exp_add]
    nlinarith [T.normBound.coe_nonneg, add_one_le_exp (1:ℝ), one_le_exp hp, 
      mul_nonneg (exp_nonneg p) (show 0 ≤ exp 1 - 2 by linarith [add_one_le_exp (1:ℝ)])]
  · intro x
    change complexPositiveMask t (g x) = complexPositiveMask t (T.evalCyclic n (fun _ => x))
    rw [he]

theorem max_norm {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℂ) :
    ∃ i, ‖∑ j, z j‖ ≤ Fintype.card ι * ‖z i‖ := by
  classical
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖) Finset.univ_nonempty
  refine ⟨i,(norm_sum_le _ _).trans ?_⟩
  simpa using Finset.sum_le_sum (fun j (hj : j ∈ Finset.univ) => h j hj)

theorem chooseMask {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) :
    ∃ t, ‖𝔼 x, f x * star (g x)‖ ≤ 4 * ‖𝔼 x, f x*(complexPositiveMask t (g x) : ℂ)‖ := by
  classical
  let z := fun t : Bool × Bool => star (complexMaskCoefficient t) * (𝔼 x, f x*(complexPositiveMask t (g x) : ℂ))
  have eq : (𝔼 x, f x * star (g x)) = ∑ t, z t := by
    simp only [z,Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x hx
    calc
      f x * star (g x) = f x * star (∑ t, complexMaskCoefficient t * (complexPositiveMask t (g x) : ℂ)) :=
        congrArg (fun w => f x * star w) (complexPositiveMask_expansion _)
      _ = _ := by
        rw [star_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
        ring
  obtain ⟨t,h⟩ := max_norm z
  refine ⟨t,?_⟩
  rw [eq]
  simpa [z,norm_mul,complexMaskCoefficient_norm] using h
end Erdos142Scalar

/-! The four masks of a bounded complex cyclic model have simultaneous pointwise
polynomial chart decompositions. Published positive masks and chart geometry by
OpenAI. Lean port, atlas construction and R1 integration by Thomas Fredrickson
with Codex. -/
namespace Erdos142Scalar
open Real Set OAI.Erdos3
open scoped BigOperators NNReal

def FourMaskAtlas (s n : ℕ) [NeZero n] (y : ℝ) (g : ZMod n → ℂ) : Prop :=
  ∃ (m d : Bool × Bool → ℕ)
    (Q : (t : Bool × Bool) → Fin (m t) → PolynomialPatch Unit s (d t)),
    (∀ t, 0 < m t ∧ (m t : ℝ) ≤ exp y) ∧
    (∀ t j, (d t : ℝ) + log (2 + ((Q t j).kernel.lip : ℝ)) ≤ y) ∧
    (∀ t j z, (Q t j).kernel.value z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧
    (∀ t u, ∑ j, (Q t j).value (fun _ => ((u : ZMod n).val : ℝ)) =
      complexPositiveMask t (g u)) ∧
    (∀ u, g u = ∑ t, complexMaskCoefficient t *
      ((∑ j, (Q t j).value (fun _ => ((u : ZMod n).val : ℝ)) : ℝ) : ℂ)) ∧
    ∀ f : ZMod n → ℂ, ∃ t j, ‖𝔼 x, f x * star (g x)‖ ≤ 4 * (m t : ℝ) *
      ‖𝔼 x, f x * ((Q t j).value (fun _ => (x.val : ℝ)) : ℂ)‖

theorem fourMaskAtlasOfGeometry (s : ℕ) (model : Erdos142Uniform.IntegralModel s)
    (charts : Erdos142Uniform.ChartPartition s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n : ℕ) [NeZero n] {p : ℝ}, 0 ≤ p →
      ∀ g : ZMod n → ℂ, NativeCyclicModel s n p g → FourMaskAtlas s n ((p+3)^C) g := by
  classical
  obtain ⟨C,hC,cover⟩ := Erdos142Uniform.atlasOfGeometry s model charts
  refine ⟨C,hC,?_⟩
  intro n _ p hp g M
  have rows (t : Bool × Bool) := cover n (show 0 ≤ p+1 by linarith)
    (fun x => complexPositiveMask t (g x)) (mask hp M t)
  choose m hm count d Q cost tight value using rows
  have budget : p+1+2 = p+3 := by ring
  refine ⟨m,d,Q,fun t => ⟨hm t,by simpa only [budget] using count t⟩,
    fun t j => by simpa only [budget] using cost t j,tight,value,?_,?_⟩
  · intro u
    simpa only [value] using complexPositiveMask_expansion (g u)
  · intro f
    obtain ⟨t,hmass⟩ := chooseMask f g
    let z (j : Fin (m t)) := 𝔼 x, f x * ((Q t j).value (fun _ => (x.val : ℝ)) : ℂ)
    have total : (𝔼 x, f x * (complexPositiveMask t (g x) : ℂ)) = ∑ j, z j := by
      rw [← Finset.expect_sum_comm]
      apply Finset.expect_congr rfl
      intro x _
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, value]
    letI : Nonempty (Fin (m t)) := ⟨⟨0,hm t⟩⟩
    obtain ⟨j,hmax⟩ := max_norm z
    rw [← total, Fintype.card_fin] at hmax
    refine ⟨t,j,hmass.trans ?_⟩
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hmax (by norm_num : (0:ℝ) ≤ 4))

end Erdos142Scalar

namespace Erdos142Scalar
open OAI.Erdos3
theorem fourMaskAtlas (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n : ℕ) [NeZero n] {p : ℝ}, 0 ≤ p →
      ∀ g : ZMod n → ℂ, NativeCyclicModel s n p g → FourMaskAtlas s n ((p+3)^C) g :=
  fourMaskAtlasOfGeometry s (OAI.Erdos3.RationalFilteredNilmanifold.exists_integral_central_niltest_lift s)
    (OAI.Erdos3.RationalFilteredNilmanifold.exists_native_chart_partition s)
end Erdos142Scalar
