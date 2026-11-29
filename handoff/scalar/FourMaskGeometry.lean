import Mathlib

/- Published progression mathematics by OpenAI. Lean 4.33.1 port, registry bridge, and R3.H2.R1
source extraction by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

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

open scoped BigOperators

def RationalHeightLE (q : ℚ) (H : ℕ) : Prop :=
  q.num.natAbs ≤ H ∧ q.den ≤ H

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

theorem lieBCH_bracket_formula {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (s : ℕ) (a b : L) :
    lieBCH s a b = ∑ w ∈ bchBracketSupport s, bchBracketCoefficient s w • dynkinWord ![a, b] w := by
  rw [lieBCH, ← dynkinProjection_lift]
  change (bchWordCoefficients s).sum (fun w r => r • ((w.length : ℚ)⁻¹ • dynkinWord ![a, b] w)) = _
  simp only [Finsupp.sum, bchBracketSupport, bchBracketCoefficient, smul_smul, div_eq_mul_inv]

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

open scoped BigOperators Matrix

variable {ι κ : Type*}

def IntegralVector (x : ι → ℚ) : Prop := ∃ z : ι → ℤ, ∀ i, x i = (z i : ℚ)

def scaledIntegerGrid (L : ℕ) : Set (ι → ℚ) :=
  {x | ∃ z : ι → ℤ, x = (L : ℚ) • (fun i => (z i : ℚ))}

def denominatorGrid (L : ℕ) : Set (ι → ℚ) :=
  {x | IntegralVector ((L : ℚ) • x)}

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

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
local instance r1AssociativeLieRing9 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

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

end OAI
end

section
namespace OAI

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

end Erdos3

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

theorem chartCutoff_range {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) (hψ : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) (x : X) :
    0 ≤ chartCutoff e ψ x ∧ chartCutoff e ψ x ≤ 1 := by
  classical
  by_cases hx : x ∈ e.target
  · simpa only [chartCutoff, if_pos hx] using hψ (e.symm x)
  · simp only [chartCutoff, if_neg hx, le_refl, zero_le_one, and_self]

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

open Set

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

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def coordinateL2Norm (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

theorem coordinateL2Norm_nonneg (v : ι → ℝ) : 0 ≤ coordinateL2Norm v := Real.sqrt_nonneg _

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

end OAI
end

section
namespace OAI

section

namespace Erdos3

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ}

local instance r1AssociativeLieRing10 {B : Type*} [Ring B] : LieRing B := LieRing.ofAssociativeRing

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
    MetricSpace (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) :=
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

end Erdos3

end

end OAI
end

section
namespace OAI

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

end OAI
end

section
namespace OAI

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

end Erdos3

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

theorem peel_mem_tail (j : Fin d) (g : NilpotentLieBCHGroup L s hnil)
    (hg : g.coord ∈ basisTail e j.val) :
    (((⟨e.repr g.coord j • e j⟩ : NilpotentLieBCHGroup L s hnil)⁻¹ * g).coord) ∈
      basisTail e (j.val + 1) := by
  change lieBCH s (-(e.repr g.coord j • e j)) g.coord ∈ _
  have herr := he.bch_remainder_mem_tail hnil j.val (-(e.repr g.coord j • e j)) hg
  have hlin : -(e.repr g.coord j • e j) + g.coord ∈ basisTail e (j.val + 1) := by
    simpa only [sub_eq_add_neg, add_comm] using sub_coordinate_mem_tail e j hg
  simpa only [sub_add_cancel] using (basisTail e (j.val + 1)).add_mem herr hlin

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

end Erdos3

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

namespace Erdos3


end Erdos3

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

end Erdos142Uniform
end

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
