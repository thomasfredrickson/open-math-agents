import Mathlib

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def realShiftCorrelation (a J : G → ℝ) (h : G) : ℝ :=
  𝔼 n, a n * J (n + h)

noncomputable def realBilinearAverage (a H W : G → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, H x * W y * a (x + y)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*}

noncomputable def cellAverage [Add G] (C : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  𝔼 c ∈ C, f (x + c)

theorem cellAverage_nonneg [Add G] (C : Finset G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : G) : 0 ≤ cellAverage C f x :=
  Finset.expect_nonneg (fun c _ => hf (x + c))

theorem cellAverage_le [Add G] {C : Finset G} (hC : C.Nonempty) (f : G → ℝ)
    {M : ℝ} (hf : ∀ x, f x ≤ M) (x : G) : cellAverage C f x ≤ M :=
  (Finset.expect_le_expect (fun c (_ : c ∈ C) => hf (x + c))).trans_eq (Finset.expect_const hC M)

variable [Fintype G] [DecidableEq G]

theorem expect_comp_le_expect_of_support (L : Finset G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ L → f x = 0)
    (phi : G → G) (hphi : Function.Injective phi) :
    (𝔼 x ∈ L, f (phi x)) ≤ 𝔼 x ∈ L, f x := by
  have hsum : (∑ x ∈ L, f (phi x)) ≤ ∑ x, f x := by
    rw [← Finset.sum_image hphi.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)
  have htotal : (∑ x ∈ L, f x) = ∑ x, f x :=
    Finset.sum_subset (Finset.subset_univ L) (fun x _ hx => hsupport x hx)
  simp only [Finset.expect_eq_sum_div_card]
  rw [htotal]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg L.card)

variable [AddCommGroup G]

theorem expect_cellAverage_comp_le (L C : Finset G) (hC : C.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ L → f x = 0)
    (phi : G → G) (hphi : Function.Injective phi) :
    (𝔼 x ∈ L, cellAverage C f (phi x)) ≤ 𝔼 x ∈ L, f x := by
  unfold cellAverage
  rw [Finset.expect_comm]
  have h := Finset.expect_le_expect (fun c (_ : c ∈ C) =>
    expect_comp_le_expect_of_support L f hf hsupport (fun x => phi x + c)
      (fun _ _ h => hphi (add_right_cancel h)))
  simpa only [Finset.expect_const hC] using h

end Erdos3

end

end OAI
end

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

def budgetDepthExponent (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => (budgetDepthExponent a d + 2) * a

end Erdos3

end

section

namespace Erdos3

noncomputable def iteratedPowerBudget (a : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | n + 1 => (iteratedPowerBudget a p n + 2) ^ a

@[simp] theorem iteratedPowerBudget_zero (a : ℕ) (p : ℝ) : iteratedPowerBudget a p 0 = p := rfl

@[simp] theorem iteratedPowerBudget_succ (a : ℕ) (p : ℝ) (n : ℕ) :
    iteratedPowerBudget a p (n + 1) = (iteratedPowerBudget a p n + 2) ^ a := rfl

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem natPolynomial_eval_nonneg (P : Polynomial ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ P.eval₂ (Nat.castRingHom ℝ) p := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))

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

open scoped BigOperators

theorem pow_le_choose_block (R n : ℕ) :
    (R : ℝ) ^ n ≤ (((R + 1) * n).choose n : ℝ) := by
  have hchoose := Nat.pow_le_choose (α := ℝ) n ((R + 1) * n)
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hbase : R * n ≤ (R + 1) * n + 1 - n := by
    rw [Nat.add_mul, one_mul]
    omega
  have hbaseR : (R : ℝ) * n ≤ (((R + 1) * n + 1 - n : ℕ) : ℝ) := by exact_mod_cast hbase
  have hfirst : (R : ℝ) ^ n ≤
      ((((R + 1) * n + 1 - n : ℕ) : ℝ) ^ n) / (n.factorial : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < n.factorial)).mpr
    calc
      (R : ℝ) ^ n * (n.factorial : ℝ) ≤ (R : ℝ) ^ n * (n : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = ((R : ℝ) * n) ^ n := (mul_pow _ _ _).symm
      _ ≤ (((R + 1) * n + 1 - n : ℕ) : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbaseR n
  exact hfirst.trans hchoose

theorem expect_one_add_pow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (N : ℕ) :
    (𝔼 x ∈ s, (1 + f x) ^ N) =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (𝔼 x ∈ s, f x ^ k) := by
  have hpow (x : ι) : (1 + f x) ^ N =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * f x ^ k := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hpow]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_expect]

theorem expect_one_add_pow_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hmom : ∀ k : ℕ, 0 ≤ 𝔼 x ∈ s, f x ^ k) {n N : ℕ} (hn : n ≤ N) :
    (N.choose n : ℝ) * (𝔼 x ∈ s, f x ^ n) ≤ 𝔼 x ∈ s, (1 + f x) ^ N := by
  rw [expect_one_add_pow_eq]
  exact Finset.single_le_sum
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hmom k)) (Finset.mem_range.mpr (by omega))

theorem expect_one_add_pow_block_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hmom : ∀ k : ℕ, 0 ≤ 𝔼 x ∈ s, f x ^ k) (R n : ℕ) :
    (R : ℝ) ^ n * (𝔼 x ∈ s, f x ^ n) ≤ 𝔼 x ∈ s, (1 + f x) ^ ((R + 1) * n) := by
  apply (mul_le_mul_of_nonneg_right (pow_le_choose_block R n) (hmom n)).trans
  apply expect_one_add_pow_lower s f hmom
  nlinarith

end Erdos3

end

end OAI
end

section
namespace OAI

namespace Erdos3

open scoped BigOperators

variable {ι : Type*}

noncomputable def finiteSetLp (s : Finset ι) (f : ι → ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 0 else (𝔼 i ∈ s, |f i| ^ p) ^ (1 / (p : ℝ))

theorem finiteSetLp_of_pos (s : Finset ι) (f : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s f p = (𝔼 i ∈ s, |f i| ^ p) ^ (1 / (p : ℝ)) := by
  simp only [finiteSetLp, hp.ne', ite_false]

theorem finiteSetLp_nonneg (s : Finset ι) (f : ι → ℝ) (p : ℕ) :
    0 ≤ finiteSetLp s f p := by
  unfold finiteSetLp
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Finset.expect_nonneg (fun _ _ => by positivity)) _

theorem finiteSetLp_pow (s : Finset ι) (f : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s f p ^ p = 𝔼 i ∈ s, |f i| ^ p := by
  rw [finiteSetLp_of_pos s f hp, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.expect_nonneg (fun _ _ => by positivity))]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [one_div_mul_cancel hpR, Real.rpow_one]

theorem finiteSetLp_eq_sum (s : Finset ι) (f : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s f p =
      (∑ i ∈ s, |f i| ^ p) ^ (1 / (p : ℝ)) / (s.card : ℝ) ^ (1 / (p : ℝ)) := by
  rw [finiteSetLp_of_pos s f hp, Finset.expect_eq_sum_div_card,
    Real.div_rpow (Finset.sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _)]

theorem finiteSetLp_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s (fun _ => c) p = |c| := by
  rw [finiteSetLp_of_pos s (fun _ => c) hp, Finset.expect_const hs]
  simpa only [one_div] using Real.pow_rpow_inv_natCast (abs_nonneg c) hp.ne'

theorem finiteSetLp_mono_abs (s : Finset ι) (f g : ι → ℝ) {p : ℕ} (hp : 0 < p)
    (hfg : ∀ i ∈ s, |f i| ≤ |g i|) :
    finiteSetLp s f p ≤ finiteSetLp s g p := by
  rw [finiteSetLp_of_pos s f hp, finiteSetLp_of_pos s g hp]
  apply Real.rpow_le_rpow (Finset.expect_nonneg (fun _ _ => by positivity))
  · exact Finset.expect_le_expect (fun i hi => pow_le_pow_left₀ (abs_nonneg _) (hfg i hi) p)
  · positivity

theorem finiteSetLp_le_of_bound {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {p : ℕ} (hp : 0 < p) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, |f i| ≤ M) : finiteSetLp s f p ≤ M := by
  have h := finiteSetLp_mono_abs s f (fun _ => M) hp
    (fun i hi => by simpa only [abs_of_nonneg hM] using hf i hi)
  simpa only [finiteSetLp_const hs M hp, abs_of_nonneg hM] using h

theorem finiteSetLp_add_le (s : Finset ι) (f g : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    finiteSetLp s (fun i => f i + g i) p ≤ finiteSetLp s f p + finiteSetLp s g p := by
  simp only [finiteSetLp_eq_sum s _ hp]
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h := Real.Lp_add_le s f g hpR
  simp only [Real.rpow_natCast] at h
  have hd : 0 ≤ (s.card : ℝ) ^ (1 / (p : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa only [add_div] using div_le_div_of_nonneg_right h hd

theorem finiteSetLp_le_of_uniform_error {s : Finset ι} (hs : s.Nonempty)
    (f g : ι → ℝ) {p : ℕ} (hp : 0 < p) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (herror : ∀ i ∈ s, |f i - g i| ≤ epsilon) :
    finiteSetLp s f p ≤ finiteSetLp s g p + epsilon := by
  have h := finiteSetLp_add_le s g (fun i => f i - g i) hp
  have heq : (fun i => g i + (f i - g i)) = f := by funext i; ring
  rw [heq] at h
  exact h.trans (add_le_add le_rfl (finiteSetLp_le_of_bound hs _ hp hepsilon herror))

end Erdos3

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def convolution (L : Finset G) (f g : G → ℝ) (t : G) : ℝ :=
  (∑ x, f x * g (t - x)) / L.card

noncomputable def correlation (L : Finset G) (f g : G → ℝ) (t : G) : ℝ :=
  (∑ x, f (x + t) * g x) / L.card

noncomputable def sumMoment (S : Finset G) (f : G → ℝ) (j : ℕ) : ℝ :=
  𝔼 s ∈ S, 𝔼 t ∈ S, f (s + t) ^ j

noncomputable def differenceMoment (S : Finset G) (f : G → ℝ) (j : ℕ) : ℝ :=
  𝔼 s ∈ S, 𝔼 t ∈ S, f (s - t) ^ j

noncomputable def momentVector (S : Finset G) (f : G → ℝ) (j : ℕ) (v : Fin j → G) : ℝ :=
  𝔼 s ∈ S, ∏ i, f (s - v i)

noncomputable def plusMomentVector (S : Finset G) (f : G → ℝ) (j : ℕ) (v : Fin j → G) : ℝ :=
  𝔼 s ∈ S, ∏ i, f (s + v i)

theorem convolution_add (L : Finset G) (f g : G → ℝ) (s t : G) :
    convolution L f g (s + t) = (∑ x, f (s - x) * g (t + x)) / L.card := by
  unfold convolution
  congr 1
  apply Fintype.sum_equiv (Equiv.subLeft s)
  intro x
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  congr 1
  congr 1
  abel

theorem correlation_sub (L : Finset G) (f g : G → ℝ) (s t : G) :
    correlation L f g (s - t) = (∑ x, f (s - x) * g (t - x)) / L.card := by
  unfold correlation
  congr 1
  apply Fintype.sum_equiv (Equiv.subLeft t)
  intro x
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  congr 1
  congr 1
  abel

omit [Fintype G] in
theorem plusMomentVector_eq_neg (S : Finset G) (f : G → ℝ) (j : ℕ) (v : Fin j → G) :
    plusMomentVector S f j v = momentVector S f j (-v) := by
  simp only [plusMomentVector, momentVector, Pi.neg_apply, sub_neg_eq_add]

theorem sum_momentVector_mul (S : Finset G) (f g : G → ℝ) (j : ℕ) :
    (∑ v : Fin j → G, momentVector S f j v * momentVector S g j v) =
      𝔼 s ∈ S, 𝔼 t ∈ S, (∑ x : G, f (s - x) * g (t - x)) ^ j := by
  unfold momentVector
  simp_rw [Finset.expect_mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro t _
  rw [Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib]

theorem sum_momentVector_mul_plus (S : Finset G) (f g : G → ℝ) (j : ℕ) :
    (∑ v : Fin j → G, momentVector S f j v * plusMomentVector S g j v) =
      𝔼 s ∈ S, 𝔼 t ∈ S, (∑ x : G, f (s - x) * g (t + x)) ^ j := by
  unfold momentVector plusMomentVector
  simp_rw [Finset.expect_mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro t _
  rw [Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib]

theorem sum_sq_plusMomentVector (S : Finset G) (f : G → ℝ) (j : ℕ) :
    (∑ v : Fin j → G, plusMomentVector S f j v ^ 2) =
      ∑ v : Fin j → G, momentVector S f j v ^ 2 := by
  simp_rw [plusMomentVector_eq_neg]
  exact Fintype.sum_equiv (Equiv.neg (Fin j → G)) _ _ (fun _ => rfl)

theorem differenceMoment_correlation_eq (L S : Finset G) (f g : G → ℝ) (j : ℕ) :
    differenceMoment S (correlation L f g) j =
      (∑ v : Fin j → G, momentVector S f j v * momentVector S g j v) / (L.card : ℝ) ^ j := by
  unfold differenceMoment
  simp_rw [correlation_sub, div_pow, ← Finset.expect_div]
  rw [sum_momentVector_mul]

theorem sumMoment_convolution_eq (L S : Finset G) (f g : G → ℝ) (j : ℕ) :
    sumMoment S (convolution L f g) j =
      (∑ v : Fin j → G, momentVector S f j v * plusMomentVector S g j v) / (L.card : ℝ) ^ j := by
  unfold sumMoment
  simp_rw [convolution_add, div_pow, ← Finset.expect_div]
  rw [sum_momentVector_mul_plus]

theorem differenceMoment_self_nonneg (L S : Finset G) (f : G → ℝ) (j : ℕ) :
    0 ≤ differenceMoment S (correlation L f f) j := by
  rw [differenceMoment_correlation_eq]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)) (by positivity)

theorem sumMoment_convolution_sq_le (L S : Finset G) (f g : G → ℝ) (j : ℕ) :
    sumMoment S (convolution L f g) j ^ 2 ≤
      differenceMoment S (correlation L f f) j * differenceMoment S (correlation L g g) j := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (momentVector S f j) (plusMomentVector S g j)
  rw [sum_sq_plusMomentVector] at hCS
  have h := div_le_div_of_nonneg_right hCS (sq_nonneg ((L.card : ℝ) ^ j))
  rw [sumMoment_convolution_eq, differenceMoment_correlation_eq, differenceMoment_correlation_eq]
  simpa only [div_pow, pow_two, div_mul_div_comm] using h

end Erdos3.LocalConvolution

namespace Erdos3

open scoped BigOperators

variable {ι : Type*}

theorem expect_tail_mul_pow_le (S : Finset ι) (f : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) (q : ℕ) :
    t ^ q * (𝔼 i ∈ S, if t < |f i| then (1 : ℝ) else 0) ≤ 𝔼 i ∈ S, |f i| ^ q := by
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro i _
  by_cases hi : t < |f i|
  · simpa only [hi, ite_true, mul_one] using pow_le_pow_left₀ ht hi.le q
  · simp only [hi, ite_false, mul_zero]
    positivity

theorem finiteSetLp_tail_le (S : Finset ι) (f : ι → ℝ) {q : ℕ} (hq : 0 < q)
    {delta t : ℝ} (ht : 0 < t) (hLp : finiteSetLp S f q ≤ delta) :
    (𝔼 i ∈ S, if t < |f i| then (1 : ℝ) else 0) ≤ (delta / t) ^ q := by
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos ht q)).mpr
  calc
    _ = t ^ q * (𝔼 i ∈ S, if t < |f i| then (1 : ℝ) else 0) := mul_comm _ _
    _ ≤ 𝔼 i ∈ S, |f i| ^ q := expect_tail_mul_pow_le S f ht.le q
    _ = finiteSetLp S f q ^ q := (finiteSetLp_pow S f hq).symm
    _ ≤ delta ^ q := pow_le_pow_left₀ (finiteSetLp_nonneg S f q) hLp q

theorem finiteSetLp_double_tail_le (S : Finset ι) (f : ι → ℝ) {q : ℕ} (hq : 0 < q)
    {delta : ℝ} (hdelta : 0 < delta) (hLp : finiteSetLp S f q ≤ delta) :
    (𝔼 i ∈ S, if 2 * delta < |f i| then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ q := by
  have h := finiteSetLp_tail_le S f hq (show 0 < 2 * delta by positivity) hLp
  have heq : delta / (2 * delta) = (1 / 2 : ℝ) := by field_simp
  simpa only [heq] using h

end Erdos3

namespace Erdos3.LocalConvolution

open scoped BigOperators

noncomputable def momentAmplificationFactor (delta : ℝ) : ℕ := ⌈2 / delta⌉₊ + 1

noncomputable def momentAmplificationGain (delta : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / (momentAmplificationFactor delta : ℝ)) - 1

theorem momentAmplificationFactor_pos (delta : ℝ) : 0 < momentAmplificationFactor delta := by
  unfold momentAmplificationFactor
  omega

theorem momentAmplificationGain_pos (delta : ℝ) : 0 < momentAmplificationGain delta := by
  have hR : (0 : ℝ) < momentAmplificationFactor delta := by
    exact_mod_cast momentAmplificationFactor_pos delta
  have h := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < 1 / (momentAmplificationFactor delta : ℝ))
  unfold momentAmplificationGain
  linarith

theorem momentAmplificationGain_le_one (delta : ℝ) : momentAmplificationGain delta ≤ 1 := by
  have hR : (1 : ℝ) ≤ momentAmplificationFactor delta := by
    exact_mod_cast momentAmplificationFactor_pos delta
  have hinv : 1 / (momentAmplificationFactor delta : ℝ) ≤ 1 :=
    (div_le_one (by linarith)).mpr hR
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hinv
  rw [Real.rpow_one] at h
  unfold momentAmplificationGain
  linarith

theorem momentAmplificationGain_pow (delta : ℝ) :
    (1 + momentAmplificationGain delta) ^ momentAmplificationFactor delta = 2 := by
  unfold momentAmplificationGain
  rw [← add_sub_assoc, add_sub_cancel_left, one_div]
  exact Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 2) (momentAmplificationFactor_pos delta).ne'

theorem finiteSetLp_unbalance {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {delta : ℝ} (hdelta : 0 < delta) {n : ℕ} (hn : 0 < n) (heven : Even n)
    (hmom : ∀ k : ℕ, 0 ≤ 𝔼 x ∈ s, f x ^ k)
    (hlarge : delta ≤ finiteSetLp s f n) :
    1 + momentAmplificationGain delta ≤
      finiteSetLp s (fun x => 1 + f x) (momentAmplificationFactor delta * n) := by
  let R : ℕ := ⌈2 / delta⌉₊
  have hR : 2 ≤ (R : ℝ) * delta :=
    (div_le_iff₀ hdelta).mp (Nat.le_ceil (2 / delta))
  have hmoment : delta ^ n ≤ 𝔼 x ∈ s, f x ^ n := by
    have h := pow_le_pow_left₀ hdelta.le hlarge n
    rw [finiteSetLp_pow s f hn] at h
    simpa only [heven.pow_abs] using h
  have hN : 0 < momentAmplificationFactor delta * n :=
    Nat.mul_pos (momentAmplificationFactor_pos delta) hn
  have hmomentLarge : (2 : ℝ) ^ n ≤
      𝔼 x ∈ s, (1 + f x) ^ (momentAmplificationFactor delta * n) := by
    calc
      (2 : ℝ) ^ n ≤ ((R : ℝ) * delta) ^ n := pow_le_pow_left₀ (by norm_num) hR n
      _ = (R : ℝ) ^ n * delta ^ n := mul_pow _ _ _
      _ ≤ (R : ℝ) ^ n * (𝔼 x ∈ s, f x ^ n) :=
        mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ ≤ 𝔼 x ∈ s, (1 + f x) ^ (momentAmplificationFactor delta * n) :=
        expect_one_add_pow_block_lower s f hmom R n
  apply le_of_pow_le_pow_left₀ hN.ne' (finiteSetLp_nonneg _ _ _)
  calc
    (1 + momentAmplificationGain delta) ^ (momentAmplificationFactor delta * n) = (2 : ℝ) ^ n := by
      rw [pow_mul, momentAmplificationGain_pow]
    _ ≤ 𝔼 x ∈ s, (1 + f x) ^ (momentAmplificationFactor delta * n) := hmomentLarge
    _ ≤ 𝔼 x ∈ s, |1 + f x| ^ (momentAmplificationFactor delta * n) := by
      apply Finset.expect_le_expect
      intro x _
      simpa only [abs_pow] using le_abs_self ((1 + f x) ^ (momentAmplificationFactor delta * n))
    _ = finiteSetLp s (fun x => 1 + f x) (momentAmplificationFactor delta * n) ^
        (momentAmplificationFactor delta * n) := (finiteSetLp_pow _ _ hN).symm

end Erdos3.LocalConvolution

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def sumLp (S : Finset G) (f : G → ℝ) (p : ℕ) : ℝ :=
  finiteSetLp (S ×ˢ S) (fun x => f (x.1 + x.2)) p

noncomputable def differenceLp (S : Finset G) (f : G → ℝ) (p : ℕ) : ℝ :=
  finiteSetLp (S ×ˢ S) (fun x => f (x.1 - x.2)) p

theorem differenceLp_nonneg (S : Finset G) (f : G → ℝ) (p : ℕ) : 0 ≤ differenceLp S f p :=
  finiteSetLp_nonneg _ _ _

theorem sumLp_pow (S : Finset G) (f : G → ℝ) {p : ℕ} (hp : 0 < p) (heven : Even p) :
    sumLp S f p ^ p = sumMoment S f p := by
  rw [sumLp, finiteSetLp_pow _ _ hp, Finset.expect_product]
  simp only [heven.pow_abs, sumMoment]

theorem differenceLp_pow (S : Finset G) (f : G → ℝ) {p : ℕ} (hp : 0 < p) (heven : Even p) :
    differenceLp S f p ^ p = differenceMoment S f p := by
  rw [differenceLp, finiteSetLp_pow _ _ hp, Finset.expect_product]
  simp only [heven.pow_abs, differenceMoment]

theorem sumLp_le_of_uniform_error {S : Finset G} (hS : S.Nonempty) (f g : G → ℝ)
    {p : ℕ} (hp : 0 < p) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (herror : ∀ s ∈ S, ∀ t ∈ S, |f (s + t) - g (s + t)| ≤ epsilon) :
    sumLp S f p ≤ sumLp S g p + epsilon := by
  apply finiteSetLp_le_of_uniform_error (hS.product hS) _ _ hp hepsilon
  intro x hx
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hx
  exact herror x.1 hs x.2 ht

theorem differenceLp_le_of_uniform_error {S : Finset G} (hS : S.Nonempty) (f g : G → ℝ)
    {p : ℕ} (hp : 0 < p) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (herror : ∀ s ∈ S, ∀ t ∈ S, |f (s - t) - g (s - t)| ≤ epsilon) :
    differenceLp S f p ≤ differenceLp S g p + epsilon := by
  apply finiteSetLp_le_of_uniform_error (hS.product hS) _ _ hp hepsilon
  intro x hx
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hx
  exact herror x.1 hs x.2 ht

theorem convolution_sumLp_sq_le [Fintype G] (L S : Finset G) (f g : G → ℝ)
    {m : ℕ} (hm : 0 < m) :
    sumLp S (convolution L f g) (2 * m) ^ 2 ≤
      differenceLp S (correlation L f f) (2 * m) * differenceLp S (correlation L g g) (2 * m) := by
  have hp : 0 < 2 * m := by omega
  have heven : Even (2 * m) := ⟨m, by omega⟩
  have hCS := sumMoment_convolution_sq_le L S f g (2 * m)
  rw [← sumLp_pow S (convolution L f g) hp heven,
    ← differenceLp_pow S (correlation L f f) hp heven,
    ← differenceLp_pow S (correlation L g g) hp heven] at hCS
  apply le_of_pow_le_pow_left₀ hp.ne'
    (mul_nonneg (differenceLp_nonneg _ _ _) (differenceLp_nonneg _ _ _))
  calc
    (sumLp S (convolution L f g) (2 * m) ^ 2) ^ (2 * m) =
        (sumLp S (convolution L f g) (2 * m) ^ (2 * m)) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    _ ≤ _ := hCS
    _ = _ := (mul_pow _ _ _).symm

end Erdos3.LocalConvolution

namespace Erdos3

open scoped BigOperators

theorem flat_weighted_pointwise_le {A B d epsilon delta W M : ℝ}
    (hA : 0 ≤ A ∧ A ≤ W) (hB : 0 ≤ B ∧ B ≤ W) (hd : 0 ≤ d ∧ d ≤ M)
    (hepsilon : 0 ≤ epsilon) (hdelta : 0 ≤ delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta)) :
    (A - (1 + epsilon) * B) * d ≤ (1 + 2 * delta) * (A - B) +
      W * (M + 2) * (if 2 * delta < |d - 1| then (1 : ℝ) else 0) := by
  by_cases hbad : 2 * delta < |d - 1|
  · simp only [hbad, ite_true, mul_one]
    have hW : 0 ≤ W := hA.1.trans hA.2
    have hAd : A * d ≤ W * M := mul_le_mul hA.2 hd.2 hd.1 hW
    have hBweight : (1 + 2 * delta) * B ≤ 2 * W :=
      mul_le_mul (by linarith) hB.2 hB.1 (by norm_num)
    have hAnonneg : 0 ≤ (1 + 2 * delta) * A := mul_nonneg (by linarith) hA.1
    have hnegative : 0 ≤ ((1 + epsilon) * B) * d :=
      mul_nonneg (mul_nonneg (by linarith) hB.1) hd.1
    nlinarith
  · simp only [hbad, ite_false, mul_zero, add_zero]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (le_of_not_gt hbad)
    have hAd : A * d ≤ A * (1 + 2 * delta) := mul_le_mul_of_nonneg_left (by linarith) hA.1
    have hBd : (1 + epsilon) * B * (1 - 2 * delta) ≤ (1 + epsilon) * B * d :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hB.1)
    have hBcoeff := mul_le_mul_of_nonneg_right hcoeff hB.1
    nlinarith

theorem flat_weighted_average_le {ι : Type*} (S : Finset ι) (A B d : ι → ℝ)
    {q : ℕ} (hq : 0 < q) {epsilon delta W M eta : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hepsilon : 0 ≤ epsilon)
    (hdelta : 0 < delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta))
    (hA : ∀ i ∈ S, 0 ≤ A i ∧ A i ≤ W) (hB : ∀ i ∈ S, 0 ≤ B i ∧ B i ≤ W)
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ M)
    (hLp : finiteSetLp S (fun i => d i - 1) q ≤ delta)
    (hmean : (𝔼 i ∈ S, (A i - B i)) ≤ eta) :
    (𝔼 i ∈ S, (A i - (1 + epsilon) * B i) * d i) ≤
      (1 + 2 * delta) * eta + W * (M + 2) * (1 / 2 : ℝ) ^ q := by
  have htail := finiteSetLp_double_tail_le S (fun i => d i - 1) hq hdelta hLp
  calc
    _ ≤ 𝔼 i ∈ S, ((1 + 2 * delta) * (A i - B i) +
        W * (M + 2) * (if 2 * delta < |d i - 1| then (1 : ℝ) else 0)) := by
      apply Finset.expect_le_expect
      intro i hi
      exact flat_weighted_pointwise_le (hA i hi) (hB i hi) (hd i hi)
        hepsilon hdelta.le hdelta2 hcoeff
    _ = (1 + 2 * delta) * (𝔼 i ∈ S, (A i - B i)) +
        W * (M + 2) * (𝔼 i ∈ S, if 2 * delta < |d i - 1| then (1 : ℝ) else 0) := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmean (by positivity))
      (mul_le_mul_of_nonneg_left htail (by positivity))

end Erdos3

end OAI
end

section
namespace OAI

namespace Erdos3

open scoped BigOperators

theorem abs_expect_le_of_bound {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ) {epsilon : ℝ} (hf : ∀ x ∈ S, |f x| ≤ epsilon) :
    |𝔼 x ∈ S, f x| ≤ epsilon := by
  have h := RCLike.norm_expect_le (K := ℝ) (s := S) (f := f)
  calc
    _ ≤ 𝔼 x ∈ S, |f x| := by simpa only [Real.norm_eq_abs] using h
    _ ≤ 𝔼 _x ∈ S, epsilon := Finset.expect_le_expect hf
    _ = epsilon := Finset.expect_const hS epsilon

theorem abs_expect_sub_expect_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f g : ι → ℝ) {epsilon : ℝ} (hfg : ∀ x ∈ S, |f x - g x| ≤ epsilon) :
    |(𝔼 x ∈ S, f x) - 𝔼 x ∈ S, g x| ≤ epsilon := by
  rw [← Finset.expect_sub_distrib]
  exact abs_expect_le_of_bound S hS _ hfg

theorem abs_weighted_expect_sub_le {ι : Type*} (S : Finset ι)
    (u f g : ι → ℝ) (hu : ∀ x ∈ S, 0 ≤ u x) {epsilon : ℝ}
    (hfg : ∀ x ∈ S, |f x - g x| ≤ epsilon) :
    |(𝔼 x ∈ S, u x * f x) - 𝔼 x ∈ S, u x * g x| ≤ epsilon * (𝔼 x ∈ S, u x) := by
  rw [← Finset.expect_sub_distrib]
  have h := RCLike.norm_expect_le (K := ℝ) (s := S) (f := fun x => u x * f x - u x * g x)
  calc
    _ ≤ 𝔼 x ∈ S, |u x * f x - u x * g x| := by simpa only [Real.norm_eq_abs] using h
    _ ≤ 𝔼 x ∈ S, epsilon * u x := by
      apply Finset.expect_le_expect
      intro x hx
      rw [← mul_sub, abs_mul, abs_of_nonneg (hu x hx)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hfg x hx) (hu x hx)
    _ = _ := (Finset.mul_expect S u epsilon).symm

end Erdos3

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

def remainder (C : Finset G) (f : G → ℝ) (x : G) : ℝ := if x ∈ C then 0 else f x

def slice (C : Finset G) (f : G → ℝ) (x : G) : ℝ := if x ∈ C then f x else 0

noncomputable def positiveSupport (f : G → ℝ) : Finset G := Finset.univ.filter (fun x => 0 < f x)

omit [Fintype G] in
theorem remainder_nonneg (C : Finset G) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ remainder C f x := by
  by_cases hx : x ∈ C <;> simp [remainder, hx, hf x]

omit [Fintype G] in
theorem remainder_le (C : Finset G) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (x : G) :
    remainder C f x ≤ f x := by
  by_cases hx : x ∈ C <;> simp [remainder, hx, hf x]

omit [Fintype G] in
theorem remainder_supported (B C : Finset G) (f : G → ℝ)
    (hf : ∀ x, x ∉ B → f x = 0) : ∀ x, x ∉ B → remainder C f x = 0 := by
  intro x hx
  simp [remainder, hf x hx]

omit [Fintype G] in
theorem remainder_add_slice (C : Finset G) (f : G → ℝ) (x : G) :
    remainder C f x + slice C f x = f x := by
  by_cases hx : x ∈ C <;> simp [remainder, slice, hx]

theorem sum_slice (C : Finset G) (f : G → ℝ) : (∑ x, slice C f x) = ∑ x ∈ C, f x := by
  simp [slice]

theorem sum_remainder_add (C : Finset G) (f : G → ℝ) :
    (∑ x, remainder C f x) + ∑ x ∈ C, f x = ∑ x, f x := by
  rw [← sum_slice C f, ← Finset.sum_add_distrib]
  simp only [remainder_add_slice]

omit [DecidableEq G] in
theorem expect_eq_total_div (B : Finset G) (f : G → ℝ)
    (hf : ∀ x, x ∉ B → f x = 0) : (𝔼 x ∈ B, f x) = (∑ x, f x) / B.card := by
  rw [Finset.expect_eq_sum_div_card]
  congr 1
  exact Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => hf x hx)

theorem expect_remainder (B C : Finset G) (f : G → ℝ)
    (hf : ∀ x, x ∉ B → f x = 0) :
    (𝔼 x ∈ B, remainder C f x) =
      (𝔼 x ∈ B, f x) - (C.card : ℝ) / B.card * (𝔼 x ∈ C, f x) := by
  have hsum := sum_remainder_add C f
  have hC : (C.card : ℝ) * (𝔼 x ∈ C, f x) = ∑ x ∈ C, f x := Finset.card_mul_expect C f
  rw [expect_eq_total_div B (remainder C f) (remainder_supported B C f hf), expect_eq_total_div B f hf]
  have hrem : (∑ x, remainder C f x) = (∑ x, f x) - ∑ x ∈ C, f x := by linarith
  rw [hrem, ← hC]
  ring

theorem positiveSupport_remainder_subset (C : Finset G) (f : G → ℝ) :
    positiveSupport (remainder C f) ⊆ positiveSupport f := by
  intro x hx
  have hpos : 0 < remainder C f x := (Finset.mem_filter.mp hx).2
  by_cases hxC : x ∈ C
  · simp [remainder, hxC] at hpos
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [remainder, hxC] using hpos⟩

theorem positiveSupport_remainder_card_lt (C : Finset G) (f : G → ℝ)
    (hmean : 0 < 𝔼 x ∈ C, f x) :
    (positiveSupport (remainder C f)).card < (positiveSupport f).card := by
  have hC : C.Nonempty := by
    by_contra h
    have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hmean
  obtain ⟨x, hx, hfx⟩ := Finset.exists_lt_of_lt_expect hC hmean
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨positiveSupport_remainder_subset C f, ?_⟩
  intro heq
  have hmem : x ∈ positiveSupport f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
  rw [← heq] at hmem
  have hpos : 0 < remainder C f x := (Finset.mem_filter.mp hmem).2
  simp only [remainder, hx, ite_true, lt_self_iff_false] at hpos

end Erdos3.Peeling

namespace Erdos3

open scoped BigOperators

namespace Peeling

theorem expect_slice_scale {G : Type*} [Fintype G] [DecidableEq G]
    (B D : Finset G) (f : G → ℝ) (hf : ∀ x, x ∉ B → f x = 0) :
    (𝔼 x ∈ B, slice D f x) = (D.card : ℝ) / B.card * (𝔼 x ∈ D, f x) := by
  have hs : ∀ x, x ∉ B → slice D f x = 0 := by
    intro x hx
    simp [slice, hf x hx]
  rw [expect_eq_total_div B (slice D f) hs, sum_slice, ← Finset.card_mul_expect D f]
  ring

end Peeling

namespace CellRefinement

variable {G : Type*} [AddCommGroup G]

noncomputable def bilinearIntegral (A B : Finset G) (a f g : G → ℝ) : ℝ :=
  𝔼 x ∈ A, 𝔼 y ∈ B, f x * g y * a (x + y)

theorem bilinearIntegral_swap (A B : Finset G) (a f g : G → ℝ) :
    bilinearIntegral A B a f g = bilinearIntegral B A a g f := by
  unfold bilinearIntegral
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro x _
  rw [add_comm x y, mul_comm (f x) (g y)]

theorem bilinearIntegral_le (A B : Finset G) (a f g : G → ℝ) {M : ℝ}
    (ha : ∀ x, a x ≤ M) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    bilinearIntegral A B a f g ≤ M * (𝔼 x ∈ A, f x) * (𝔼 y ∈ B, g y) := by
  calc
    _ ≤ 𝔼 x ∈ A, 𝔼 y ∈ B, f x * g y * M := by
      apply Finset.expect_le_expect
      intro x _
      apply Finset.expect_le_expect
      intro y _
      exact mul_le_mul_of_nonneg_left (ha _) (mul_nonneg (hf x) (hg y))
    _ = _ := by
      simp_rw [← Finset.expect_mul]
      rw [← Finset.expect_mul_expect]
      ring

variable [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem bilinearIntegral_peeling (A B D : Finset G) (a f g : G → ℝ) :
    bilinearIntegral A B a f g =
      bilinearIntegral A B a (Peeling.remainder D f) g +
        bilinearIntegral A B a (Peeling.slice D f) g := by
  unfold bilinearIntegral
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro y _
  rw [← add_mul, ← add_mul, Peeling.remainder_add_slice]

theorem bilinearIntegral_slice_scale (A B D : Finset G) (a f g : G → ℝ)
    (hf : ∀ x, x ∉ A → f x = 0) :
    bilinearIntegral A B a (Peeling.slice D f) g =
      (D.card : ℝ) / A.card * bilinearIntegral D B a f g := by
  have hs : ∀ x, x ∉ A → (𝔼 y ∈ B, f x * g y * a (x + y)) = 0 := by
    intro x hx
    simp [hf x hx]
  have hpoint (x : G) :
      (𝔼 y ∈ B, Peeling.slice D f x * g y * a (x + y)) =
        Peeling.slice D (fun x => 𝔼 y ∈ B, f x * g y * a (x + y)) x := by
    by_cases hx : x ∈ D <;> simp [Peeling.slice, hx]
  unfold bilinearIntegral
  simp_rw [hpoint]
  exact Peeling.expect_slice_scale A D _ hs

end CellRefinement
end Erdos3

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem convolution_nonneg (L : Finset G) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (t : G) :
    0 ≤ convolution L f g t :=
  div_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (hf x) (hg (t - x)))) (Nat.cast_nonneg _)

theorem convolution_le_of_mass (L : Finset G) (f g : G → ℝ) {M : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ M)
    (hmass : (∑ x, f x) / (L.card : ℝ) = 1) (t : G) : convolution L f g t ≤ M := by
  unfold convolution
  calc
    _ ≤ (∑ x, f x * M) / (L.card : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hg (t - x)) (hf x))
    _ = ((∑ x, f x) / (L.card : ℝ)) * M := by rw [← Finset.sum_mul]; ring
    _ = M := by rw [hmass, one_mul]

omit [AddCommGroup G] in
theorem normalized_mass_one (L : Finset G) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) {u : ℝ} (hu : 0 < u)
    (hmean : (𝔼 x ∈ L, f x) = u) : (∑ x, f x / u) / (L.card : ℝ) = 1 := by
  have hmass : (∑ x, f x) / (L.card : ℝ) = u := by
    rw [← Peeling.expect_eq_total_div L f hsupport]
    exact hmean
  rw [← Finset.sum_div]
  calc
    _ = ((∑ x, f x) / (L.card : ℝ)) / u := by ring
    _ = 1 := by rw [hmass, div_self hu.ne']

end Erdos3.LocalConvolution

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

inductive Chain (B : Finset G) (Admissible : Finset G → Prop) (K kappa : ℝ) :
    (G → ℝ) → (G → ℝ) → List (Finset G) → Prop
  | nil (f : G → ℝ) : Chain B Admissible K kappa f f []
  | step {f g : G → ℝ} {cs : List (Finset G)} (C : Finset G)
      (active : kappa ≤ 𝔼 x ∈ B, f x)
      (admissible : Admissible C)
      (concentrated : K * (𝔼 x ∈ B, f x) < 𝔼 x ∈ C, f x)
      (tail : Chain B Admissible K kappa (remainder C f) g cs) :
      Chain B Admissible K kappa f g (C :: cs)

namespace Chain

variable {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
  {f g : G → ℝ} {cs : List (Finset G)}

omit [Fintype G] in
theorem bounds (h : Chain B Admissible K kappa f g cs) :
    (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ g x ∧ g x ≤ f x := by
  induction h with
  | nil f => intro hf x; exact ⟨hf x, le_rfl⟩
  | @step f g cs C _ _ _ _ ih =>
    intro hf x
    obtain ⟨hg, hgf⟩ := ih (remainder_nonneg C f hf) x
    exact ⟨hg, hgf.trans (remainder_le C f hf x)⟩

omit [Fintype G] in
theorem supported (h : Chain B Admissible K kappa f g cs)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ B → f x = 0) :
    ∀ x, x ∉ B → g x = 0 := by
  intro x hx
  have hb := h.bounds hf x
  have hz := hsupport x hx
  linarith

omit [Fintype G] in
theorem admissible_mem (h : Chain B Admissible K kappa f g cs) : ∀ C ∈ cs, Admissible C := by
  induction h with
  | nil f => simp
  | step C _ hC _ _ ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · exact hC
    · exact ih D hD

theorem length_le_support (h : Chain B Admissible K kappa f g cs)
    (hK : 0 < K) (hkappa : 0 < kappa) : cs.length ≤ (positiveSupport f).card := by
  induction h with
  | nil f => simp
  | @step f g cs C hactive _ hconc _ ih =>
    have hu : 0 < 𝔼 x ∈ B, f x := hkappa.trans_le hactive
    have hC : 0 < 𝔼 x ∈ C, f x := (mul_pos hK hu).trans hconc
    have hdrop := positiveSupport_remainder_card_lt C f hC
    simp only [List.length_cons]
    omega

end Chain
end Erdos3.Peeling

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem exists_terminal_chain (B : Finset G) (Admissible : Finset G → Prop)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f : G → ℝ) :
    ∃ g cs, Chain B Admissible K kappa f g cs ∧
      ((𝔼 x ∈ B, g x) < kappa ∨ ∀ C, Admissible C → (𝔼 x ∈ C, g x) ≤ K * (𝔼 x ∈ B, g x)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ f : G → ℝ, (positiveSupport f).card = n →
      ∃ g cs, Chain B Admissible K kappa f g cs ∧
        ((𝔼 x ∈ B, g x) < kappa ∨ ∀ C, Admissible C → (𝔼 x ∈ C, g x) ≤ K * (𝔼 x ∈ B, g x)) by
    exact h _ f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hsize
    by_cases htiny : (𝔼 x ∈ B, f x) < kappa
    · exact ⟨f, [], Chain.nil f, Or.inl htiny⟩
    by_cases hfree : ∀ C, Admissible C → (𝔼 x ∈ C, f x) ≤ K * (𝔼 x ∈ B, f x)
    · exact ⟨f, [], Chain.nil f, Or.inr hfree⟩
    push Not at hfree
    obtain ⟨C, hC, hconc⟩ := hfree
    have hactive : kappa ≤ 𝔼 x ∈ B, f x := le_of_not_gt htiny
    have hmean : 0 < 𝔼 x ∈ C, f x := (mul_pos hK (hkappa.trans_le hactive)).trans hconc
    have hdrop : (positiveSupport (remainder C f)).card < n := by
      rw [← hsize]
      exact positiveSupport_remainder_card_lt C f hmean
    obtain ⟨g, cs, hchain, hterminal⟩ := ih _ hdrop (remainder C f) rfl
    exact ⟨g, C :: cs, Chain.step C hactive hC hconc hchain, hterminal⟩

end Erdos3.Peeling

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

theorem exists_natPolynomial_affine_budget (P : Polynomial ℕ) (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) ((A : ℝ) * (p + 1)) ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (P.comp (Polynomial.C A * (Polynomial.X + 1)))
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [Polynomial.eval₂_comp] using hbound p hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def relativeInductionBudgetPolynomial (b₀ c : ℕ) : ℕ → Polynomial ℕ
  | 0 => (Polynomial.X + 2) ^ b₀
  | q + 1 => (2 + (2 + Polynomial.X +
      (relativeInductionBudgetPolynomial b₀ c q).comp ((Polynomial.X + 2) ^ c)) ^ c) ^ c

@[simp] theorem relativeInductionBudgetPolynomial_eval_zero (b₀ c : ℕ) (p : ℝ) :
    (relativeInductionBudgetPolynomial b₀ c 0).eval₂ (Nat.castRingHom ℝ) p = (p + 2) ^ b₀ := by
  simp [relativeInductionBudgetPolynomial, Polynomial.eval₂_pow]

@[simp] theorem relativeInductionBudgetPolynomial_eval_succ (b₀ c q : ℕ) (p : ℝ) :
    (relativeInductionBudgetPolynomial b₀ c (q + 1)).eval₂ (Nat.castRingHom ℝ) p =
      (2 + (2 + p + (relativeInductionBudgetPolynomial b₀ c q).eval₂
        (Nat.castRingHom ℝ) ((p + 2) ^ c)) ^ c) ^ c := by
  simp only [relativeInductionBudgetPolynomial, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_X, Polynomial.eval₂_comp]

noncomputable def relativeInductionBudgetValue (b₀ c q : ℕ) (p : ℝ) : ℝ :=
  (relativeInductionBudgetPolynomial b₀ c q).eval₂ (Nat.castRingHom ℝ) p

@[simp] theorem relativeInductionBudgetValue_zero (b₀ c : ℕ) (p : ℝ) :
    relativeInductionBudgetValue b₀ c 0 p = (p + 2) ^ b₀ :=
  relativeInductionBudgetPolynomial_eval_zero b₀ c p

@[simp] theorem relativeInductionBudgetValue_succ (b₀ c q : ℕ) (p : ℝ) :
    relativeInductionBudgetValue b₀ c (q + 1) p =
      (2 + (2 + p + relativeInductionBudgetValue b₀ c q ((p + 2) ^ c)) ^ c) ^ c :=
  relativeInductionBudgetPolynomial_eval_succ b₀ c q p

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open AddChar Finset
open scoped BigOperators

namespace CyclicBohr

variable {N : ℕ} [NeZero N]

noncomputable def character (r : ZMod N) : AddChar (ZMod N) ℂ :=
  AddChar.zmodAddEquiv r

@[simp] lemma character_zero (r : ZMod N) : character r 0 = 1 := by
  exact AddChar.map_zero_eq_one _

@[simp] lemma character_add (r x y : ZMod N) :
    character r (x + y) = character r x * character r y := by
  exact AddChar.map_add_eq_mul _ _ _

@[simp] lemma norm_character (r x : ZMod N) : ‖character r x‖ = 1 := by
  simp [character]

lemma character_comm (r x : ZMod N) : character r x = character x r := by
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  change (↑(AddChar.zmod N (r : ZMod N) (x : ZMod N)) : ℂ) =
    ↑(AddChar.zmod N (x : ZMod N) (r : ZMod N))
  rw [AddChar.zmod_intCast, AddChar.zmod_intCast]
  congr 1
  ring_nf
  rfl

@[simp] lemma character_zero_index (x : ZMod N) : character 0 x = 1 := by
  rw [character_comm, character_zero]

@[simp] lemma character_add_index (r s x : ZMod N) :
    character (r + s) x = character r x * character s x := by
  rw [character_comm, character_add, character_comm x r, character_comm x s]

lemma norm_one_sub_mul_of_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖1 - a * b‖ ≤ ‖1 - a‖ + ‖1 - b‖ := by
  calc
    ‖1 - a * b‖ = ‖(1 - a) + a * (1 - b)‖ := by ring_nf
    _ ≤ ‖1 - a‖ + ‖a * (1 - b)‖ := norm_add_le _ _
    _ ≤ ‖1 - a‖ + ‖1 - b‖ := by
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

structure Set (N : ℕ) [NeZero N] where
  frequencies : Finset (ZMod N)
  radius : ℝ
  radius_nonneg : 0 ≤ radius

namespace Set

noncomputable def carrier (B : Set N) : Finset (ZMod N) :=
  Finset.univ.filter fun x ↦
    ∀ r ∈ B.frequencies, ‖1 - character r x‖ ≤ B.radius

instance : Membership (ZMod N) (Set N) := ⟨fun B x ↦ x ∈ B.carrier⟩

@[simp] lemma mem_carrier {B : Set N} {x : ZMod N} :
    x ∈ B.carrier ↔
      ∀ r ∈ B.frequencies, ‖1 - character r x‖ ≤ B.radius := by
  simp [carrier]

lemma mem_iff {B : Set N} {x : ZMod N} :
    x ∈ B ↔ ∀ r ∈ B.frequencies, ‖1 - character r x‖ ≤ B.radius :=
  mem_carrier

def rank (B : Set N) : ℕ := B.frequencies.card

def dilate (ρ : ℝ) (B : Set N) : Set N where
  frequencies := B.frequencies
  radius := |ρ| * B.radius
  radius_nonneg := mul_nonneg (abs_nonneg _) B.radius_nonneg

def ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) : Set N where
  frequencies := Γ
  radius := ρ
  radius_nonneg := hρ

def meet (B C : Set N) : Set N where
  frequencies := B.frequencies ∪ C.frequencies
  radius := min B.radius C.radius
  radius_nonneg := le_min B.radius_nonneg C.radius_nonneg

@[simp] lemma frequencies_ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ofFrequencies Γ ρ hρ).frequencies = Γ := rfl

@[simp] lemma radius_ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ofFrequencies Γ ρ hρ).radius = ρ := rfl

@[simp] lemma rank_ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ofFrequencies Γ ρ hρ).rank = Γ.card := rfl

@[simp] lemma frequencies_meet (B C : Set N) :
    (B.meet C).frequencies = B.frequencies ∪ C.frequencies := rfl

@[simp] lemma radius_meet (B C : Set N) :
    (B.meet C).radius = min B.radius C.radius := rfl

@[simp] lemma frequencies_dilate (ρ : ℝ) (B : Set N) :
    (B.dilate ρ).frequencies = B.frequencies := rfl

@[simp] lemma radius_dilate (ρ : ℝ) (B : Set N) :
    (B.dilate ρ).radius = |ρ| * B.radius := rfl

@[simp] lemma rank_dilate (ρ : ℝ) (B : Set N) :
    (B.dilate ρ).rank = B.rank := rfl

@[simp] lemma zero_mem (B : Set N) : (0 : ZMod N) ∈ B := by
  rw [mem_iff]
  intro r hr
  simp [B.radius_nonneg]

lemma carrier_nonempty (B : Set N) : B.carrier.Nonempty :=
  ⟨0, B.zero_mem⟩

lemma card_pos (B : Set N) : 0 < B.carrier.card :=
  Finset.card_pos.mpr B.carrier_nonempty

lemma neg_mem_iff (B : Set N) (x : ZMod N) : -x ∈ B ↔ x ∈ B := by
  rw [mem_iff, mem_iff]
  have hnorm (z : ℂ) : ‖1 - (starRingEnd ℂ) z‖ = ‖1 - z‖ := by
    simpa using (RCLike.norm_conj (1 - z))
  constructor
  · intro h r hr
    have hr' := h r hr
    rw [AddChar.map_neg_eq_conj, hnorm] at hr'
    exact hr'
  · intro h r hr
    rw [AddChar.map_neg_eq_conj, hnorm]
    exact h r hr

lemma add_mem_of_mem {B₁ B₂ B₃ : Set N}
    (hfreq₁ : B₃.frequencies ⊆ B₁.frequencies)
    (hfreq₂ : B₃.frequencies ⊆ B₂.frequencies)
    (hradius : B₁.radius + B₂.radius ≤ B₃.radius)
    {x y : ZMod N} (hx : x ∈ B₁) (hy : y ∈ B₂) : x + y ∈ B₃ := by
  rw [mem_iff] at hx hy ⊢
  intro r hr
  calc
    ‖1 - character r (x + y)‖ =
        ‖1 - character r x * character r y‖ := by rw [character_add]
    _ ≤ ‖1 - character r x‖ + ‖1 - character r y‖ :=
      norm_one_sub_mul_of_norm_le_one (by rw [norm_character])
    _ ≤ B₁.radius + B₂.radius := add_le_add (hx r (hfreq₁ hr)) (hy r (hfreq₂ hr))
    _ ≤ B₃.radius := hradius

lemma add_mem_dilate {B : Set N} {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    {x y : ZMod N} (hx : x ∈ B.dilate ρ) (hy : y ∈ B.dilate σ) :
    x + y ∈ B.dilate (ρ + σ) := by
  apply add_mem_of_mem (B₁ := B.dilate ρ) (B₂ := B.dilate σ)
      (B₃ := B.dilate (ρ + σ))
  · simp
  · simp
  · simp [abs_of_nonneg hρ, abs_of_nonneg hσ, abs_of_nonneg (add_nonneg hρ hσ), add_mul]
  · exact hx
  · exact hy

lemma sub_mem_dilate {B : Set N} {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    {x y : ZMod N} (hx : x ∈ B.dilate ρ) (hy : y ∈ B.dilate σ) :
    x - y ∈ B.dilate (ρ + σ) := by
  rw [sub_eq_add_neg]
  apply add_mem_dilate hρ hσ hx
  exact (B.dilate σ).neg_mem_iff y |>.2 hy

lemma carrier_mono {B₁ B₂ : Set N} (hfreq : B₂.frequencies ⊆ B₁.frequencies)
    (hradius : B₁.radius ≤ B₂.radius) : B₁.carrier ⊆ B₂.carrier := by
  intro x hx
  rw [mem_carrier] at hx ⊢
  intro r hr
  exact (hx r (hfreq hr)).trans hradius

lemma dilate_mono (B : Set N) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) :
    (B.dilate ρ).carrier ⊆ (B.dilate σ).carrier := by
  apply carrier_mono
  · simp
  · have hσ : 0 ≤ σ := hρ.trans hρσ
    simp only [radius_dilate, ge_iff_le]
    rw [abs_of_nonneg hρ, abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_right hρσ B.radius_nonneg

lemma carrier_eq_univ_of_two_le_radius (B : Set N) (hB : 2 ≤ B.radius) :
    B.carrier = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  rw [mem_carrier]
  intro r hr
  calc
    ‖1 - character r x‖ ≤ ‖(1 : ℂ)‖ + ‖character r x‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_character]; norm_num
    _ ≤ B.radius := hB

@[simp] lemma dilate_one (B : Set N) : B.dilate 1 = B := by
  cases B
  simp [dilate]

@[simp] lemma dilate_dilate (B : Set N) (s t : ℝ) :
    (B.dilate s).dilate t = B.dilate (t * s) := by
  cases B
  simp [dilate, abs_mul, mul_assoc]

end Set
end CyclicBohr
end Erdos3

end

section

namespace Erdos3

open AddChar Finset
open scoped BigOperators

namespace CyclicBohr

variable {N : ℕ} [NeZero N]

lemma norm_sub_le_abs_arg_sub_of_norm_eq_one {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ≤ |z.arg - w.arg| := by
  have hzexp : Complex.exp (z.arg * Complex.I) = z := by
    calc
      Complex.exp (z.arg * Complex.I) =
          ‖z‖ * Complex.exp (z.arg * Complex.I) := by simp [hz]
      _ = z := Complex.norm_mul_exp_arg_mul_I z
  have hwexp : Complex.exp (w.arg * Complex.I) = w := by
    calc
      Complex.exp (w.arg * Complex.I) =
          ‖w‖ * Complex.exp (w.arg * Complex.I) := by simp [hw]
      _ = w := Complex.norm_mul_exp_arg_mul_I w
  calc
    ‖z - w‖ =
        ‖Complex.exp (z.arg * Complex.I) - Complex.exp (w.arg * Complex.I)‖ := by
      rw [hzexp, hwexp]
    _ =
        ‖Complex.exp (w.arg * Complex.I) *
          (Complex.exp ((z.arg - w.arg) * Complex.I) - 1)‖ := by
      congr 1
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      ring
    _ = ‖Complex.exp ((z.arg - w.arg) * Complex.I) - 1‖ := by
      rw [norm_mul, Complex.norm_exp]
      simp
    _ ≤ |z.arg - w.arg| := by
      simpa [mul_comm, Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := z.arg - w.arg))

noncomputable def scaledArg (m : ℕ) (z : ℂ) : ℝ :=
  (z.arg + Real.pi) * m / (2 * Real.pi)

@[simp] lemma card_argumentCodeSpace (B : Set N) (m : ℕ) :
    Fintype.card ((r : ↥B.frequencies) → Fin (m + 1)) =
      (m + 1) ^ B.rank := by
  simp [Set.rank]

lemma norm_one_sub_character_sub (r x y : ZMod N) :
    ‖1 - character r (x - y)‖ = ‖character r x - character r y‖ := by
  have hy : character r y ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_character]; norm_num)
  rw [AddChar.map_sub_eq_div, one_sub_div hy, norm_div, norm_character]
  simp [norm_sub_rev]

lemma abs_arg_character_le_two_radius (B : Set N) {x r : ZMod N}
    (hx : x ∈ B) (hr : r ∈ B.frequencies) :
    |(character r x).arg| ≤ 2 * B.radius := by
  have hnorm := Set.mem_iff.mp hx r hr
  have hangle := Complex.angle_le_mul_norm_sub
    (norm_character r x) (by norm_num : ‖(1 : ℂ)‖ = 1)
  calc
    |(character r x).arg| = InnerProductGeometry.angle (character r x) 1 :=
      (Complex.angle_one_right (norm_ne_zero_iff.mp (by
        rw [norm_character]
        norm_num))).symm
    _ ≤ Real.pi / 2 * ‖character r x - 1‖ := hangle
    _ = Real.pi / 2 * ‖1 - character r x‖ := by rw [norm_sub_rev]
    _ ≤ Real.pi / 2 * B.radius :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ 2 * B.radius := by
      apply mul_le_mul_of_nonneg_right _ B.radius_nonneg
      linarith [Real.pi_lt_four]

noncomputable def localScaledArg (B : Set N) (z : ℂ) : ℝ :=
  2 * (z.arg + 2 * B.radius) / B.radius

lemma localScaledArg_nonneg (B : Set N) {x r : ZMod N}
    (hB : 0 < B.radius) (hx : x ∈ B) (hr : r ∈ B.frequencies) :
    0 ≤ localScaledArg B (character r x) := by
  have harg := abs_arg_character_le_two_radius B hx hr
  rw [abs_le] at harg
  unfold localScaledArg
  have hsum : 0 ≤ (character r x).arg + 2 * B.radius := by linarith [harg.1]
  exact div_nonneg (mul_nonneg (by norm_num) hsum) hB.le

lemma localScaledArg_le_eight (B : Set N) {x r : ZMod N}
    (hB : 0 < B.radius) (hx : x ∈ B) (hr : r ∈ B.frequencies) :
    localScaledArg B (character r x) ≤ 8 := by
  have harg := abs_arg_character_le_two_radius B hx hr
  rw [abs_le] at harg
  unfold localScaledArg
  rw [div_le_iff₀ hB]
  linarith

noncomputable def localArgBin (B : Set N) (hB : 0 < B.radius)
    (x : ↥B.carrier) (r : ↥B.frequencies) : Fin 9 :=
  ⟨⌊localScaledArg B (character r.1 x.1)⌋₊, by
    rw [Nat.floor_lt' (by norm_num : (9 : ℕ) ≠ 0)]
    exact (localScaledArg_le_eight B hB x.2 r.2).trans_lt (by norm_num)⟩

noncomputable def localArgumentCode (B : Set N) (hB : 0 < B.radius)
    (x : ↥B.carrier) : (r : ↥B.frequencies) → Fin 9 :=
  fun r ↦ localArgBin B hB x r

@[simp] lemma card_localArgumentCodeSpace (B : Set N) :
    Fintype.card ((r : ↥B.frequencies) → Fin 9) = 9 ^ B.rank := by
  simp [Set.rank]

lemma abs_localScaledArg_sub_lt_one_of_localArgBin_eq
    (B : Set N) (hB : 0 < B.radius) {x y : ↥B.carrier}
    {r : ↥B.frequencies}
    (hbin : localArgBin B hB x r = localArgBin B hB y r) :
    |localScaledArg B (character r.1 x.1) -
      localScaledArg B (character r.1 y.1)| < 1 := by
  have hfloor :
      ⌊localScaledArg B (character r.1 x.1)⌋₊ =
        ⌊localScaledArg B (character r.1 y.1)⌋₊ :=
    congrArg Fin.val hbin
  have hfloorR :
      (⌊localScaledArg B (character r.1 x.1)⌋₊ : ℝ) =
        ⌊localScaledArg B (character r.1 y.1)⌋₊ := by
    exact_mod_cast hfloor
  have hxlow :
      (⌊localScaledArg B (character r.1 x.1)⌋₊ : ℝ) ≤
        localScaledArg B (character r.1 x.1) :=
    Nat.floor_le (localScaledArg_nonneg B hB x.2 r.2)
  have hylow :
      (⌊localScaledArg B (character r.1 y.1)⌋₊ : ℝ) ≤
        localScaledArg B (character r.1 y.1) :=
    Nat.floor_le (localScaledArg_nonneg B hB y.2 r.2)
  have hxup := Nat.lt_floor_add_one
    (localScaledArg B (character r.1 x.1))
  have hyup := Nat.lt_floor_add_one
    (localScaledArg B (character r.1 y.1))
  rw [abs_lt]
  constructor <;> nlinarith

lemma abs_arg_sub_lt_half_radius_of_localArgBin_eq
    (B : Set N) (hB : 0 < B.radius) {x y : ↥B.carrier}
    {r : ↥B.frequencies}
    (hbin : localArgBin B hB x r = localArgBin B hB y r) :
    |(character r.1 x.1).arg - (character r.1 y.1).arg| < B.radius / 2 := by
  have h := abs_localScaledArg_sub_lt_one_of_localArgBin_eq B hB hbin
  have hscale :
      |localScaledArg B (character r.1 x.1) -
        localScaledArg B (character r.1 y.1)| =
      2 * |(character r.1 x.1).arg - (character r.1 y.1).arg| / B.radius := by
    have heq :
        localScaledArg B (character r.1 x.1) -
          localScaledArg B (character r.1 y.1) =
        2 * ((character r.1 x.1).arg - (character r.1 y.1).arg) /
          B.radius := by
      unfold localScaledArg
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos hB]
    norm_num
  rw [hscale] at h
  rw [div_lt_iff₀ hB] at h
  linarith

lemma sub_mem_half_dilate_of_localArgumentCode_eq
    (B : Set N) (hB : 0 < B.radius) {x y : ↥B.carrier}
    (hcode : localArgumentCode B hB x = localArgumentCode B hB y) :
    x.1 - y.1 ∈ B.dilate (1 / 2 : ℝ) := by
  rw [Set.mem_iff]
  intro r hr
  have hbin : localArgBin B hB x ⟨r, hr⟩ =
      localArgBin B hB y ⟨r, hr⟩ := congrFun hcode ⟨r, hr⟩
  calc
    ‖1 - character r (x.1 - y.1)‖ =
        ‖character r x.1 - character r y.1‖ :=
      norm_one_sub_character_sub r x.1 y.1
    _ ≤ |(character r x.1).arg - (character r y.1).arg| :=
      norm_sub_le_abs_arg_sub_of_norm_eq_one
        (norm_character r x.1) (norm_character r y.1)
    _ ≤ B.radius / 2 :=
      (abs_arg_sub_lt_half_radius_of_localArgBin_eq B hB hbin).le
    _ = (B.dilate (1 / 2 : ℝ)).radius := by
      simp [div_eq_mul_inv, mul_comm]

theorem card_carrier_le_nine_pow_rank_mul_card_half
    (B : Set N) (hB : 0 < B.radius) :
    B.carrier.card ≤ 9 ^ B.rank * (B.dilate (1 / 2 : ℝ)).carrier.card := by
  let Q := (r : ↥B.frequencies) → Fin 9
  let code : ↥B.carrier → Q := localArgumentCode B hB
  have hQ : Fintype.card Q = 9 ^ B.rank := by
    simpa [Q] using card_localArgumentCodeSpace B
  have hmain : Fintype.card ↥B.carrier ≤
      Fintype.card Q * (B.dilate (1 / 2 : ℝ)).carrier.card := by
    by_contra hbound
    rw [not_le] at hbound
    obtain ⟨q, hq⟩ :=
      Fintype.exists_lt_card_fiber_of_mul_lt_card (f := code) hbound
    let S : Finset ↥B.carrier := Finset.univ.filter fun x ↦ code x = q
    have hScard : (B.dilate (1 / 2 : ℝ)).carrier.card < S.card := by
      simpa [S] using hq
    have hSnonempty : S.Nonempty := Finset.card_pos.mp
      (lt_of_le_of_lt (Nat.zero_le _) hScard)
    obtain ⟨x₀, hx₀⟩ := hSnonempty
    let e : ↥B.carrier ↪ ZMod N :=
      ⟨fun x ↦ x.1 - x₀.1, by
        intro x y hxy
        apply Subtype.ext
        exact (Equiv.subRight x₀.1).injective hxy⟩
    have hmap : S.map e ⊆ (B.dilate (1 / 2 : ℝ)).carrier := by
      intro z hz
      rw [Finset.mem_map] at hz
      obtain ⟨x, hxS, rfl⟩ := hz
      have hcodex : code x = q := by simpa [S] using hxS
      have hcodex₀ : code x₀ = q := by simpa [S] using hx₀
      exact sub_mem_half_dilate_of_localArgumentCode_eq B hB
        (hcodex.trans hcodex₀.symm)
    have hle : S.card ≤ (B.dilate (1 / 2 : ℝ)).carrier.card := by
      calc
        S.card = (S.map e).card := (Finset.card_map e).symm
        _ ≤ (B.dilate (1 / 2 : ℝ)).carrier.card := Finset.card_le_card hmap
    omega
  rw [hQ] at hmain
  have hcardcoe : Fintype.card ↥B.carrier = B.carrier.card :=
    Fintype.card_coe B.carrier
  rw [hcardcoe] at hmain
  exact hmain

end CyclicBohr
end Erdos3

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators

variable {N : ℕ} [NeZero N]

@[simp] lemma character_neg_index (r x : ZMod N) :
    character (-r) x = (starRingEnd ℂ) (character r x) := by
  rw [character_comm, AddChar.map_neg_eq_conj, character_comm]

@[simp]
lemma norm_one_sub_character_neg_index (r x : ZMod N) :
    ‖1 - character (-r) x‖ = ‖1 - character r x‖ := by
  rw [character_neg_index]
  simpa using (RCLike.norm_conj (1 - character r x))

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr

open Finset
open scoped BigOperators

variable {N : ℕ} [NeZero N]

theorem card_two_le_nine_pow_three_rank_mul_card_quarter (B : Set N) (hB : 0 < B.radius) :
    (B.dilate 2).carrier.card ≤ 9 ^ (3 * B.rank) * (B.dilate (1 / 4)).carrier.card := by
  have h₂ := card_carrier_le_nine_pow_rank_mul_card_half (B.dilate 2)
    (show 0 < (B.dilate 2).radius by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hB)
  have h₁ := card_carrier_le_nine_pow_rank_mul_card_half B hB
  have hh := card_carrier_le_nine_pow_rank_mul_card_half (B.dilate (1 / 2))
    (show 0 < (B.dilate (1 / 2)).radius by simpa using mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hB)
  simp only [Set.rank_dilate, Set.dilate_dilate] at h₂ hh
  norm_num at h₂ hh
  calc
    _ ≤ 9 ^ B.rank * B.carrier.card := h₂
    _ ≤ 9 ^ B.rank * (9 ^ B.rank * (B.dilate (1 / 2)).carrier.card) := Nat.mul_le_mul_left _ h₁
    _ ≤ 9 ^ B.rank * (9 ^ B.rank * (9 ^ B.rank * (B.dilate (1 / 4)).carrier.card)) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
      congr 2
      omega

end Erdos3.CyclicBohr

end

section

namespace Erdos3.CyclicBohr

variable {N : ℕ} [NeZero N]

theorem card_le_dyadic_dilate (B : Set N) (hB : 0 < B.radius) (k : ℕ) :
    B.carrier.card ≤ 9 ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < (B.dilate ((1 / 2 : ℝ) ^ k)).radius := by
      simp only [Set.radius_dilate, abs_of_nonneg (pow_nonneg (by norm_num) _)]
      positivity
    have hh := card_carrier_le_nine_pow_rank_mul_card_half (B.dilate ((1 / 2 : ℝ) ^ k)) hpos
    have heq : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ, mul_comm]
    simp only [Set.rank_dilate, Set.dilate_dilate, heq] at hh
    calc
      _ ≤ 9 ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card := ih
      _ ≤ 9 ^ (k * B.rank) *
          (9 ^ B.rank * (B.dilate ((1 / 2 : ℝ) ^ (k + 1))).carrier.card) := Nat.mul_le_mul_left _ hh
      _ = _ := by simp only [Nat.add_mul, Nat.one_mul, pow_add, mul_assoc]

theorem relative_card_lower_bound (B : Set N) (hB : 0 < B.radius)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (r / 2) ^ (4 * B.rank) * (B.carrier.card : ℝ) ≤ (B.dilate r).carrier.card := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hr hr1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let k := n + 1
  have hk : (1 / 2 : ℝ) ^ k ≤ r := hn.le
  have hhalf : r / 2 ≤ (1 / 2 : ℝ) ^ k := by
    dsimp [k]
    rw [pow_succ]
    nlinarith
  have hd := card_le_dyadic_dilate B hB k
  have hdR : (B.carrier.card : ℝ) ≤
      (9 : ℝ) ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card := by exact_mod_cast hd
  have hcoef : ((1 / 2 : ℝ) ^ k) ^ (4 * B.rank) * 9 ^ (k * B.rank) ≤ 1 := by
    calc
      _ = ((1 / 2 : ℝ) ^ 4) ^ (k * B.rank) * 9 ^ (k * B.rank) := by
        congr 1
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ = ((1 / 2 : ℝ) ^ 4 * 9) ^ (k * B.rank) := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ ((1 / 2 : ℝ) ^ k) ^ (4 * B.rank) * B.carrier.card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhalf _) (Nat.cast_nonneg _)
    _ ≤ ((1 / 2 : ℝ) ^ k) ^ (4 * B.rank) *
        (9 ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card) :=
      mul_le_mul_of_nonneg_left hdR (by positivity)
    _ ≤ 1 * ((B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ ≤ (B.dilate r).carrier.card := by
      rw [one_mul]
      exact_mod_cast Finset.card_le_card (B.dilate_mono (pow_nonneg (by norm_num) _) hk)

end Erdos3.CyclicBohr

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def localizedAverageScale (rank : ℕ) (R epsilon : ℝ) : ℝ≥0 :=
  (min ((1 : ℝ) / (200 * (max rank 1 : ℕ)))
    (epsilon / (400 * (max rank 1 : ℕ) * (R + 1)))).toNNReal

theorem localizedAverageScale_spec (rank : ℕ) {R epsilon : ℝ}
    (hR : 0 ≤ R) (hepsilon : 0 < epsilon) :
    0 < localizedAverageScale rank R epsilon ∧
      localizedAverageScale rank R epsilon ≤ 1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      R * (400 * (max rank 1 : ℕ) * (localizedAverageScale rank R epsilon : ℝ)) ≤ epsilon := by
  let d : ℝ := (max rank 1 : ℕ)
  let r : ℝ := min (1 / (200 * d)) (epsilon / (400 * d * (R + 1)))
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hcast : (localizedAverageScale rank R epsilon : ℝ) = r := Real.coe_toNNReal r hr.le
  refine ⟨Real.toNNReal_pos.mpr hr, ?_, ?_⟩
  · apply NNReal.coe_le_coe.mp
    push_cast
    rw [hcast]
    have hdcast : max (rank : ℝ) 1 = d := by simp [d]
    rw [hdcast]
    have h : r ≤ 1 / (200 * d) := min_le_left _ _
    convert h using 1
    ring
  · rw [hcast]
    change R * (400 * d * r) ≤ epsilon
    have h : r * (400 * d * (R + 1)) ≤ epsilon :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_nonneg hr.le hd.le]

end Erdos3

end

section

namespace Erdos3

theorem localizedAverageScale_antitone_rank {R epsilon : ℝ}
    (hR : 0 ≤ R) (hepsilon : 0 ≤ epsilon) :
    Antitone (fun rank : ℕ => localizedAverageScale rank R epsilon) := by
  intro a b hab
  have hd : (max a 1 : ℕ) ≤ max b 1 := max_le_max hab le_rfl
  have hdR : ((max a 1 : ℕ) : ℝ) ≤ (max b 1 : ℕ) := by exact_mod_cast hd
  unfold localizedAverageScale
  apply Real.toNNReal_mono
  apply min_le_min
  · apply one_div_le_one_div_of_le (by positivity)
    gcongr
  · apply div_le_div_of_nonneg_left hepsilon (by positivity)
    gcongr

theorem localizedAverageScale_le_one (rank : ℕ) {R epsilon : ℝ}
    (hR : 0 ≤ R) (hepsilon : 0 < epsilon) :
    localizedAverageScale rank R epsilon ≤ 1 := by
  apply (localizedAverageScale_spec rank hR hepsilon).2.1.trans
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (show 1 ≤ 100 * (2 * max rank 1) by omega)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem localizedAverageScale_exp_lower (rank : ℕ) {W A E : ℝ}
    (hW : 0 ≤ W) (hWA : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    Real.exp (-((rank : ℝ) + A + E + 1600)) ≤
      (localizedAverageScale rank W (Real.exp (-E) / 2) : ℝ) := by
  let m : ℝ := (max rank 1 : ℕ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hmexp : m ≤ Real.exp (rank : ℝ) := by
    apply le_trans _ (Real.add_one_le_exp (rank : ℝ))
    dsimp [m]
    exact_mod_cast (show max rank 1 ≤ rank + 1 by omega)
  have hWexp : W + 1 ≤ 2 * Real.exp A := by
    linarith [Real.one_le_exp hA]
  have hden : 800 * m * (W + 1) ≤ Real.exp ((rank : ℝ) + A + 1600) := by
    calc
      _ ≤ 800 * Real.exp (rank : ℝ) * (2 * Real.exp A) := by gcongr
      _ = 1600 * Real.exp ((rank : ℝ) + A) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp 1600 * Real.exp ((rank : ℝ) + A) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith [Real.add_one_le_exp 1600]
      _ = Real.exp ((rank : ℝ) + A + 1600) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hscaled : Real.exp (-((rank : ℝ) + A + E + 1600)) *
      (800 * m * (W + 1)) ≤ Real.exp (-E) := by
    calc
      _ ≤ Real.exp (-((rank : ℝ) + A + E + 1600)) *
          Real.exp ((rank : ℝ) + A + 1600) :=
        mul_le_mul_of_nonneg_left hden (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmin : 0 ≤ min (1 / (200 * m)) ((Real.exp (-E) / 2) / (400 * m * (W + 1))) := by
    exact le_of_lt (lt_min (by positivity) (by positivity))
  change Real.exp (-((rank : ℝ) + A + E + 1600)) ≤
    ((min (1 / (200 * m)) ((Real.exp (-E) / 2) / (400 * m * (W + 1)))).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ hmin]
  apply le_min
  · apply (le_div_iff₀ (by positivity : 0 < 200 * m)).mpr
    have hsmall : 200 * m ≤ 800 * m * (W + 1) := by nlinarith
    exact (mul_le_mul_of_nonneg_left hsmall (Real.exp_nonneg _)).trans
      (hscaled.trans (Real.exp_le_one_iff.mpr (by linarith)))
  · rw [div_div, show 2 * (400 * m * (W + 1)) = 800 * m * (W + 1) by ring]
    exact (le_div_iff₀ (by positivity)).mpr hscaled

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem sum_le_local_sum_add_shell {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L U : Finset ι) (hLU : L ⊆ U) (f : ι → ℝ) {M : ℝ}
    (hsupport : ∀ x, x ∉ U → f x = 0) (hf : ∀ x, f x ≤ M) :
    (∑ x, f x) ≤ (∑ x ∈ L, f x) + M * ((U.card : ℝ) - L.card) := by
  have hpoint (x : ι) : f x ≤ (if x ∈ L then f x else 0) +
      M * ((if x ∈ U then 1 else 0) - (if x ∈ L then 1 else 0)) := by
    by_cases hxL : x ∈ L
    · simp [hxL, hLU hxL]
    · by_cases hxU : x ∈ U
      · simpa only [hxL, hxU, ite_false, ite_true, sub_zero, mul_one, zero_add] using hf x
      · simp [hxL, hxU, hsupport x hxU]
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset ι)) => hpoint x)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] using h

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Finset
open scoped BigOperators

theorem exists_regular_point_of_monotone
    (f : ℝ → ℝ) (hf : Monotone f)
    (hgrowth : f (5 / 4) - f (1 / 4) < 5) :
    ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ Set.Icc (1 / 4 : ℝ) (5 / 4),
        |f y - f x| ≤ 60 * |y - x| := by
  classical
  by_contra! hregular
  let Bad : Set (ℝ × ℝ) := {p |
    1 / 4 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 5 / 4 ∧
      60 * (p.2 - p.1) < f p.2 - f p.1}
  let center : (ℝ × ℝ) → ℝ := fun p ↦ (p.1 + p.2) / 2
  let radius : (ℝ × ℝ) → ℝ := fun p ↦ (p.2 - p.1) / 2
  have hradius_pos {p : ℝ × ℝ} (hp : p ∈ Bad) : 0 < radius p := by
    dsimp [Bad] at hp
    dsimp [radius]
    linarith
  have hradius_le (p : ℝ × ℝ) (hp : p ∈ Bad) : radius p ≤ 1 / 2 := by
    dsimp [Bad] at hp
    dsimp [radius]
    linarith
  obtain ⟨u, huBad, huDisjoint, huCover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      Bad center radius (1 / 2) hradius_le 5 (by norm_num)
  have hcentralCover : Set.Icc (1 / 2 : ℝ) 1 ⊆
      ⋃ b : ↥u, Metric.ball (center b.1) (6 * radius b.1) := by
    intro x hx
    obtain ⟨y, hybuf, hxy⟩ := hregular x hx
    let p : ℝ × ℝ := (min x y, max x y)
    have hpbuf : p ∈ Bad := by
      dsimp [Bad, p]
      have hxbuf : x ∈ Set.Icc (1 / 4 : ℝ) (5 / 4) := by
        constructor <;> linarith [hx.1, hx.2]
      rcases le_total x y with hle | hle
      · simp only [min_eq_left hle, max_eq_right hle]
        have habs : |f y - f x| = f y - f x :=
          abs_of_nonneg (sub_nonneg.mpr (hf hle))
        have hdist : |y - x| = y - x := abs_of_nonneg (sub_nonneg.mpr hle)
        rw [habs, hdist] at hxy
        exact ⟨hxbuf.1, lt_of_not_ge (fun heq ↦ by
          have : y = x := le_antisymm heq hle
          subst y
          norm_num at hxy), hybuf.2, hxy⟩
      · simp only [min_eq_right hle, max_eq_left hle]
        have habs : |f y - f x| = f x - f y := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr (hf hle))
        have hdist : |y - x| = x - y := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr hle)
        rw [habs, hdist] at hxy
        exact ⟨hybuf.1, lt_of_not_ge (fun heq ↦ by
          have : x = y := le_antisymm heq hle
          subst y
          norm_num at hxy), hxbuf.2, hxy⟩
    obtain ⟨b, hbu, hsub⟩ := huCover p hpbuf
    have hxp : x ∈ Metric.closedBall (center p) (radius p) := by
      rw [Real.closedBall_eq_Icc]
      dsimp [center, radius, p]
      constructor <;> rcases le_total x y with hle | hle <;>
        simp [hle] <;> linarith
    have hxb : x ∈ Metric.closedBall (center b) (5 * radius b) := hsub hxp
    rw [Metric.mem_closedBall] at hxb
    rw [Set.mem_iUnion]
    refine ⟨⟨b, hbu⟩, ?_⟩
    rw [Metric.mem_ball]
    have hbr : 0 < radius b := hradius_pos (huBad hbu)
    linarith
  obtain ⟨v, hvCover⟩ := isCompact_Icc.elim_finite_subcover
    (fun b : ↥u ↦ Metric.ball (center b.1) (6 * radius b.1))
    (fun _ ↦ Metric.isOpen_ball) hcentralCover
  have hv_nonempty : v.Nonempty := by
    by_contra hv
    rw [Finset.not_nonempty_iff_eq_empty] at hv
    simpa [hv] using hvCover (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 by norm_num)
  have hvolume : (1 / 2 : ℝ) ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
    have hm : MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) ≤
        MeasureTheory.volume (⋃ b ∈ v,
          Metric.ball (center b.1) (6 * radius b.1)) :=
      MeasureTheory.measure_mono hvCover
    have hright : 0 ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro b hb
      have := hradius_pos (huBad b.2)
      dsimp [radius] at this
      linarith
    rw [← ENNReal.ofReal_le_ofReal_iff hright]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) =
        MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) := by
      rw [Real.volume_Icc]
      norm_num
    rw [hhalf]
    calc
      MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) ≤
          MeasureTheory.volume (⋃ b ∈ v,
            Metric.ball (center b.1) (6 * radius b.1)) := hm
      _ ≤ ∑ b ∈ v, MeasureTheory.volume
          (Metric.ball (center b.1) (6 * radius b.1)) :=
        MeasureTheory.measure_biUnion_finset_le v _
      _ = ENNReal.ofReal (6 * ∑ b ∈ v, (b.1.2 - b.1.1)) := by
        simp only [Real.volume_ball]
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · congr 1
          simp only [radius]
          calc
            ∑ b ∈ v, 2 * (6 * ((b.1.2 - b.1.1) / 2)) =
                ∑ b ∈ v, 6 * (b.1.2 - b.1.1) := by
              apply Finset.sum_congr rfl
              intro b hb
              ring
            _ = 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
              rw [Finset.mul_sum]
        · intro b hb
          have := hradius_pos (huBad b.2)
          dsimp [radius] at this
          positivity
      _ = ENNReal.ofReal (6 * ∑ b ∈ v, (b.1.2 - b.1.1)) := rfl
  let e : ↥u ↪ (ℝ × ℝ) := ⟨Subtype.val, Subtype.val_injective⟩
  let F : Finset (ℝ × ℝ) := v.map e
  have hball (p : ℝ × ℝ) :
      Metric.closedBall (center p) (radius p) = Set.Icc p.1 p.2 := by
    rw [Real.closedBall_eq_Icc]
    dsimp [center, radius]
    congr <;> ring
  have hF_bounds : ∀ ⦃z⦄, z ∈ F →
      (1 / 4 : ℝ) ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 5 / 4 := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
    have hbad := huBad b.2
    dsimp [Bad] at hbad
    exact ⟨hbad.1, hbad.2.1.le, hbad.2.2.1⟩
  have hF_disjoint : (SetLike.coe F).PairwiseDisjoint
      (fun z ↦ Set.Icc z.1 z.2) := by
    intro z hz w hw hzw
    obtain ⟨bz, hbz, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨bw, hbw, rfl⟩ := Finset.mem_map.mp hw
    have hne : (bz : ℝ × ℝ) ≠ bw := by
      simpa [e] using hzw
    have hd := huDisjoint bz.2 bw.2 hne
    change Disjoint (Metric.closedBall (center bz) (radius bz))
      (Metric.closedBall (center bw) (radius bw)) at hd
    rw [hball, hball] at hd
    simpa [e] using hd
  have hsum_le : ∑ z ∈ F, (f z.2 - f z.1) ≤ f (5 / 4) - f (1 / 4) := by
    have htel := F.sum_intervalGapsWithin_add_sum_eq_sub rfl
      (a := (1 / 4 : ℝ)) (b := (5 / 4 : ℝ)) f
    calc
      ∑ z ∈ F, (f z.2 - f z.1) ≤ _ := by
        rw [le_add_iff_nonneg_left]
        apply Finset.sum_nonneg
        intro i hi
        apply sub_nonneg.mpr
        apply hf
        exact F.intervalGapsWithin_fst_le_snd rfl _ (by norm_num)
          hF_bounds hF_disjoint
      _ = f (5 / 4) - f (1 / 4) := htel
  have hbad_sum : 60 * ∑ b ∈ v, (b.1.2 - b.1.1) <
      ∑ z ∈ F, (f z.2 - f z.1) := by
    rw [Finset.sum_map]
    simp only [e, Function.Embedding.coeFn_mk]
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hv_nonempty
      (fun b hb ↦ (huBad b.2).2.2.2)
  linarith

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [DecidableEq G]

noncomputable def realUniformMass (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (A.card : ℝ)⁻¹ else 0

theorem realUniformMass_nonneg (A : Finset G) (x : G) : 0 ≤ realUniformMass A x := by
  unfold realUniformMass
  split_ifs <;> positivity

theorem sum_realUniformMass [Fintype G] {A : Finset G} (hA : A.Nonempty) :
    ∑ x, realUniformMass A x = 1 := by
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp [realUniformMass, hcard]

theorem uniformMass_translation_le_shell [Fintype G] [AddCommGroup G]
    (A I O : Finset G) (t : G)
    (hinner : ∀ x ∈ I, x ∈ A ∧ x - t ∈ A)
    (houter : ∀ x, x ∈ A ∨ x - t ∈ A → x ∈ O) :
    ∑ x, |realUniformMass A (x - t) - realUniformMass A x| ≤
      ((O.card : ℝ) - I.card) / A.card := by
  have hpoint (x : G) :
      |realUniformMass A (x - t) - realUniformMass A x| ≤
        (if x ∈ O then (A.card : ℝ)⁻¹ else 0) -
          (if x ∈ I then (A.card : ℝ)⁻¹ else 0) := by
    by_cases hi : x ∈ I
    · obtain ⟨ha, ht⟩ := hinner x hi
      have ho := houter x (Or.inl ha)
      simp [realUniformMass, hi, ho, ha, ht]
    · by_cases ha : x ∈ A <;> by_cases ht : x - t ∈ A
      · have ho := houter x (Or.inl ha)
        simp [realUniformMass, hi, ho, ha, ht]
      · have ho := houter x (Or.inl ha)
        simp [realUniformMass, hi, ho, ha, ht]
      · have ho := houter x (Or.inr ht)
        simp [realUniformMass, hi, ho, ha, ht]
      · simp only [realUniformMass, ha, ht, hi, ite_false, sub_zero, abs_zero]
        split_ifs <;> positivity
  calc
    _ ≤ ∑ x, ((if x ∈ O then (A.card : ℝ)⁻¹ else 0) -
        (if x ∈ I then (A.card : ℝ)⁻¹ else 0)) := Finset.sum_le_sum (fun x _ => hpoint x)
    _ = _ := by simp [Finset.sum_sub_distrib, div_eq_mul_inv, sub_mul]

end Erdos3

end

section

open Finset
open scoped BigOperators

namespace Erdos3

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def massConvolution (f g : G → ℝ) (x : G) : ℝ :=
  ∑ y : G, f y * g (x - y)

omit [AddCommGroup G] [Fintype G] in
@[simp]
theorem realUniformMass_apply_mem {A : Finset G} {x : G} (hx : x ∈ A) :
    realUniformMass A x = (#A : ℝ)⁻¹ := by
  simp [realUniformMass, hx]

omit [AddCommGroup G] [Fintype G] in
@[simp]
theorem realUniformMass_apply_not_mem {A : Finset G} {x : G} (hx : x ∉ A) :
    realUniformMass A x = 0 := by
  simp [realUniformMass, hx]

def convolutionPower (f : G → ℝ) : ℕ → G → ℝ
  | 0 => realUniformMass {0}
  | n + 1 => massConvolution (convolutionPower f n) f

@[simp] theorem convolutionPower_zero (f : G → ℝ) :
    convolutionPower f 0 = realUniformMass {0} := rfl

@[simp] theorem convolutionPower_succ (f : G → ℝ) (n : ℕ) :
    convolutionPower f (n + 1) =
      massConvolution (convolutionPower f n) f := rfl

end

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicBohr.Set

open Finset
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

def ndilate (B : Set N) (t : ℝ≥0) : Set N := B.dilate t

@[simp] theorem radius_ndilate (B : Set N) (t : ℝ≥0) :
    (B.ndilate t).radius = t * B.radius := by simp [ndilate]

@[simp] theorem rank_ndilate (B : Set N) (t : ℝ≥0) :
    (B.ndilate t).rank = B.rank := rfl

@[simp] theorem ndilate_one (B : Set N) : B.ndilate 1 = B := by simp [ndilate]

@[simp] theorem ndilate_ndilate (B : Set N) (s t : ℝ≥0) :
    (B.ndilate s).ndilate t = B.ndilate (t * s) := by simp [ndilate]

theorem carrier_ndilate_mono {B : Set N} {s t : ℝ≥0} (hst : s ≤ t) :
    (B.ndilate s).carrier ⊆ (B.ndilate t).carrier :=
  B.dilate_mono s.coe_nonneg (by exact_mod_cast hst)

def IsRankRegular (B : Set N) : Prop :=
  let d : ℕ := 2 * max B.rank 1
  ∀ kappa : ℝ≥0,
    kappa ≤ 1 / (100 * (d : ℝ≥0)) →
      (1 - 100 * (d : ℝ) * (kappa : ℝ)) * (B.carrier.card : ℝ) ≤
          ((B.ndilate (1 - kappa)).carrier.card : ℝ) ∧
      ((B.ndilate (1 + kappa)).carrier.card : ℝ) ≤
          (1 + 100 * (d : ℝ) * (kappa : ℝ)) * (B.carrier.card : ℝ)

theorem isRankRegular_ndilate_iff (B : Set N) (rho : ℝ≥0) :
    (B.ndilate rho).IsRankRegular ↔
      let d : ℕ := 2 * max B.rank 1
      ∀ kappa : ℝ≥0,
        kappa ≤ 1 / (100 * (d : ℝ≥0)) →
          (1 - 100 * (d : ℝ) * (kappa : ℝ)) *
                ((B.ndilate rho).carrier.card : ℝ) ≤
              ((B.ndilate ((1 - kappa) * rho)).carrier.card : ℝ) ∧
          ((B.ndilate ((1 + kappa) * rho)).carrier.card : ℝ) ≤
              (1 + 100 * (d : ℝ) * (kappa : ℝ)) *
                ((B.ndilate rho).carrier.card : ℝ) := by
  simp [IsRankRegular, mul_comm]

theorem log_card_growth_lt_five_mul_rank (B : Set N) (hB : 0 < B.radius) :
    Real.log ((B.ndilate (5 / 4)).carrier.card : ℝ) -
        Real.log ((B.ndilate (1 / 4)).carrier.card : ℝ) <
      5 * (2 * max B.rank 1 : ℕ) := by
  classical
  let d : ℕ := 2 * max B.rank 1
  have hcard : (B.ndilate (5 / 4)).carrier.card ≤
      9 ^ (3 * B.rank) * (B.ndilate (1 / 4)).carrier.card := by
    calc
      (B.ndilate (5 / 4)).carrier.card ≤ (B.ndilate 2).carrier.card :=
        Finset.card_le_card (carrier_ndilate_mono
          (show (5 / 4 : NNReal) ≤ 2 by
            rw [div_le_iff₀ (by norm_num : (0 : NNReal) < 4)]
            norm_num))
      _ ≤ 9 ^ (3 * B.rank) * (B.ndilate (1 / 4)).carrier.card :=
        by simpa [ndilate] using card_two_le_nine_pow_three_rank_mul_card_quarter B hB
  have hsmall_pos : (0 : ℝ) < (B.ndilate (1 / 4)).carrier.card := by
    exact_mod_cast (B.ndilate (1 / 4)).carrier_nonempty.card_pos
  have hlarge_pos : (0 : ℝ) < (B.ndilate (5 / 4)).carrier.card := by
    exact_mod_cast (B.ndilate (5 / 4)).carrier_nonempty.card_pos
  have hlog := Real.log_le_log hlarge_pos (show
      ((B.ndilate (5 / 4)).carrier.card : ℝ) ≤
        ((9 ^ (3 * B.rank) * (B.ndilate (1 / 4)).carrier.card : ℕ) : ℝ) by
      exact_mod_cast hcard)
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) hsmall_pos.ne',
    Real.log_pow] at hlog
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (show 0 < d by simp [d])
  have hlog9 : Real.log (9 : ℝ) < 10 / 3 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 9)
      (by norm_num : (9 : ℝ) ≤ 2 ^ 4)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]
  have hmain : (3 * B.rank : ℕ) * Real.log (9 : ℝ) < 5 * d := by
    have hpos : (0 : ℝ) < (max B.rank 1 : ℕ) := by positivity
    have hrank : (B.rank : ℝ) ≤ (max B.rank 1 : ℕ) := by exact_mod_cast le_max_left B.rank 1
    push_cast
    calc
      3 * (B.rank : ℝ) * Real.log 9 ≤ 3 * (max B.rank 1 : ℕ) * Real.log 9 := by gcongr
      _ < 3 * (max B.rank 1 : ℕ) * (10 / 3) := by gcongr
      _ = 5 * d := by dsimp [d]; push_cast; ring
  dsimp [d] at hmain ⊢
  linarith

noncomputable def normalizedLogCard (B : Set N) (s : ℝ) : ℝ :=
  Real.log ((B.ndilate s.toNNReal).carrier.card : ℝ) /
    (2 * max B.rank 1 : ℕ)

theorem normalizedLogCard_monotone (B : Set N) :
    Monotone B.normalizedLogCard := by
  intro s t hst
  dsimp [normalizedLogCard]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log
  · exact_mod_cast (B.ndilate s.toNNReal).carrier_nonempty.card_pos
  · exact_mod_cast Finset.card_le_card
      (carrier_ndilate_mono (B := B) (Real.toNNReal_mono hst))

theorem normalizedLogCard_buffer_growth (B : Set N) (hB : 0 < B.radius) :
    B.normalizedLogCard (5 / 4) - B.normalizedLogCard (1 / 4) < 5 := by
  classical
  have h := log_card_growth_lt_five_mul_rank B hB
  have hd : (0 : ℝ) < (2 * max B.rank 1 : ℕ) := by positivity
  have h54 : Real.toNNReal (5 / 4 : ℝ) = (5 / 4 : NNReal) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  have h14 : Real.toNNReal (1 / 4 : ℝ) = (1 / 4 : NNReal) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  dsimp [normalizedLogCard]
  rw [h54, h14]
  rw [div_sub_div_same]
  exact (div_lt_iff₀ hd).2 (by simpa [mul_comm] using h)

theorem exists_rankRegular_ndilate (B : Set N) (hB : 0 < B.radius) :
    ∃ rho : NNReal, 1 / 2 ≤ rho ∧ rho ≤ 1 ∧
      (B.ndilate rho).IsRankRegular := by
  classical
  let d : ℕ := 2 * max B.rank 1
  obtain ⟨r, hr, hlip⟩ := exists_regular_point_of_monotone
    B.normalizedLogCard (normalizedLogCard_monotone B)
      (normalizedLogCard_buffer_growth B hB)
  let rho : NNReal := r.toNNReal
  have hrho : (rho : ℝ) = r := Real.coe_toNNReal r (by linarith [hr.1])
  have hrho_half : (1 / 2 : NNReal) ≤ rho := by
    rw [← NNReal.coe_le_coe, hrho]
    norm_num
    exact hr.1
  have hrho_one : rho ≤ 1 := by
    rw [← NNReal.coe_le_coe, hrho]
    norm_num
    exact hr.2
  refine ⟨rho, hrho_half, hrho_one, ?_⟩
  rw [isRankRegular_ndilate_iff]
  dsimp only [rank_ndilate]
  intro kappa hkappa
  have hdposN : 0 < d := by simp [d]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hdposN
  have hkappa_one : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one]
    · exact_mod_cast (show 1 ≤ 100 * d by omega)
    · positivity
  have hkappa_real : (kappa : ℝ) ≤ 1 / (100 * (d : ℝ)) := by
    exact_mod_cast hkappa
  let sminus : NNReal := (1 - kappa) * rho
  let splus : NNReal := (1 + kappa) * rho
  have hkreal : (kappa : ℝ) ≤ 1 / 100 := by
    calc
      (kappa : ℝ) ≤ 1 / (100 * (d : ℝ)) := hkappa_real
      _ ≤ 1 / 100 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        have hd_one : (1 : ℝ) ≤ d := by
          exact_mod_cast (show 1 ≤ d by dsimp [d]; omega)
        nlinarith
  have hrho_real : (1 / 2 : ℝ) ≤ rho ∧ (rho : ℝ) ≤ 1 := by
    exact ⟨by exact_mod_cast hrho_half, by exact_mod_cast hrho_one⟩
  have hsminus_buf : (sminus : ℝ) ∈ _root_.Set.Icc (1 / 4 : ℝ) (5 / 4) := by
    dsimp [sminus]
    rw [NNReal.coe_sub hkappa_one]
    simp only [NNReal.coe_one]
    have hk_lower : (99 / 100 : ℝ) ≤ 1 - (kappa : ℝ) := by
      nlinarith
    constructor
    · calc
        (1 / 4 : ℝ) ≤ (99 / 100) * (1 / 2) := by norm_num
        _ ≤ (1 - (kappa : ℝ)) * (rho : ℝ) := by
          exact mul_le_mul hk_lower hrho_real.1 (by norm_num)
            (sub_nonneg.mpr (by exact_mod_cast hkappa_one))
    · calc
        (1 - (kappa : ℝ)) * (rho : ℝ) ≤ 1 * rho :=
          mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity)) (by positivity)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hrho_real.2 (by norm_num)
        _ ≤ 5 / 4 := by norm_num
  have hsplus_buf : (splus : ℝ) ∈ _root_.Set.Icc (1 / 4 : ℝ) (5 / 4) := by
    dsimp [splus]
    constructor <;> nlinarith
  have hdistminus : |(sminus : ℝ) - r| ≤ (kappa : ℝ) := by
    rw [← hrho]
    dsimp [sminus]
    rw [NNReal.coe_sub hkappa_one]
    simp only [NNReal.coe_one]
    have hrnonneg : (0 : ℝ) ≤ rho := by positivity
    rw [show (1 - (kappa : ℝ)) * (rho : ℝ) - rho = -(kappa * rho) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hrnonneg)]
    nlinarith [hrho_real.2]
  have hdistplus : |(splus : ℝ) - r| ≤ (kappa : ℝ) := by
    rw [← hrho]
    dsimp [splus]
    have hrnonneg : (0 : ℝ) ≤ rho := by positivity
    rw [show (1 + (kappa : ℝ)) * (rho : ℝ) - rho = kappa * rho by ring,
      abs_of_nonneg (mul_nonneg (by positivity) hrnonneg)]
    nlinarith [hrho_real.2]
  have hlipminus := hlip (sminus : ℝ) hsminus_buf
  have hlipplus := hlip (splus : ℝ) hsplus_buf
  simp only [normalizedLogCard, Real.toNNReal_coe,
    show r.toNNReal = rho by rfl] at hlipminus hlipplus
  change
    |Real.log ((B.ndilate sminus).carrier.card : ℝ) / d -
      Real.log ((B.ndilate rho).carrier.card : ℝ) / d| ≤
        60 * |(sminus : ℝ) - r| at hlipminus
  change
    |Real.log ((B.ndilate splus).carrier.card : ℝ) / d -
      Real.log ((B.ndilate rho).carrier.card : ℝ) / d| ≤
        60 * |(splus : ℝ) - r| at hlipplus
  rw [div_sub_div_same, abs_div, abs_of_pos hdpos] at hlipminus hlipplus
  have hlogminus :
      Real.log ((B.ndilate rho).carrier.card : ℝ) -
          Real.log ((B.ndilate sminus).carrier.card : ℝ) ≤
        60 * d * (kappa : ℝ) := by
    have habs := (div_le_iff₀ hdpos).mp hlipminus
    calc
      _ ≤ |Real.log ((B.ndilate sminus).carrier.card : ℝ) -
          Real.log ((B.ndilate rho).carrier.card : ℝ)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      _ ≤ 60 * |(sminus : ℝ) - r| * d := habs
      _ ≤ 60 * (kappa : ℝ) * d := by gcongr
      _ = 60 * d * (kappa : ℝ) := by ring
  have hlogplus :
      Real.log ((B.ndilate splus).carrier.card : ℝ) -
          Real.log ((B.ndilate rho).carrier.card : ℝ) ≤
        60 * d * (kappa : ℝ) := by
    have habs := (div_le_iff₀ hdpos).mp hlipplus
    calc
      _ ≤ |Real.log ((B.ndilate splus).carrier.card : ℝ) -
          Real.log ((B.ndilate rho).carrier.card : ℝ)| := le_abs_self _
      _ ≤ 60 * |(splus : ℝ) - r| * d := habs
      _ ≤ 60 * (kappa : ℝ) * d := by gcongr
      _ = 60 * d * (kappa : ℝ) := by ring
  let u : ℝ := 100 * d * (kappa : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    calc
      100 * (d : ℝ) * (kappa : ℝ) ≤
          100 * d * (1 / (100 * d)) := by gcongr
      _ = 1 := by field_simp
  have hslope : 60 * d * (kappa : ℝ) = (3 / 5 : ℝ) * u := by
    dsimp [u]
    ring
  constructor
  · change (1 - u) * ((B.ndilate rho).carrier.card : ℝ) ≤
      ((B.ndilate sminus).carrier.card : ℝ)
    by_cases hu : u = 1
    · rw [hu]
      norm_num
    · have hu_lt : u < 1 := lt_of_le_of_ne hu1 hu
      have honeu : 0 < 1 - u := sub_pos.mpr hu_lt
      have hcenter : (0 : ℝ) < (B.ndilate rho).carrier.card := by
        exact_mod_cast (B.ndilate rho).carrier_nonempty.card_pos
      have hinner : (0 : ℝ) < (B.ndilate sminus).carrier.card := by
        exact_mod_cast (B.ndilate sminus).carrier_nonempty.card_pos
      rw [← Real.log_le_log_iff (mul_pos honeu hcenter) hinner]
      rw [Real.log_mul (sub_ne_zero.mpr (Ne.symm hu)) hcenter.ne']
      have hlogone := Real.log_le_sub_one_of_pos honeu
      rw [hslope] at hlogminus
      nlinarith
  · change ((B.ndilate splus).carrier.card : ℝ) ≤
      (1 + u) * ((B.ndilate rho).carrier.card : ℝ)
    have hcenter : (0 : ℝ) < (B.ndilate rho).carrier.card := by
      exact_mod_cast (B.ndilate rho).carrier_nonempty.card_pos
    have houter : (0 : ℝ) < (B.ndilate splus).carrier.card := by
      exact_mod_cast (B.ndilate splus).carrier_nonempty.card_pos
    rw [← Real.log_le_log_iff houter (mul_pos (by linarith) hcenter)]
    rw [Real.log_mul (by linarith) hcenter.ne']
    have hlogone := Real.le_log_one_add_of_nonneg hu0
    have hfrac : (3 / 5 : ℝ) * u ≤ 2 * u / (u + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    rw [hslope] at hlogplus
    linarith

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem add_mem_ndilate {B : Set N} {r s : ℝ≥0} {x y : ZMod N}
    (hx : x ∈ B.ndilate r) (hy : y ∈ B.ndilate s) :
    x + y ∈ B.ndilate (r + s) := by
  simpa only [ndilate, NNReal.coe_add] using add_mem_dilate r.coe_nonneg s.coe_nonneg hx hy

theorem sub_mem_ndilate {B : Set N} {r s : ℝ≥0} {x y : ZMod N}
    (hx : x ∈ B.ndilate r) (hy : y ∈ B.ndilate s) :
    x - y ∈ B.ndilate (r + s) := by
  simpa only [ndilate, NNReal.coe_add] using sub_mem_dilate r.coe_nonneg s.coe_nonneg hx hy

theorem uniformMass_translation_le_shell (B : Set N) {kappa : ℝ≥0}
    (hkappa : kappa ≤ 1) {t : ZMod N} (ht : t ∈ B.ndilate kappa) :
    ∑ x : ZMod N, |realUniformMass B.carrier (x - t) - realUniformMass B.carrier x| ≤
      (((B.ndilate (1 + kappa)).carrier.card : ℝ) - (B.ndilate (1 - kappa)).carrier.card) /
        B.carrier.card := by
  apply Erdos3.uniformMass_translation_le_shell
  · intro x hx
    constructor
    · have h := carrier_ndilate_mono (B := B) (show 1 - kappa ≤ 1 from tsub_le_self) hx
      simpa only [ndilate_one] using h
    · have h := sub_mem_ndilate (B := B) hx ht
      simpa only [tsub_add_cancel_of_le hkappa, ndilate_one, mem_iff, mem_carrier] using h
  · intro x hx
    rcases hx with hx | hx
    · have h := carrier_ndilate_mono (B := B) (show (1 : ℝ≥0) ≤ 1 + kappa from le_self_add)
      apply h
      simpa only [ndilate_one] using hx
    · have h := add_mem_ndilate (B := B) (r := 1) (s := kappa)
        (x := x - t) (y := t) (by simpa only [ndilate_one, mem_iff, mem_carrier] using hx) ht
      simpa only [sub_add_cancel, mem_iff, mem_carrier] using h

theorem uniformMass_translation_le_of_rankRegular {B : Set N} (hreg : B.IsRankRegular)
    {kappa : ℝ≥0} (hkappa : kappa ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    {t : ZMod N} (ht : t ∈ B.ndilate kappa) :
    ∑ x : ZMod N, |realUniformMass B.carrier (x - t) - realUniformMass B.carrier x| ≤
      400 * ((max B.rank 1 : ℕ) : ℝ) * (kappa : ℝ) := by
  have hkappa_one : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one]
    · exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)
    · positivity
  have hcards := hreg kappa hkappa
  have hcenter : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.card_pos
  apply (uniformMass_translation_le_shell B hkappa_one ht).trans
  rw [div_le_iff₀ hcenter]
  push_cast at hcards ⊢
  nlinarith [hcards.1, hcards.2]

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem square_mean_le_local_add_boundary
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (C : Finset (ZMod N)) (hC : C.Nonempty) {kappa : ℝ≥0}
    (hCL : C ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) :
    (∑ x, (𝔼 c ∈ C, f (x + c)) ^ 2) / L.carrier.card ≤
      (𝔼 x ∈ L.carrier, (𝔼 c ∈ C, f (x + c)) ^ 2) +
        200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2 := by
  let g : ZMod N → ℝ := fun x => 𝔼 c ∈ C, f (x + c)
  let U := (L.ndilate (1 + kappa)).carrier
  have hLc : (0 : ℝ) < L.carrier.card := by exact_mod_cast L.card_pos
  have hg (x : ZMod N) : 0 ≤ g x ∧ g x ≤ M := by
    constructor
    · exact Finset.expect_nonneg (fun c _ => (hf (x + c)).1)
    · exact (Finset.expect_le_expect (fun c (_ : c ∈ C) => (hf (x + c)).2)).trans_eq
        (Finset.expect_const hC M)
  have hgU : ∀ x, x ∉ U → g x = 0 := by
    intro x hx
    apply Finset.expect_eq_zero
    intro c hc
    apply hsupport
    intro hxc
    have h₁ : x + c ∈ L.ndilate (1 : ℝ≥0) := by
      simpa only [CyclicBohr.Set.ndilate_one, CyclicBohr.Set.mem_iff,
        CyclicBohr.Set.mem_carrier] using hxc
    have h₂ := CyclicBohr.Set.sub_mem_ndilate h₁ (hCL hc)
    exact hx (by simpa only [U, add_sub_cancel_right, CyclicBohr.Set.mem_iff,
      CyclicBohr.Set.mem_carrier] using h₂)
  have hLU : L.carrier ⊆ U := by
    simpa only [CyclicBohr.Set.ndilate_one] using
      CyclicBohr.Set.carrier_ndilate_mono (B := L) (show (1 : ℝ≥0) ≤ 1 + kappa from le_self_add)
  have hshell : (U.card : ℝ) - L.carrier.card ≤
      (200 * (max L.rank 1 : ℕ) * (kappa : ℝ)) * L.carrier.card := by
    have h := (hL kappa hkappa).2
    change ((L.ndilate (1 + kappa)).carrier.card : ℝ) - L.carrier.card ≤ _
    push_cast at h ⊢
    nlinarith
  have hsum := sum_le_local_sum_add_shell L.carrier U hLU (fun x => g x ^ 2)
    (fun x hx => by rw [hgU x hx]; norm_num)
    (fun x => pow_le_pow_left₀ (hg x).1 (hg x).2 2)
  have herror : M ^ 2 * (((U.card : ℝ) - L.carrier.card) / L.carrier.card) ≤
      200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hLc).mpr hshell) (sq_nonneg M)
    nlinarith
  change (∑ x, g x ^ 2) / L.carrier.card ≤
    (𝔼 x ∈ L.carrier, g x ^ 2) + 200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2
  calc
    _ ≤ ((∑ x ∈ L.carrier, g x ^ 2) + M ^ 2 * ((U.card : ℝ) - L.carrier.card)) /
        L.carrier.card := div_le_div_of_nonneg_right hsum hLc.le
    _ = (𝔼 x ∈ L.carrier, g x ^ 2) +
        M ^ 2 * (((U.card : ℝ) - L.carrier.card) / L.carrier.card) := by
      rw [Finset.expect_eq_sum_div_card, add_div]
      ring
    _ ≤ _ := add_le_add le_rfl herror

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CyclicBohr.Set

open scoped NNReal

variable {N : ℕ} [NeZero N]

def whole : Set N := ofFrequencies {0} 1 (by norm_num)

@[simp] theorem rank_whole : (whole : Set N).rank = 1 := by simp [whole]

@[simp] theorem radius_whole : (whole : Set N).radius = 1 := rfl

@[simp] theorem carrier_whole : (whole : Set N).carrier = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  simp [whole, mem_carrier, ofFrequencies]

theorem exists_controlled_regular_subdilate (B : Set N) (hB : 0 < B.radius)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : Set N, C.frequencies = B.frequencies ∧ C.IsRankRegular ∧
      (r : ℝ) * B.radius / 2 ≤ C.radius ∧ C.radius ≤ r * B.radius ∧
      C.carrier ⊆ (B.ndilate r).carrier ∧
      ((r : ℝ) / 4) ^ (4 * B.rank) * (B.carrier.card : ℝ) ≤ C.carrier.card := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1R : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  have hB0 : 0 < (B.ndilate r).radius := by
    rw [radius_ndilate]
    exact mul_pos hrR hB
  obtain ⟨rho, hrho0, hrho1, hreg⟩ := exists_rankRegular_ndilate (B.ndilate r) hB0
  let C := (B.ndilate r).ndilate rho
  have hrho0R : (1 / 2 : ℝ) ≤ rho := by exact_mod_cast hrho0
  have hrho1R : (rho : ℝ) ≤ 1 := by exact_mod_cast hrho1
  have hC : C.radius = (rho : ℝ) * ((r : ℝ) * B.radius) := by simp only [C, radius_ndilate]
  refine ⟨C, rfl, hreg, ?_, ?_, ?_, ?_⟩
  · rw [hC]
    nlinarith [mul_nonneg hrR.le hB.le]
  · rw [hC]
    nlinarith [mul_nonneg hrR.le hB.le]
  · have h := carrier_ndilate_mono (B := B.ndilate r) hrho1
    simpa only [ndilate_one] using h
  · have hprod : 0 < (rho : ℝ) * r := mul_pos (by linarith) hrR
    have hprod1 : (rho : ℝ) * r ≤ 1 := by nlinarith
    have hvol := relative_card_lower_bound B hB hprod hprod1
    have hlower : (r : ℝ) / 4 ≤ ((rho : ℝ) * r) / 2 := by nlinarith
    have hcost := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show (0 : ℝ) ≤ r / 4 by positivity) hlower (4 * B.rank))
      (Nat.cast_nonneg B.carrier.card : (0 : ℝ) ≤ B.carrier.card)
    have hfull := hcost.trans hvol
    simpa only [C, ndilate, dilate_dilate] using hfull

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped NNReal

variable {N : ℕ} [NeZero N]

theorem carrier_eq_univ_of_rank_zero (B : Set N) (hB : B.rank = 0) :
    B.carrier = Finset.univ := by
  have hfreq : B.frequencies = ∅ := Finset.card_eq_zero.mp hB
  apply Finset.eq_univ_of_forall
  intro x
  simp [mem_carrier, hfreq]

@[simp] theorem carrier_ndilate_whole (t : ℝ≥0) :
    ((whole : Set N).ndilate t).carrier = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  simp [mem_carrier, whole, ndilate, ofFrequencies, dilate]

theorem isRankRegular_whole : (whole : Set N).IsRankRegular := by
  intro kappa _
  simp only [rank_whole, max_self, Nat.mul_one, Nat.cast_ofNat, carrier_whole,
    carrier_ndilate_whole]
  have hcard : (0 : ℝ) ≤ (Finset.univ : Finset (ZMod N)).card := Nat.cast_nonneg _
  constructor <;> nlinarith [mul_nonneg kappa.coe_nonneg hcard]

theorem exists_bounded_presentation (B : Set N) (hB : B.IsRankRegular)
    (hBpos : 0 < B.radius) {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d)
    {w : ℝ} (hw : w ≤ 1) (hwidth : w ≤ B.radius) :
    ∃ C : Set N, C.carrier = B.carrier ∧ C.IsRankRegular ∧
      0 < C.radius ∧ 1 ≤ C.rank ∧ C.rank ≤ d ∧ w ≤ C.radius ∧ C.radius ≤ 2 := by
  by_cases hwhole : B.rank = 0 ∨ 2 ≤ B.radius
  · have hcarrier : B.carrier = Finset.univ := hwhole.elim
      (carrier_eq_univ_of_rank_zero B) (carrier_eq_univ_of_two_le_radius B)
    refine ⟨whole, ?_, isRankRegular_whole, ?_, ?_, ?_, ?_, ?_⟩
    · rw [carrier_whole, hcarrier]
    · norm_num
    · norm_num
    · simpa only [rank_whole] using hd
    · simpa only [radius_whole] using hw
    · norm_num
  · push Not at hwhole
    exact ⟨B, rfl, hB, hBpos, by omega, hrank, hwidth, hwhole.2.le⟩

end Erdos3.CyclicBohr.Set

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem correlation_eq_sum_add (L : Finset G) (f g : G → ℝ) (a b : G) :
    correlation L f g (a - b) = (∑ x, f (x + a) * g (x + b)) / L.card := by
  rw [correlation_sub]
  congr 1
  apply Fintype.sum_equiv (Equiv.neg G)
  intro x
  simp [sub_eq_add_neg, add_comm]

theorem correlation_nonneg (L : Finset G) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (t : G) :
    0 ≤ correlation L f g t :=
  div_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (hf _) (hg _))) (by positivity)

theorem expect_local_sample_pair (L U : Finset G) (hL : L.Nonempty) (hU : U.Nonempty)
    (f : G → ℝ) (a b : G) {M : ℝ} (hM : 0 < M)
    (hsupport : ∀ x, x ∉ U → f (x + a) * f (x + b) = 0) :
    (𝔼 x : U, (f ((x : G) + a) / M) * (f ((x : G) + b) / M)) =
      ((L.card : ℝ) / ((U.card : ℝ) * M ^ 2)) * correlation L f f (a - b) := by
  have hLc : (L.card : ℝ) ≠ 0 := by exact_mod_cast hL.card_ne_zero
  have hUc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_ne_zero
  have hsum : (∑ x ∈ U, f (x + a) * f (x + b)) = ∑ x, f (x + a) * f (x + b) := by
    apply Finset.sum_subset (Finset.subset_univ U)
    intro x _ hx
    exact hsupport x hx
  rw [Fintype.expect_eq_sum_div_card,
    Finset.sum_coe_sort U (fun x : G => (f (x + a) / M) * (f (x + b) / M)), Fintype.card_coe]
  simp_rw [div_mul_div_comm, ← pow_two]
  rw [← Finset.sum_div, hsum, correlation_eq_sum_add]
  field_simp

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem correlation_self_le_sq (L : Finset G) (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) {M : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (t : G) : correlation L f f t ≤ M ^ 2 := by
  have hM : 0 ≤ M := (hf 0).1.trans (hf 0).2
  have hcard : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  unfold correlation
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ ∑ x : G, if x ∈ L then M ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ L
      · simp only [hx, ite_true]
        simpa only [pow_two] using mul_le_mul (hf (x + t)).2 (hf x).2 (hf x).1 hM
      · simp [hx, hsupport x hx]
    _ = _ := by simp [mul_comm]

theorem abs_correlation_self_pow_le (L : Finset G) (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) {M : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (t : G) (q : ℕ) :
    |correlation L f f t ^ q| ≤ M ^ (2 * q) := by
  have hcorr := correlation_nonneg L f f (fun x => (hf x).1) (fun x => (hf x).1) t
  rw [abs_of_nonneg (pow_nonneg hcorr q), pow_mul]
  exact pow_le_pow_left₀ hcorr (correlation_self_le_sq L hL f hsupport hf t) q

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem correlation_self_le_zero (L : Finset G) (f : G → ℝ) (t : G) :
    correlation L f f t ≤ correlation L f f 0 := by
  have hshift : (∑ x, f (x + t) ^ 2) = ∑ x, f x ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  have hsum : (∑ x, f (x + t) * f x) ≤ ∑ x, f x ^ 2 := by
    have h : (∑ x, 2 * (f (x + t) * f x)) ≤ ∑ x, (f (x + t) ^ 2 + f x ^ 2) :=
      Finset.sum_le_sum (fun x _ => by nlinarith [sq_nonneg (f (x + t) - f x)])
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift] at h
    linarith
  have h := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg L.card : (0 : ℝ) ≤ L.card)
  simpa only [correlation, add_zero, pow_two] using h

theorem correlation_average (L C : Finset G) (f : G → ℝ) (t : G) :
    correlation L (fun x => 𝔼 c ∈ C, f (x + c)) (fun x => 𝔼 c ∈ C, f (x + c)) t =
      𝔼 c ∈ C, 𝔼 d ∈ C, correlation L f f (t + c - d) := by
  change ((∑ x, (𝔼 c ∈ C, f ((x + t) + c)) * (𝔼 d ∈ C, f (x + d))) / L.card) = _
  simp_rw [Finset.expect_mul_expect, ← Finset.expect_sum_comm, Finset.expect_div]
  apply Finset.expect_congr rfl
  intro c _
  apply Finset.expect_congr rfl
  intro d _
  rw [correlation_eq_sum_add]
  simp only [add_assoc]

theorem opposite_average_correlation_le_square_mean (L C : Finset G) (f : G → ℝ) (t : G) :
    (𝔼 c ∈ C, 𝔼 d ∈ C, correlation L f f (t + c - d)) ≤
      (∑ x, (𝔼 c ∈ C, f (x + c)) ^ 2) / L.card := by
  rw [← correlation_average]
  have h := correlation_self_le_zero L (fun x => 𝔼 c ∈ C, f (x + c)) t
  simpa only [correlation, add_zero, pow_two] using h

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

open Finset
open scoped BigOperators

namespace Erdos3

noncomputable def realFinsetIndicator {G : Type*} (A : Finset G) (x : G) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem abs_sum_mul_sub_le {ι : Type*} [Fintype ι] (u v f : ι → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) :
    |(∑ x, u x * f x) - ∑ x, v x * f x| ≤ M * ∑ x, |u x - v x| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |u x * f x - v x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |u x - v x| * |f x| := by simp only [← sub_mul, abs_mul]
    _ ≤ ∑ x, |u x - v x| * M :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _))
    _ = M * ∑ x, |u x - v x| := by rw [← Finset.sum_mul]; ring

namespace LocalConvolution

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem correlation_swap (L : Finset G) (f g : G → ℝ) (t : G) :
    correlation L f g t = correlation L g f (-t) := by
  unfold correlation
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro x
  simp [mul_comm]

theorem correlation_sub_self (L : Finset G) (f g : G → ℝ) (t : G) :
    correlation L (fun x => f x - g x) (fun x => f x - g x) t =
      correlation L f f t - correlation L f g t - correlation L g f t + correlation L g g t := by
  unfold correlation
  simp_rw [sub_mul, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

variable [DecidableEq G]

omit [AddCommGroup G] [Fintype G] in
theorem indicator_div_card (L : Finset G) (x : G) :
    realFinsetIndicator L x / (L.card : ℝ) = realUniformMass L x := by
  by_cases hx : x ∈ L <;> simp [realFinsetIndicator, realUniformMass, hx, one_div]

omit [AddCommGroup G] in
theorem sum_uniformMass_mul_eq_one {L : Finset G} (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card) :
    ∑ x, realUniformMass L x * f x = 1 := by
  have hcard : (L.card : ℝ) ≠ 0 := by exact_mod_cast hL.card_pos.ne'
  have hpoint (x : G) : realUniformMass L x * f x = f x / L.card := by
    by_cases hx : x ∈ L
    · simp [realUniformMass, hx, div_eq_mul_inv, mul_comm]
    · simp [realUniformMass, hx, hsupport x hx]
  simp_rw [hpoint]
  rw [← Finset.sum_div, hsum, div_self hcard]

theorem correlation_indicator_left_eq (L : Finset G) (f : G → ℝ) (t : G) :
    correlation L (realFinsetIndicator L) f t = ∑ x, realUniformMass L (x + t) * f x := by
  rw [correlation, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← div_mul_eq_mul_div, indicator_div_card]

theorem correlation_indicator_right_eq (L : Finset G) (f : G → ℝ) (t : G) :
    correlation L f (realFinsetIndicator L) t = ∑ x, realUniformMass L (x - t) * f x := by
  rw [correlation_swap, correlation_indicator_left_eq]
  simp only [sub_eq_add_neg]

theorem convolution_indicator_eq (L : Finset G)
    (hsymm : ∀ x, -x ∈ L ↔ x ∈ L) (f : G → ℝ) (t : G) :
    convolution L (realFinsetIndicator L) f t = ∑ x, realUniformMass L (x - t) * f x := by
  rw [convolution, Finset.sum_div]
  apply Fintype.sum_equiv (Equiv.subLeft t)
  intro x
  have hindex : (t - x) - t = -x := by abel
  have hneg : realUniformMass L (-x) = realUniformMass L x := by
    simp [realUniformMass, hsymm x]
  simp only [Equiv.subLeft_apply, hindex, hneg]
  rw [← div_mul_eq_mul_div, indicator_div_card]

theorem correlation_indicator_right_sub_one_le {L : Finset G} (hL : L.Nonempty)
    (f : G → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) (t : G) :
    |correlation L f (realFinsetIndicator L) t - 1| ≤
      M * ∑ x, |realUniformMass L (x - t) - realUniformMass L x| := by
  rw [correlation_indicator_right_eq, ← sum_uniformMass_mul_eq_one hL f hsupport hsum]
  exact abs_sum_mul_sub_le _ _ _ hf

theorem convolution_indicator_sub_one_le {L : Finset G} (hL : L.Nonempty)
    (hsymm : ∀ x, -x ∈ L ↔ x ∈ L) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) (t : G) :
    |convolution L (realFinsetIndicator L) f t - 1| ≤
      M * ∑ x, |realUniformMass L (x - t) - realUniformMass L x| := by
  rw [convolution_indicator_eq L hsymm, ← sum_uniformMass_mul_eq_one hL f hsupport hsum]
  exact abs_sum_mul_sub_le _ _ _ hf

end LocalConvolution
end Erdos3

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem convolution_sub_left (L : Finset G) (f h g : G → ℝ) (t : G) :
    convolution L (fun x => f x - h x) g t = convolution L f g t - convolution L h g t := by
  unfold convolution
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, sub_div]

variable [DecidableEq G]

noncomputable def balancedFunction (L : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  f x - realFinsetIndicator L x

omit [AddCommGroup G] in
theorem normalized_cap_ge_one {L : Finset G} (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) : 1 ≤ M := by
  calc
    1 = ∑ x, realUniformMass L x * f x := (sum_uniformMass_mul_eq_one hL f hsupport hsum).symm
    _ ≤ ∑ x, realUniformMass L x * M := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf x)) (realUniformMass_nonneg L x)
    _ = M := by rw [← Finset.sum_mul, sum_realUniformMass hL, one_mul]

omit [DecidableEq G] in
theorem centered_convolution_error (L : Finset G) (f g : G → ℝ) (t : G) :
    (convolution L f g t - 1) - convolution L (balancedFunction L f) g t =
      convolution L (realFinsetIndicator L) g t - 1 := by
  unfold balancedFunction
  rw [convolution_sub_left]
  ring

omit [DecidableEq G] in
theorem centered_correlation_error_identity (L : Finset G) (f : G → ℝ) (t : G) :
    correlation L f f t - (1 + correlation L (balancedFunction L f) (balancedFunction L f) t) =
      (correlation L f (realFinsetIndicator L) t - 1) +
      (correlation L (realFinsetIndicator L) f t - 1) -
      (correlation L (realFinsetIndicator L) (realFinsetIndicator L) t - 1) := by
  unfold balancedFunction
  rw [correlation_sub_self]
  ring

theorem centered_correlation_error_le {L : Finset G} (hL : L.Nonempty) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ L → f x = 0) (hsum : ∑ x, f x = L.card)
    {M eta : ℝ} (hf : ∀ x, |f x| ≤ M) (heta : 0 ≤ eta) (t : G)
    (hTV : (∑ x, |realUniformMass L (x - t) - realUniformMass L x|) ≤ eta)
    (hTVneg : (∑ x, |realUniformMass L (x - (-t)) - realUniformMass L x|) ≤ eta) :
    |correlation L f f t - (1 + correlation L (balancedFunction L f) (balancedFunction L f) t)| ≤
      3 * M * eta := by
  have hM1 := normalized_cap_ge_one hL f hsupport hsum hf
  have hM : 0 ≤ M := by linarith
  have hright : |correlation L f (realFinsetIndicator L) t - 1| ≤ M * eta :=
    (correlation_indicator_right_sub_one_le hL f hsupport hsum hf t).trans
      (mul_le_mul_of_nonneg_left hTV hM)
  have hleft : |correlation L (realFinsetIndicator L) f t - 1| ≤ M * eta := by
    rw [correlation_swap]
    exact (correlation_indicator_right_sub_one_le hL f hsupport hsum hf (-t)).trans
      (mul_le_mul_of_nonneg_left hTVneg hM)
  have hIsupport : ∀ x, x ∉ L → realFinsetIndicator L x = 0 := by
    intro x hx
    simp [realFinsetIndicator, hx]
  have hIsum : ∑ x, realFinsetIndicator L x = L.card := by simp [realFinsetIndicator]
  have hIbound : ∀ x, |realFinsetIndicator L x| ≤ (1 : ℝ) := by
    intro x
    by_cases hx : x ∈ L <;> simp [realFinsetIndicator, hx]
  have hind : |correlation L (realFinsetIndicator L) (realFinsetIndicator L) t - 1| ≤ eta := by
    have h := correlation_indicator_right_sub_one_le hL (realFinsetIndicator L) hIsupport hIsum hIbound t
    exact (h.trans (mul_le_mul_of_nonneg_left hTV (by norm_num))).trans_eq (one_mul eta)
  rw [centered_correlation_error_identity]
  calc
    _ ≤ |correlation L f (realFinsetIndicator L) t - 1| +
        |correlation L (realFinsetIndicator L) f t - 1| +
        |correlation L (realFinsetIndicator L) (realFinsetIndicator L) t - 1| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ M * eta + M * eta + eta := add_le_add (add_le_add hright hleft) hind
    _ ≤ 3 * M * eta := by nlinarith [mul_le_mul_of_nonneg_right hM1 heta]

end Erdos3.LocalConvolution

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem sum_uniformMass_mul_eq_expect (S : Finset G) (f : G → ℝ) :
    (∑ x, realUniformMass S x * f x) = 𝔼 x ∈ S, f x := by
  rw [Finset.expect_eq_sum_div_card]
  simp only [realUniformMass, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [← Finset.mul_sum]
  ring

variable [AddCommGroup G]

theorem expect_add_eq_shift_mass (S : Finset G) (f : G → ℝ) (t : G) :
    (𝔼 x ∈ S, f (x + t)) = ∑ x, realUniformMass S (x - t) * f x := by
  rw [← sum_uniformMass_mul_eq_expect]
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro x
  simp

theorem abs_expect_add_sub_le (S : Finset G) (f : G → ℝ) (t : G)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |(𝔼 x ∈ S, f (x + t)) - 𝔼 x ∈ S, f x| ≤
      M * ∑ x, |realUniformMass S (x - t) - realUniformMass S x| := by
  rw [expect_add_eq_shift_mass, ← sum_uniformMass_mul_eq_expect]
  exact abs_sum_mul_sub_le _ _ f hf

end Erdos3

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

noncomputable def localMomentExponentFactor (delta : ℝ) : ℕ :=
  momentAmplificationFactor (delta ^ 2 / 8)

noncomputable def localMomentGain (delta : ℝ) : ℝ :=
  momentAmplificationGain (delta ^ 2 / 8) / 2

theorem localMomentExponentFactor_pos (delta : ℝ) : 0 < localMomentExponentFactor delta :=
  momentAmplificationFactor_pos _

theorem localMomentGain_pos (delta : ℝ) : 0 < localMomentGain delta :=
  div_pos (momentAmplificationGain_pos _) (by norm_num)

theorem localMomentGain_le_half (delta : ℝ) : localMomentGain delta ≤ 1 / 2 :=
  div_le_div_of_nonneg_right (momentAmplificationGain_le_one _) (by norm_num)

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem local_alternatives_of_boundary
    (L S : Finset G) (hS : S.Nonempty) (f g : G → ℝ)
    {delta : ℝ} (hdelta : 0 < delta) {m : ℕ} (hm : 0 < m)
    (hconverror : ∀ s ∈ S, ∀ t ∈ S,
      |convolution L (realFinsetIndicator L) g (s + t) - 1| ≤ delta / 2)
    (hcorrerror : ∀ s ∈ S, ∀ t ∈ S,
      |correlation L f f (s - t) -
        (1 + correlation L (balancedFunction L f) (balancedFunction L f) (s - t))| ≤
          localMomentGain delta) :
    sumLp S (fun x => convolution L f g x - 1) (2 * m) ≤ delta ∨
      ∃ h : G → ℝ, (h = f ∨ h = g) ∧ ∃ m' : ℕ,
        0 < m' ∧ m ≤ m' ∧ m' ≤ localMomentExponentFactor delta * m ∧
        1 + localMomentGain delta ≤ differenceLp S (correlation L h h) (2 * m') := by
  classical
  by_cases hflat : sumLp S (fun x => convolution L f g x - 1) (2 * m) ≤ delta
  · exact Or.inl hflat
  right
  have hflatgt := lt_of_not_ge hflat
  have hp : 0 < 2 * m := by omega
  have heven : Even (2 * m) := ⟨m, by omega⟩
  have hfactor := localMomentExponentFactor_pos delta
  have hgain := localMomentGain_pos delta
  have hgainhalf := localMomentGain_le_half delta
  let f₁ := balancedFunction L f
  have hcompare : sumLp S (fun x => convolution L f g x - 1) (2 * m) ≤
      sumLp S (convolution L f₁ g) (2 * m) + delta / 2 := by
    apply sumLp_le_of_uniform_error hS _ _ hp (by positivity)
    intro s hs t ht
    rw [centered_convolution_error]
    exact hconverror s hs t ht
  have hlargeConv : delta / 2 ≤ sumLp S (convolution L f₁ g) (2 * m) := by linarith
  by_cases hg : 2 ≤ differenceLp S (correlation L g g) (2 * m)
  · refine ⟨g, Or.inr rfl, m, hm, le_rfl, ?_, ?_⟩
    · nlinarith
    · exact (show 1 + localMomentGain delta ≤ 2 by linarith).trans hg
  have hCS := convolution_sumLp_sq_le L S f₁ g hm
  have hconvSq := pow_le_pow_left₀ (show 0 ≤ delta / 2 by positivity) hlargeConv 2
  have hprod := mul_le_mul_of_nonneg_left (le_of_not_ge hg)
    (differenceLp_nonneg S (correlation L f₁ f₁) (2 * m))
  have hlarge : delta ^ 2 / 8 ≤ differenceLp S (correlation L f₁ f₁) (2 * m) := by nlinarith
  have hbeta : 0 < delta ^ 2 / 8 := by positivity
  have hmom : ∀ k : ℕ, 0 ≤ 𝔼 x ∈ S ×ˢ S, correlation L f₁ f₁ (x.1 - x.2) ^ k := by
    intro k
    simpa only [Finset.expect_product, differenceMoment] using differenceMoment_self_nonneg L S f₁ k
  have hunbalance := finiteSetLp_unbalance (S ×ˢ S)
    (fun x => correlation L f₁ f₁ (x.1 - x.2)) hbeta hp heven hmom hlarge
  have hindex : momentAmplificationFactor (delta ^ 2 / 8) * (2 * m) =
      2 * (localMomentExponentFactor delta * m) := by
    unfold localMomentExponentFactor
    ring
  rw [hindex] at hunbalance
  change 1 + momentAmplificationGain (delta ^ 2 / 8) ≤
    differenceLp S (fun x => 1 + correlation L f₁ f₁ x) (2 * (localMomentExponentFactor delta * m)) at hunbalance
  have hm' : 0 < localMomentExponentFactor delta * m := Nat.mul_pos hfactor hm
  have htransfer := differenceLp_le_of_uniform_error hS
    (fun x => 1 + correlation L f₁ f₁ x) (correlation L f f)
    (show 0 < 2 * (localMomentExponentFactor delta * m) by omega) hgain.le
    (fun s hs t ht => by simpa only [f₁, abs_sub_comm] using hcorrerror s hs t ht)
  refine ⟨f, Or.inl rfl, localMomentExponentFactor delta * m, hm', ?_, le_rfl, ?_⟩
  · nlinarith
  unfold localMomentGain
  unfold localMomentGain at htransfer
  linarith

end Erdos3.LocalConvolution

end

section

namespace Erdos3

open scoped BigOperators

theorem abs_unit_weighted_mul_le {u v b M : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hb : |b| ≤ M) :
    |u * v * b| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg b).trans hb
  rw [abs_mul, abs_of_nonneg (mul_nonneg hu.1 hv.1)]
  exact (mul_le_mul_of_nonneg_left hb (mul_nonneg hu.1 hv.1)).trans
    ((mul_le_mul_of_nonneg_right
      ((mul_le_mul hu.2 hv.2 hv.1 (by norm_num)).trans_eq (one_mul 1)) hM).trans_eq (one_mul M))

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem abs_expect_pair_add_sub_le (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    (F : G → G → ℝ) (r s : G) {M etaA etaB : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x y, |F x y| ≤ M)
    (hAshift : (∑ x, |realUniformMass A (x - r) - realUniformMass A x|) ≤ etaA)
    (hBshift : (∑ y, |realUniformMass B (y - s) - realUniformMass B y|) ≤ etaB) :
    |(𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + s)) -
      𝔼 x ∈ A, 𝔼 y ∈ B, F x y| ≤ M * (etaA + etaB) := by
  have hfirst : |(𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + s)) -
      𝔼 x ∈ A, 𝔼 y ∈ B, F x (y + s)| ≤ M * etaA := by
    exact (abs_expect_add_sub_le A (fun x => 𝔼 y ∈ B, F x (y + s)) r
      (fun x => abs_expect_le_of_bound B hB _ (fun y _ => hF x (y + s)))).trans
        (mul_le_mul_of_nonneg_left hAshift hM)
  have hsecond : |(𝔼 x ∈ A, 𝔼 y ∈ B, F x (y + s)) -
      𝔼 x ∈ A, 𝔼 y ∈ B, F x y| ≤ M * etaB := by
    apply abs_expect_sub_expect_le A hA
    intro x _
    exact (abs_expect_add_sub_le B (F x) s (hF x)).trans
      (mul_le_mul_of_nonneg_left hBshift hM)
  calc
    _ ≤ |(𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + s)) -
          𝔼 x ∈ A, 𝔼 y ∈ B, F x (y + s)| +
        |(𝔼 x ∈ A, 𝔼 y ∈ B, F x (y + s)) -
          𝔼 x ∈ A, 𝔼 y ∈ B, F x y| := abs_sub_le _ _ _
    _ ≤ M * etaA + M * etaB := add_le_add hfirst hsecond
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem expect_neg_add_eq (L : Finset G) (hL : -L = L) (f : G → ℝ) (t : G) :
    (𝔼 x ∈ L, f (-x + t)) = 𝔼 x ∈ L, f (x + t) := by
  have h := Finset.expect_neg_index L (fun x => f (x + t))
  rw [hL] at h
  exact h.symm

theorem reflected_average_sub_le (L : Finset G) (hL : -L = L) (f : G → ℝ) (t : G)
    {M eta : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M)
    (hTV : (∑ x, |realUniformMass L (x - t) - realUniformMass L x|) ≤ eta) :
    (𝔼 x ∈ L, f x) - M * eta ≤ 𝔼 x ∈ L, f (-x + t) := by
  rw [expect_neg_add_eq L hL f t]
  have h := (abs_expect_add_sub_le L f t hf).trans (mul_le_mul_of_nonneg_left hTV hM)
  have hlower := (abs_le.mp h).1
  linarith

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def replacementIntegral (D Q C : Finset G) (a f g : G → ℝ) : ℝ :=
  𝔼 z ∈ Q, 𝔼 x ∈ D, 𝔼 t ∈ C, f x * g (z + t) * a (x + (z + t))

theorem replacementIntegral_weighted (D Q C : Finset G) (a f g : G → ℝ) :
    replacementIntegral D Q C a f g =
      𝔼 x ∈ D, f x * (𝔼 t ∈ C, 𝔼 z ∈ Q, g (z + t) * a (x + (z + t))) := by
  unfold replacementIntegral
  rw [Finset.expect_comm Q D]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_comm Q C]
  simp_rw [mul_assoc, ← Finset.mul_expect]

variable [DecidableEq G]

theorem replacementIntegral_eq_cells (D Q C : Finset G) (a f g : G → ℝ) :
    replacementIntegral D Q C a f g =
      𝔼 z ∈ Q, bilinearIntegral D (C.image (fun t => z + t)) a f g := by
  apply Finset.expect_congr rfl
  intro z _
  unfold bilinearIntegral
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]

variable [Fintype G]

theorem abs_replacementIntegral_sub_le (D Q C : Finset G) (hC : C.Nonempty)
    (a f g : G → ℝ) {M eta : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ D, 0 ≤ f x)
    (htest : ∀ x ∈ D, ∀ y, |g y * a (x + y)| ≤ M)
    (hTV : ∀ t ∈ C,
      (∑ y, |realUniformMass Q (y - t) - realUniformMass Q y|) ≤ eta) :
    |replacementIntegral D Q C a f g - bilinearIntegral D Q a f g| ≤
      M * eta * (𝔼 x ∈ D, f x) := by
  have hpoint (x : G) (hx : x ∈ D) :
      |(𝔼 t ∈ C, 𝔼 z ∈ Q, g (z + t) * a (x + (z + t))) -
        𝔼 z ∈ Q, g z * a (x + z)| ≤ M * eta := by
    calc
      _ = |(𝔼 t ∈ C, 𝔼 z ∈ Q, g (z + t) * a (x + (z + t))) -
          𝔼 _t ∈ C, 𝔼 z ∈ Q, g z * a (x + z)| := by
        rw [Finset.expect_const hC]
      _ ≤ M * eta := by
        apply abs_expect_sub_expect_le C hC
        intro t ht
        exact (abs_expect_add_sub_le Q (fun y => g y * a (x + y)) t (htest x hx)).trans
          (mul_le_mul_of_nonneg_left (hTV t ht) hM)
  rw [replacementIntegral_weighted]
  unfold bilinearIntegral
  simp_rw [mul_assoc, ← Finset.mul_expect]
  simpa only [mul_assoc] using abs_weighted_expect_sub_le D f _ _ hf hpoint

theorem abs_replacementIntegral_sub_le_of_unit_weights
    (D Q C : Finset G) (hD : D.Nonempty) (hC : C.Nonempty)
    (a f g : G → ℝ) {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (ha : ∀ x, |a x| ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hTV : ∀ t ∈ C,
      (∑ y, |realUniformMass Q (y - t) - realUniformMass Q y|) ≤ eta) :
    |replacementIntegral D Q C a f g - bilinearIntegral D Q a f g| ≤ M * eta := by
  have htest (x : G) (_hx : x ∈ D) (y : G) : |g y * a (x + y)| ≤ M := by
    rw [abs_mul, abs_of_nonneg (hg y).1]
    exact (mul_le_mul_of_nonneg_left (ha _) (hg y).1).trans
      ((mul_le_mul_of_nonneg_right (hg y).2 hM).trans_eq (one_mul M))
  have hmean : (𝔼 x ∈ D, f x) ≤ 1 :=
    (Finset.expect_le_expect (fun x (_ : x ∈ D) => (hf x).2)).trans_eq
      (Finset.expect_const hD 1)
  exact (abs_replacementIntegral_sub_le D Q C hC a f g hM
    (fun x _ => (hf x).1) htest hTV).trans
      ((mul_le_mul_of_nonneg_left hmean (mul_nonneg hM heta)).trans_eq (mul_one _))

theorem abs_slice_sub_replacement_le
    (A Q D C : Finset G) (hD : D.Nonempty) (hC : C.Nonempty)
    (a f g : G → ℝ) {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (ha : ∀ x, |a x| ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hsupport : ∀ x, x ∉ A → f x = 0)
    (hTV : ∀ t ∈ C,
      (∑ y, |realUniformMass Q (y - t) - realUniformMass Q y|) ≤ eta) :
    |bilinearIntegral A Q a (Peeling.slice D f) g -
      (D.card : ℝ) / A.card * replacementIntegral D Q C a f g| ≤
      (D.card : ℝ) / A.card * (M * eta) := by
  rw [bilinearIntegral_slice_scale A Q D a f g hsupport, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (D.card : ℝ) / A.card), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left
    (abs_replacementIntegral_sub_le_of_unit_weights D Q C hD hC a f g hM heta ha hf hg hTV)
    (by positivity)

end Erdos3.CellRefinement

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem smoothed_correlation_le_square_mean
    (L R C : Finset G) (hL : L.Nonempty) (hR : R.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0)
    {M eta : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hTV : ∀ c ∈ C, ∀ d ∈ C,
      (∑ x, |realUniformMass R (x - (c - d)) - realUniformMass R x|) ≤ eta)
    (z : G) :
    (𝔼 t ∈ R, correlation L f f (z + t)) ≤
      (∑ x, (𝔼 c ∈ C, f (x + c)) ^ 2) / L.card + M ^ 2 * eta := by
  have hbound (x : G) : |correlation L f f x| ≤ M ^ 2 := by
    simpa only [pow_one, Nat.mul_one] using abs_correlation_self_pow_le L hL f hsupport hf x 1
  have hshift (c : G) (hc : c ∈ C) (d : G) (hd : d ∈ C) :
      (𝔼 t ∈ R, correlation L f f (z + t)) - M ^ 2 * eta ≤
        𝔼 t ∈ R, correlation L f f (z + t + c - d) := by
    have h := (abs_expect_add_sub_le R (fun t => correlation L f f (z + t)) (c - d)
      (fun t => hbound (z + t))).trans (mul_le_mul_of_nonneg_left (hTV c hc d hd) (sq_nonneg M))
    have hlower := (abs_le.mp h).1
    have hindex (t : G) : z + (t + (c - d)) = z + t + c - d := by abel
    simp_rw [hindex] at hlower
    linarith
  have havg := Finset.expect_le_expect (fun c (hc : c ∈ C) =>
    Finset.expect_le_expect (fun d (hd : d ∈ C) => hshift c hc d hd))
  simp only [Finset.expect_const hC] at havg
  have hreorder :
      (𝔼 c ∈ C, 𝔼 d ∈ C, 𝔼 t ∈ R, correlation L f f (z + t + c - d)) =
        𝔼 t ∈ R, 𝔼 c ∈ C, 𝔼 d ∈ C, correlation L f f (z + t + c - d) := by
    calc
      _ = 𝔼 c ∈ C, 𝔼 t ∈ R, 𝔼 d ∈ C, correlation L f f (z + t + c - d) := by
        apply Finset.expect_congr rfl
        intro c _
        exact Finset.expect_comm C R _
      _ = _ := Finset.expect_comm C R _
  rw [hreorder] at havg
  have henergy := Finset.expect_le_expect (fun t (_ : t ∈ R) =>
    opposite_average_correlation_le_square_mean L C f (z + t))
  rw [Finset.expect_const hR] at henergy
  linarith

theorem triple_smoothed_correlation_le_square_mean
    (L A B R C : Finset G) (hL : L.Nonempty) (hA : A.Nonempty) (hB : B.Nonempty)
    (hR : R.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0)
    {M eta : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hTV : ∀ c ∈ C, ∀ d ∈ C,
      (∑ x, |realUniformMass R (x - (c - d)) - realUniformMass R x|) ≤ eta) :
    (𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R, correlation L f f (a - b + t)) ≤
      (∑ x, (𝔼 c ∈ C, f (x + c)) ^ 2) / L.card + M ^ 2 * eta := by
  have h := Finset.expect_le_expect (fun a (_ : a ∈ A) =>
    Finset.expect_le_expect (fun b (_ : b ∈ B) =>
      smoothed_correlation_le_square_mean L R C hL hR hC f hsupport hf hTV (a - b)))
  simpa only [Finset.expect_const hA, Finset.expect_const hB] using h

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem exists_translated_local_average
    (S T : Finset G) (hS : S.Nonempty) (hT : T.Nonempty) (f : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M)
    (hTV : ∀ t ∈ T, (∑ x, |realUniformMass S (x - t) - realUniformMass S x|) ≤ eta) :
    ∃ b ∈ S, (𝔼 a ∈ S, 𝔼 x ∈ S, f (a - x)) - M * eta ≤
      𝔼 a ∈ S, 𝔼 t ∈ T, f (a - (b + t)) := by
  have hsingle (a t : G) (ht : t ∈ T) :
      (𝔼 b ∈ S, f (a - b)) - M * eta ≤ 𝔼 b ∈ S, f (a - (b + t)) := by
    have h := (abs_expect_add_sub_le S (fun b => f (a - b)) t
      (fun b => hf (a - b))).trans (mul_le_mul_of_nonneg_left (hTV t ht) hM)
    have hlower := (abs_le.mp h).1
    linarith
  have hlocal (t : G) (ht : t ∈ T) :
      (𝔼 a ∈ S, 𝔼 b ∈ S, f (a - b)) - M * eta ≤
        𝔼 a ∈ S, 𝔼 b ∈ S, f (a - (b + t)) := by
    have h := Finset.expect_le_expect (fun a (_ : a ∈ S) => hsingle a t ht)
    simpa only [Finset.expect_sub_distrib, Finset.expect_const hS] using h
  have hglobal := Finset.expect_le_expect hlocal
  rw [Finset.expect_const hT] at hglobal
  have hreorder : (𝔼 t ∈ T, 𝔼 a ∈ S, 𝔼 b ∈ S, f (a - (b + t))) =
      𝔼 b ∈ S, 𝔼 a ∈ S, 𝔼 t ∈ T, f (a - (b + t)) := by
    calc
      _ = 𝔼 a ∈ S, 𝔼 b ∈ S, 𝔼 t ∈ T, f (a - (b + t)) := by
        rw [Finset.expect_comm T S]
        apply Finset.expect_congr rfl
        intro a _
        exact Finset.expect_comm T S _
      _ = _ := Finset.expect_comm S S _
  exact Finset.exists_le_of_le_expect hS (hglobal.trans_eq hreorder)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_localized_difference_average_at_scale (S : Set N)
    (hSpos : 0 < S.radius) (hSreg : S.IsRankRegular) (f : ZMod N → ℝ)
    {R epsilon : ℝ} (hR : 0 ≤ R) (hf : ∀ x, |f x| ≤ R) (hepsilon : 0 < epsilon)
    (kappa : ℝ≥0) (hkappa0 : 0 < kappa)
    (hscale : kappa ≤ localizedAverageScale S.rank R epsilon) :
    ∃ C : Set N, C.frequencies = S.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (kappa : ℝ) * S.radius / 2 ≤ C.radius ∧ C.radius ≤ kappa * S.radius ∧
      C.carrier ⊆ (S.ndilate kappa).carrier ∧
      ∃ b ∈ S.carrier, (𝔼 a ∈ S.carrier, 𝔼 x ∈ S.carrier, f (a - x)) - epsilon ≤
        𝔼 a ∈ S.carrier, 𝔼 t ∈ C.carrier, f (a - (b + t)) := by
  obtain ⟨_, hlimit, hbound⟩ := localizedAverageScale_spec S.rank hR hepsilon
  have hkappa := hscale.trans hlimit
  have hscaleR : (kappa : ℝ) ≤ localizedAverageScale S.rank R epsilon := by
    exact_mod_cast hscale
  have herror : R * (400 * (max S.rank 1 : ℕ) * (kappa : ℝ)) ≤ epsilon := by
    apply le_trans _ hbound
    gcongr
  have hkappa1 : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max S.rank 1) by omega)
  obtain ⟨C, hfreq, hreg, hlo, hhi, hsub, _⟩ :=
    S.exists_controlled_regular_subdilate hSpos kappa hkappa0 hkappa1
  have hkappaR : (0 : ℝ) < kappa := by exact_mod_cast hkappa0
  have hCpos : 0 < C.radius := (show 0 < (kappa : ℝ) * S.radius / 2 by positivity).trans_le hlo
  have hTV : ∀ t ∈ C.carrier,
      (∑ x, |realUniformMass S.carrier (x - t) - realUniformMass S.carrier x|) ≤
        400 * (max S.rank 1 : ℕ) * (kappa : ℝ) := by
    intro t ht
    exact uniformMass_translation_le_of_rankRegular hSreg hkappa (hsub ht)
  obtain ⟨b, hb, havg⟩ := exists_translated_local_average S.carrier C.carrier
    S.carrier_nonempty C.carrier_nonempty f hR hf hTV
  refine ⟨C, hfreq, hreg, hCpos, hlo, hhi, hsub, b, hb, ?_⟩
  linarith

end Erdos3.CyclicBohr.Set

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem good_pair_expect_ge {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (hA : A.Nonempty) (hB : B.Nonempty) (bad : ι → κ → Bool) {epsilon : ℝ}
    (hbad : (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) ≤
      epsilon * (A.card : ℝ) * B.card) :
    1 - epsilon ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, if bad a b then (0 : ℝ) else 1 := by
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hbadmean : (𝔼 a ∈ A, 𝔼 b ∈ B, if bad a b then (1 : ℝ) else 0) ≤ epsilon := by
    simp_rw [Finset.expect_eq_sum_div_card]
    rw [← Finset.sum_div, div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [hbad]
  have hpoint (a : ι) (b : κ) : (if bad a b then (0 : ℝ) else 1) =
      1 - (if bad a b then (1 : ℝ) else 0) := by
    cases bad a b <;> norm_num
  simp_rw [hpoint, Finset.expect_sub_distrib, Finset.expect_const hB, Finset.expect_const hA]
  linarith

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem rectangle_density_bounds {ι κ : Type*} {A S : Finset ι} {B T : Finset κ}
    (hAS : A ⊆ S) (hBT : B ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    {delta : ℝ} (hdelta : 0 < delta)
    (hprod : delta * (S.card : ℝ) * T.card ≤ (A.card : ℝ) * B.card) :
    A.Nonempty ∧ B.Nonempty ∧
      delta * (S.card : ℝ) ≤ A.card ∧ delta * (T.card : ℝ) ≤ B.card := by
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hAc : (0 : ℝ) ≤ A.card := by positivity
  have hBc : (0 : ℝ) ≤ B.card := by positivity
  have hASc : (A.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hAS
  have hBTc : (B.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hBT
  have hab : 0 < (A.card : ℝ) * B.card :=
    lt_of_lt_of_le (by positivity) hprod
  have ha : (0 : ℝ) < A.card := (mul_pos_iff.mp hab).resolve_right
    (fun h => (not_lt_of_ge hAc) h.1)
    |>.1
  have hb : (0 : ℝ) < B.card := (mul_pos_iff.mp hab).resolve_right
    (fun h => (not_lt_of_ge hAc) h.1)
    |>.2
  have hleft : delta * (S.card : ℝ) ≤ A.card := by
    apply (mul_le_mul_iff_left₀ hTc).mp
    nlinarith [mul_le_mul_of_nonneg_left hBTc hAc]
  have hright : delta * (T.card : ℝ) ≤ B.card := by
    apply (mul_le_mul_iff_left₀ hSc).mp
    nlinarith [mul_le_mul_of_nonneg_right hASc hBc]
  exact ⟨Finset.card_pos.mp (by exact_mod_cast ha),
    Finset.card_pos.mp (by exact_mod_cast hb), hleft, hright⟩

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_subset_sum_ge_weighted {ι : Type*} (S : Finset ι)
    (u f : ι → ℝ) (hu : ∀ a ∈ S, 0 ≤ u a ∧ u a ≤ 1) :
    ∃ A ⊆ S, (∑ a ∈ S, u a * f a) ≤ ∑ a ∈ A, f a := by
  classical
  refine ⟨S.filter (fun a => 0 ≤ f a), Finset.filter_subset _ _, ?_⟩
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hf : 0 ≤ f a
  · simpa only [hf, ite_true, one_mul] using mul_le_mul_of_nonneg_right (hu a ha).2 hf
  · simp only [hf, ite_false]
    exact mul_nonpos_of_nonneg_of_nonpos (hu a ha).1 (le_of_not_ge hf)

theorem exists_rectangle_sum_ge_weighted {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (w : ι → κ → ℝ)
    (hu : ∀ a ∈ S, 0 ≤ u a ∧ u a ≤ 1)
    (hv : ∀ b ∈ T, 0 ≤ v b ∧ v b ≤ 1) :
    ∃ A ⊆ S, ∃ B ⊆ T,
      (∑ a ∈ S, ∑ b ∈ T, u a * v b * w a b) ≤ ∑ a ∈ A, ∑ b ∈ B, w a b := by
  obtain ⟨A, hAS, hA⟩ := exists_subset_sum_ge_weighted S u
    (fun a => ∑ b ∈ T, v b * w a b) hu
  obtain ⟨B, hBT, hB⟩ := exists_subset_sum_ge_weighted T v
    (fun b => ∑ a ∈ A, w a b) hv
  refine ⟨A, hAS, B, hBT, ?_⟩
  calc
    _ = ∑ a ∈ S, u a * ∑ b ∈ T, v b * w a b := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ a ∈ A, ∑ b ∈ T, v b * w a b := hA
    _ = ∑ b ∈ T, v b * ∑ a ∈ A, w a b := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ b ∈ B, ∑ a ∈ A, w a b := hB
    _ = _ := Finset.sum_comm

end Erdos3

end

section

namespace Erdos3.WeightedSifting

open scoped BigOperators

variable {Ω ι κ : Type*}

noncomputable def sampleWeight (P : Ω → ι → ℝ) {q : ℕ} (t : Fin q → Ω) (a : ι) : ℝ :=
  ∏ i, P (t i) a

theorem sampleWeight_bounds (P : Ω → ι → ℝ) {q : ℕ} (t : Fin q → Ω) (a : ι)
    (hP : ∀ x, 0 ≤ P x a ∧ P x a ≤ 1) :
    0 ≤ sampleWeight P t a ∧ sampleWeight P t a ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun i _ => (hP (t i)).1)
  · exact Finset.prod_le_one (fun i _ => (hP (t i)).1) (fun i _ => (hP (t i)).2)

variable [Fintype Ω]

theorem expect_sampleWeight_mul (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ)
    (q : ℕ) (a : ι) (b : κ) :
    (𝔼 t : Fin q → Ω, sampleWeight P t a * sampleWeight Q t b) =
      (𝔼 x : Ω, P x a * Q x b) ^ q := by
  simpa only [sampleWeight, ← Finset.prod_mul_distrib, Fintype.piFinset_univ] using
    (Finset.expect_pow Finset.univ (fun x => P x a * Q x b) q).symm

theorem expect_sample_score (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ)
    (q : ℕ) (S : Finset ι) (T : Finset κ) (w : ι → κ → ℝ) :
    (𝔼 t : Fin q → Ω, ∑ a ∈ S, ∑ b ∈ T,
      sampleWeight P t a * sampleWeight Q t b * w a b) =
      ∑ a ∈ S, ∑ b ∈ T, (𝔼 x : Ω, P x a * Q x b) ^ q * w a b := by
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.expect_mul, expect_sampleWeight_mul]

theorem exists_rectangle_score_ge [Nonempty Ω]
    (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ) (q : ℕ)
    (S : Finset ι) (T : Finset κ) (w : ι → κ → ℝ)
    (hP : ∀ x, ∀ a ∈ S, 0 ≤ P x a ∧ P x a ≤ 1)
    (hQ : ∀ x, ∀ b ∈ T, 0 ≤ Q x b ∧ Q x b ≤ 1) :
    ∃ A ⊆ S, ∃ B ⊆ T,
      (∑ a ∈ S, ∑ b ∈ T, (𝔼 x : Ω, P x a * Q x b) ^ q * w a b) ≤
        ∑ a ∈ A, ∑ b ∈ B, w a b := by
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_le_expect
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin q → Ω)).Nonempty)
    (le_of_eq (expect_sample_score P Q q S T w).symm)
  obtain ⟨A, hAS, B, hBT, hAB⟩ := exists_rectangle_sum_ge_weighted S T
    (sampleWeight P t) (sampleWeight Q t) w
    (fun a ha => sampleWeight_bounds P t a (fun x => hP x a ha))
    (fun b hb => sampleWeight_bounds Q t b (fun x => hQ x b hb))
  exact ⟨A, hAS, B, hBT, ht.trans hAB⟩

end Erdos3.WeightedSifting

end

section

namespace Erdos3.WeightedSifting

open scoped BigOperators

variable {Ω ι κ : Type*} [Fintype Ω] [Nonempty Ω]

theorem exists_dense_rectangle_of_score
    (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ) (q : ℕ)
    (S : Finset ι) (T : Finset κ) (hS : S.Nonempty) (hT : T.Nonempty)
    (bad : ι → κ → Bool)
    (hP : ∀ x, ∀ a ∈ S, 0 ≤ P x a ∧ P x a ≤ 1)
    (hQ : ∀ x, ∀ b ∈ T, 0 ≤ Q x b ∧ Q x b ≤ 1)
    {delta epsilon : ℝ} (hdelta : 0 < delta) (hepsilon : 0 < epsilon)
    (hscore : delta * (S.card : ℝ) * T.card ≤
      ∑ a ∈ S, ∑ b ∈ T, (𝔼 x : Ω, P x a * Q x b) ^ q *
        (1 - (if bad a b then 1 else 0) / epsilon)) :
    ∃ A ⊆ S, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      delta * (S.card : ℝ) ≤ A.card ∧ delta * (T.card : ℝ) ≤ B.card ∧
      (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) ≤
        epsilon * (A.card : ℝ) * B.card := by
  obtain ⟨A, hAS, B, hBT, hAB⟩ := exists_rectangle_score_ge P Q q S T
    (fun a b => 1 - (if bad a b then 1 else 0) / epsilon) hP hQ
  have hsum : (∑ a ∈ A, ∑ b ∈ B, (1 - (if bad a b then (1 : ℝ) else 0) / epsilon)) =
      (A.card : ℝ) * B.card -
        (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) / epsilon := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_div]
  have hscoreAB := hscore.trans hAB
  rw [hsum] at hscoreAB
  have hbad0 : 0 ≤ ∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0 := by positivity
  have hprod : delta * (S.card : ℝ) * T.card ≤ (A.card : ℝ) * B.card := by
    linarith [div_nonneg hbad0 hepsilon.le]
  obtain ⟨hA, hB, hAdensity, hBdensity⟩ := rectangle_density_bounds hAS hBT hS hT hdelta hprod
  refine ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, ?_⟩
  have hdiv : (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) / epsilon ≤
      (A.card : ℝ) * B.card := by
    have : 0 ≤ delta * (S.card : ℝ) * T.card := by positivity
    linarith
  have h := (div_le_iff₀ hepsilon).mp hdiv
  nlinarith

theorem exists_dense_rectangle_of_moments
    (P : Ω → ι → ℝ) (Q : Ω → κ → ℝ) (q : ℕ)
    (S : Finset ι) (T : Finset κ) (hS : S.Nonempty) (hT : T.Nonempty)
    (bad : ι → κ → Bool)
    (hP : ∀ x, ∀ a ∈ S, 0 ≤ P x a ∧ P x a ≤ 1)
    (hQ : ∀ x, ∀ b ∈ T, 0 ≤ Q x b ∧ Q x b ≤ 1)
    {mu epsilon : ℝ} (hmu : 0 < mu) (hepsilon : 0 < epsilon)
    (htotal : mu * (S.card : ℝ) * T.card ≤
      ∑ a ∈ S, ∑ b ∈ T, (𝔼 x : Ω, P x a * Q x b) ^ q)
    (hbad : (∑ a ∈ S, ∑ b ∈ T,
      if bad a b then (𝔼 x : Ω, P x a * Q x b) ^ q else 0) ≤
        epsilon / 2 * mu * (S.card : ℝ) * T.card) :
    ∃ A ⊆ S, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      mu / 2 * (S.card : ℝ) ≤ A.card ∧ mu / 2 * (T.card : ℝ) ≤ B.card ∧
      (∑ a ∈ A, ∑ b ∈ B, if bad a b then (1 : ℝ) else 0) ≤
        epsilon * (A.card : ℝ) * B.card := by
  apply exists_dense_rectangle_of_score P Q q S T hS hT bad hP hQ (by positivity) hepsilon
  have hpoint (a : ι) (b : κ) :
      (𝔼 x : Ω, P x a * Q x b) ^ q * (1 - (if bad a b then 1 else 0) / epsilon) =
        (𝔼 x : Ω, P x a * Q x b) ^ q -
          (if bad a b then (𝔼 x : Ω, P x a * Q x b) ^ q else 0) / epsilon := by
    split_ifs <;> ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hbad' : (∑ a ∈ S, ∑ b ∈ T,
      if bad a b then (𝔼 x : Ω, P x a * Q x b) ^ q else 0) / epsilon ≤
        mu / 2 * (S.card : ℝ) * T.card := by
    apply (div_le_iff₀ hepsilon).mpr
    nlinarith [hbad]
  linarith

end Erdos3.WeightedSifting

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem exists_dense_sets_of_correlation_moment
    (L U S T K : Finset G) (hL : L.Nonempty) (hU : U.Nonempty)
    (hS : S.Nonempty) (hT : T.Nonempty) (f : G → ℝ)
    {M alpha threshold epsilon : ℝ} (hM : 0 < M) (halpha : 0 < alpha)
    (hthreshold : 0 ≤ threshold) (hepsilon : 0 < epsilon)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hsupport : ∀ a ∈ S, ∀ b ∈ T, ∀ x, x ∉ U → f (x + a) * f (x + b) = 0)
    (q : ℕ)
    (hmoment : alpha ^ q ≤ 𝔼 a ∈ S, 𝔼 b ∈ T, correlation L f f (a - b) ^ q)
    (hbad : ∀ a ∈ S, ∀ b ∈ T, a - b ∉ K → correlation L f f (a - b) ≤ threshold)
    (hseparation : threshold ^ q ≤ epsilon / 2 * alpha ^ q) :
    ∃ A ⊆ S, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      (((L.card : ℝ) / ((U.card : ℝ) * M ^ 2) * alpha) ^ q / 2) * S.card ≤ A.card ∧
      (((L.card : ℝ) / ((U.card : ℝ) * M ^ 2) * alpha) ^ q / 2) * T.card ≤ B.card ∧
      1 - epsilon ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, if a - b ∈ K then (1 : ℝ) else 0 := by
  classical
  let : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  let P : U → G → ℝ := fun x a => f ((x : G) + a) / M
  let beta : ℝ := (L.card : ℝ) / ((U.card : ℝ) * M ^ 2)
  let bad : G → G → Bool := fun a b => decide (a - b ∉ K)
  have hLc : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hbeta : 0 < beta := by dsimp [beta]; positivity
  have hP (x : U) (a : G) : 0 ≤ P x a ∧ P x a ≤ 1 := by
    exact ⟨div_nonneg (hf _).1 hM.le, (div_le_one hM).mpr (hf _).2⟩
  have hkernel (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ T) :
      (𝔼 x : U, P x a * P x b) = beta * correlation L f f (a - b) :=
    expect_local_sample_pair L U hL hU f a b hM (hsupport a ha b hb)
  have hsumcorr : alpha ^ q * (S.card : ℝ) * T.card ≤
      ∑ a ∈ S, ∑ b ∈ T, correlation L f f (a - b) ^ q := by
    simp_rw [Finset.expect_eq_sum_div_card] at hmoment
    rw [← Finset.sum_div, div_div] at hmoment
    have h := (le_div_iff₀ (mul_pos hTc hSc)).mp hmoment
    nlinarith
  have hraw : (∑ a ∈ S, ∑ b ∈ T, (𝔼 x : U, P x a * P x b) ^ q) =
      beta ^ q * ∑ a ∈ S, ∑ b ∈ T, correlation L f f (a - b) ^ q := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [hkernel a ha b hb, mul_pow]
  have htotal : (beta * alpha) ^ q * (S.card : ℝ) * T.card ≤
      ∑ a ∈ S, ∑ b ∈ T, (𝔼 x : U, P x a * P x b) ^ q := by
    rw [hraw]
    calc
      _ = beta ^ q * (alpha ^ q * (S.card : ℝ) * T.card) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumcorr (pow_nonneg hbeta.le q)
  have hbadmoment : (∑ a ∈ S, ∑ b ∈ T,
      if bad a b then (𝔼 x : U, P x a * P x b) ^ q else 0) ≤
        epsilon / 2 * (beta * alpha) ^ q * (S.card : ℝ) * T.card := by
    calc
      _ ≤ ∑ _a ∈ S, ∑ _b ∈ T, (beta * threshold) ^ q := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        by_cases h : bad a b
        · simp only [h, ite_true]
          have hnot : a - b ∉ K := by simpa [bad] using h
          rw [hkernel a ha b hb]
          exact pow_le_pow_left₀
            (mul_nonneg hbeta.le (correlation_nonneg L f f (fun x => (hf x).1) (fun x => (hf x).1) _))
            (mul_le_mul_of_nonneg_left (hbad a ha b hb hnot) hbeta.le) q
        · simp only [h]
          exact pow_nonneg (mul_nonneg hbeta.le hthreshold) q
      _ = beta ^ q * threshold ^ q * (S.card : ℝ) * T.card := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_pow]
        ring
      _ ≤ beta ^ q * (epsilon / 2 * alpha ^ q) * (S.card : ℝ) * T.card :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hseparation (pow_nonneg hbeta.le q)) hSc.le) hTc.le
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, hbadAB⟩ :=
    WeightedSifting.exists_dense_rectangle_of_moments P P q S T hS hT bad
      (fun x a _ => hP x a) (fun x b _ => hP x b)
      (pow_pos (mul_pos hbeta halpha) q) hepsilon htotal hbadmoment
  refine ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, ?_⟩
  have hprob := good_pair_expect_ge A B hA hB bad hbadAB
  simpa [bad] using hprob

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

open Finset
open scoped BigOperators NNReal

namespace Erdos3

noncomputable section

variable {N : ℕ} [NeZero N]

theorem card_dilate_one_add_le_two_mul
    {B : CyclicBohr.Set N} (hreg : B.IsRankRegular) {σ : ℝ≥0} (n : ℕ)
    (hsmall : (n : ℝ≥0) * σ ≤
      1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    (B.ndilate (1 + (n : ℝ≥0) * σ)).carrier.card ≤
      2 * B.carrier.card := by
  let κ : ℝ≥0 := (n : ℝ≥0) * σ
  let d : ℕ := 2 * max B.rank 1
  have hcards := hreg κ (by simpa [κ, d] using hsmall)
  have hfactor : (1 + 100 * (d : ℝ) * (κ : ℝ)) ≤ 2 := by
    have hsmallR : (κ : ℝ) ≤ 1 / (100 * (d : ℝ)) := by
      exact_mod_cast (show κ ≤ 1 / (100 * (d : ℝ≥0)) by
        simpa [κ, d] using hsmall)
    have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by simp [d])
    calc
      1 + 100 * (d : ℝ) * (κ : ℝ) ≤
          1 + 100 * (d : ℝ) * (1 / (100 * (d : ℝ))) := by gcongr
      _ = 2 := by field_simp; ring
  have hcardR :
      ((B.ndilate (1 + κ)).carrier.card : ℝ) ≤
        2 * (B.carrier.card : ℝ) := by
    calc
      ((B.ndilate (1 + κ)).carrier.card : ℝ) ≤
          (1 + 100 * (d : ℝ) * (κ : ℝ)) * (B.carrier.card : ℝ) := by
        simpa [κ, d] using hcards.2
      _ ≤ 2 * (B.carrier.card : ℝ) := by gcongr
  exact_mod_cast hcardR

end

end Erdos3

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_dense_sets_of_bohr_correlation_moment
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular) (S T K : Finset (ZMod N))
    (hS : S.Nonempty) (hT : T.Nonempty) {kappa : ℝ≥0}
    (hSL : S ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M alpha threshold epsilon : ℝ} (hM : 0 < M) (halpha : 0 < alpha)
    (hthreshold : 0 ≤ threshold) (hepsilon : 0 < epsilon)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (q : ℕ)
    (hmoment : alpha ^ q ≤ 𝔼 a ∈ S, 𝔼 b ∈ T, correlation L.carrier f f (a - b) ^ q)
    (hbad : ∀ a ∈ S, ∀ b ∈ T, a - b ∉ K → correlation L.carrier f f (a - b) ≤ threshold)
    (hseparation : threshold ^ q ≤ epsilon / 2 * alpha ^ q) :
    ∃ A ⊆ S, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      ((alpha / (2 * M ^ 2)) ^ q / 2) * S.card ≤ A.card ∧
      ((alpha / (2 * M ^ 2)) ^ q / 2) * T.card ≤ B.card ∧
      1 - epsilon ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, if a - b ∈ K then (1 : ℝ) else 0 := by
  let U := (L.ndilate (1 + kappa)).carrier
  have hU : U.Nonempty := (L.ndilate (1 + kappa)).carrier_nonempty
  have hUcard : U.card ≤ 2 * L.carrier.card := by
    simpa only [Nat.cast_one, one_mul] using
      Erdos3.card_dilate_one_add_le_two_mul hL 1 (by simpa only [Nat.cast_one, one_mul] using hkappa)
  have hsupport : ∀ a ∈ S, ∀ b ∈ T, ∀ x, x ∉ U → f (x + a) * f (x + b) = 0 := by
    intro a ha b _ x hx
    have hxa : x + a ∉ L.carrier := by
      intro h
      have h₁ : x + a ∈ L.ndilate (1 : ℝ≥0) := by
        simpa only [CyclicBohr.Set.ndilate_one, CyclicBohr.Set.mem_iff,
          CyclicBohr.Set.mem_carrier] using h
      have h₂ := CyclicBohr.Set.sub_mem_ndilate h₁ (hSL ha)
      exact hx (by simpa only [U, add_sub_cancel_right, CyclicBohr.Set.mem_iff,
        CyclicBohr.Set.mem_carrier] using h₂)
    rw [hfsupport _ hxa, zero_mul]
  obtain ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, hprob⟩ :=
    exists_dense_sets_of_correlation_moment L.carrier U S T K L.carrier_nonempty hU hS hT
      f hM halpha hthreshold hepsilon hf hsupport q hmoment hbad hseparation
  have hLc : (0 : ℝ) < L.carrier.card := by exact_mod_cast L.card_pos
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hUcardR : (U.card : ℝ) ≤ 2 * L.carrier.card := by exact_mod_cast hUcard
  have hratio : 1 / (2 * M ^ 2) ≤ (L.carrier.card : ℝ) / ((U.card : ℝ) * M ^ 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hUcardR (sq_nonneg M)]
  have hbase : alpha / (2 * M ^ 2) ≤
      (L.carrier.card : ℝ) / ((U.card : ℝ) * M ^ 2) * alpha := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using
      mul_le_mul_of_nonneg_right hratio halpha.le
  have hdensity := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ alpha / (2 * M ^ 2)) hbase q)
    (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨A, hAS, B, hBT, hA, hB,
    (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg S.card)).trans hAdensity,
    (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg T.card)).trans hBdensity, hprob⟩

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CyclicBohr.Set

open scoped NNReal Pointwise

variable {N : ℕ} [NeZero N]

theorem card_add_le_two_mul_of_small_bohr
    (B : Set N) (hBreg : B.IsRankRegular) {kappa : ℝ≥0}
    (hkappa : kappa ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    {A S : Finset (ZMod N)} (z : ZMod N)
    (hA : ∀ a ∈ A, a - z ∈ B.carrier) (hS : S ⊆ (B.ndilate kappa).carrier) :
    (A + S).card ≤ 2 * B.carrier.card := by
  have hsub : A + S ⊆ (B.ndilate (1 + kappa)).carrier.image (fun x => z + x) := by
    intro x hx
    obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_add.mp hx
    have haB : a - z ∈ B.ndilate (1 : ℝ≥0) := by
      simpa only [ndilate_one, mem_iff, mem_carrier] using hA a ha
    have hadd := add_mem_ndilate haB (hS hs)
    refine Finset.mem_image.mpr ⟨(a - z) + s, hadd, ?_⟩
    abel
  have houter : (B.ndilate (1 + kappa)).carrier.card ≤ 2 * B.carrier.card := by
    simpa only [Nat.cast_one, one_mul] using
      Erdos3.card_dilate_one_add_le_two_mul hBreg 1 (by simpa only [Nat.cast_one, one_mul] using hkappa)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans houter)

noncomputable def initialSamplingScale (B : Set N) : ℝ≥0 :=
  1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)

theorem initialSamplingScale_pos (B : Set N) : 0 < B.initialSamplingScale := by
  unfold initialSamplingScale
  positivity

theorem initialSamplingScale_le_one (B : Set N) : B.initialSamplingScale ≤ 1 := by
  unfold initialSamplingScale
  rw [div_le_one (by positivity)]
  exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)

theorem exists_initial_regular_sampling_bohr
    (B : Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular) :
    ∃ C : Set N, C.frequencies = B.frequencies ∧ C.IsRankRegular ∧
      (B.initialSamplingScale : ℝ) * B.radius / 2 ≤ C.radius ∧
      C.radius ≤ B.initialSamplingScale * B.radius ∧ C.carrier ⊆ B.carrier ∧
      ∀ (A : Finset (ZMod N)) (z : ZMod N),
        (∀ a ∈ A, a - z ∈ B.carrier) → (A + C.carrier).card ≤ 2 * B.carrier.card := by
  obtain ⟨C, hfreq, hreg, hlo, hhi, hsub, _⟩ :=
    exists_controlled_regular_subdilate B hBpos B.initialSamplingScale
      B.initialSamplingScale_pos B.initialSamplingScale_le_one
  have hCB : C.carrier ⊆ B.carrier := by
    apply hsub.trans
    simpa only [ndilate_one] using
      carrier_ndilate_mono (B := B) B.initialSamplingScale_le_one
  refine ⟨C, hfreq, hreg, hlo, hhi, hCB, ?_⟩
  intro A z hA
  exact card_add_le_two_mul_of_small_bohr B hBreg le_rfl z hA hsub

theorem sumset_le_exp_of_relative_density
    (B : Set N) {A S : Finset (ZMod N)} {p : ℝ}
    (hsum : (A + S).card ≤ 2 * B.carrier.card)
    (hdensity : Real.exp (-p) * B.carrier.card ≤ A.card) :
    ((A + S).card : ℝ) ≤ (2 * Real.exp p) * A.card := by
  have hsize : (B.carrier.card : ℝ) ≤ Real.exp p * A.card := by
    calc
      (B.carrier.card : ℝ) = Real.exp p * (Real.exp (-p) * B.carrier.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp p * A.card :=
        mul_le_mul_of_nonneg_left hdensity (Real.exp_pos p).le
  have hsumR : ((A + S).card : ℝ) ≤ 2 * B.carrier.card := by exact_mod_cast hsum
  nlinarith

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr.Set

open scoped Pointwise NNReal

variable {N : ℕ} [NeZero N]

theorem card_sub_translated_small_le_two_mul
    (S : Set N) (hS : S.IsRankRegular) {kappa : ℝ≥0}
    (hkappa : kappa ≤ 1 / (100 * (2 * max S.rank 1 : ℕ) : ℝ≥0))
    (C : Finset (ZMod N)) (hC : C ⊆ (S.ndilate kappa).carrier) (z : ZMod N) :
    (S.carrier - C.image (fun t => z + t)).card ≤ 2 * S.carrier.card := by
  have hsub : S.carrier - C.image (fun t => z + t) ⊆
      (S.ndilate (1 + kappa)).carrier.image (fun x => x - z) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have haS : a ∈ S.ndilate (1 : ℝ≥0) := by
      simpa only [ndilate_one, mem_iff, mem_carrier] using ha
    have hdiff := sub_mem_ndilate haS (hC ht)
    refine Finset.mem_image.mpr ⟨a - t, hdiff, ?_⟩
    abel
  have houter : (S.ndilate (1 + kappa)).carrier.card ≤ 2 * S.carrier.card := by
    simpa only [Nat.cast_one, one_mul] using
      Erdos3.card_dilate_one_add_le_two_mul hS 1 (by simpa only [Nat.cast_one, one_mul] using hkappa)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans houter)

end Erdos3.CyclicBohr.Set

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal Pointwise

variable {N : ℕ} [NeZero N]

theorem exists_localized_correlation_moment_at_scale
    (L : Finset (ZMod N)) (hL : L.Nonempty)
    (S : CyclicBohr.Set N) (hSpos : 0 < S.radius) (hSreg : S.IsRankRegular)
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0)
    {M c : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hc : 0 < c)
    (q : ℕ) (hq : 0 < q) (heven : Even q)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L f f) q)
    (kappa : ℝ≥0) (hkappa0 : 0 < kappa)
    (hscale : kappa ≤ localizedAverageScale S.rank (M ^ (2 * q))
      ((1 + c) ^ q - (1 + c / 2) ^ q)) :
    ∃ C : CyclicBohr.Set N, C.frequencies = S.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (kappa : ℝ) * S.radius / 2 ≤ C.radius ∧ C.radius ≤ kappa * S.radius ∧
      C.carrier ⊆ (S.ndilate kappa).carrier ∧
      ∃ b ∈ S.carrier,
        (1 + c / 2) ^ q ≤
          (𝔼 a ∈ S.carrier, 𝔼 y ∈ C.carrier.image (fun t => b + t), correlation L f f (a - y) ^ q) ∧
        (S.carrier - C.carrier.image (fun t => b + t)).card ≤ 2 * S.carrier.card := by
  have hM : 0 ≤ M := (hf 0).1.trans (hf 0).2
  have hR : 0 ≤ M ^ (2 * q) := pow_nonneg hM _
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q := by
    have h := pow_lt_pow_left₀ (show 1 + c / 2 < 1 + c by linarith)
      (show 0 ≤ 1 + c / 2 by linarith) hq.ne'
    linarith
  have hmoment : (1 + c) ^ q ≤ differenceMoment S.carrier (correlation L f f) q := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1 + c by linarith) hlarge q
    rwa [differenceLp_pow S.carrier (correlation L f f) hq heven] at h
  obtain ⟨C, hfreq, hreg, hCpos, hlo, hhi, hsub, b, hb, havg⟩ :=
    S.exists_localized_difference_average_at_scale hSpos hSreg (fun x => correlation L f f x ^ q)
      hR (fun x => abs_correlation_self_pow_le L hL f hsupport hf x q) hgap kappa hkappa0 hscale
  have hlocalized : (1 + c / 2) ^ q ≤
      𝔼 a ∈ S.carrier, 𝔼 t ∈ C.carrier, correlation L f f (a - (b + t)) ^ q := by
    unfold differenceMoment at hmoment
    linarith
  refine ⟨C, hfreq, hreg, hCpos, hlo, hhi, hsub, b, hb, ?_, ?_⟩
  · have himage :
        (𝔼 a ∈ S.carrier, 𝔼 y ∈ C.carrier.image (fun t => b + t), correlation L f f (a - y) ^ q) =
          𝔼 a ∈ S.carrier, 𝔼 t ∈ C.carrier, correlation L f f (a - (b + t)) ^ q := by
      apply Finset.expect_congr rfl
      intro a _
      exact Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)
    exact hlocalized.trans_eq himage.symm
  · have hkappa := hscale.trans (localizedAverageScale_spec S.rank hR hgap).2.1
    exact S.card_sub_translated_small_le_two_mul hSreg hkappa C.carrier hsub b

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.BohrWidthBudget

theorem selector_scale_lower_bound {d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D) :
    1 / (1000 * d * (D + 1)) ≤
      (100 * (2 * d) * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  have hceil := (Nat.ceil_lt_add_one hD).le
  have hsmall : (((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ)) ≤ 5 * (D + 1) := by
    push_cast
    linarith
  rw [← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 100 * (2 * d) by positivity)
  nlinarith

theorem polynomial_denominator_le_exp {W p d : ℝ}
    (hW : 0 < W) (hp : 0 ≤ p) (hd : 1 ≤ d) :
    Real.exp p * W * d ^ 3 * (p + 1) ^ 4 ≤
      Real.exp ((W + 8) * (1 + p + Real.log (2 + d))) := by
  have hWexp : W ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hd0 : 0 ≤ d := by linarith
  have hdlog : d ^ 3 ≤ Real.exp (3 * Real.log (2 + d)) := by
    calc
      d ^ 3 ≤ (2 + d) ^ 3 := pow_le_pow_left₀ hd0 (by linarith) 3
      _ = Real.exp (3 * Real.log (2 + d)) := by
        simpa only [Nat.cast_ofNat, Real.exp_log (by positivity : 0 < 2 + d)] using
          (Real.exp_nat_mul (Real.log (2 + d)) 3).symm
  have hppow : (p + 1) ^ 4 ≤ Real.exp (4 * p) := by
    calc
      (p + 1) ^ 4 ≤ Real.exp p ^ 4 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) 4
      _ = Real.exp (4 * p) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul p 4).symm
  have hlog : 0 ≤ Real.log (2 + d) := Real.log_nonneg (by linarith)
  calc
    Real.exp p * W * d ^ 3 * (p + 1) ^ 4 ≤
        Real.exp p * Real.exp W * Real.exp (3 * Real.log (2 + d)) * Real.exp (4 * p) := by
      gcongr
    _ = Real.exp (p + W + 3 * Real.log (2 + d) + 4 * p) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((W + 8) * (1 + p + Real.log (2 + d))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hW.le hp, mul_nonneg hW.le hlog]

theorem exp_neg_budget_le_reciprocal {W p d : ℝ}
    (hW : 0 < W) (hp : 0 ≤ p) (hd : 1 ≤ d) :
    Real.exp (-((W + 8) * (1 + p + Real.log (2 + d)))) ≤
      1 / (Real.exp p * W * d ^ 3 * (p + 1) ^ 4) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (polynomial_denominator_le_exp hW hp hd)

end Erdos3.BohrWidthBudget

end

section

namespace Erdos3.BohrWidthBudget

theorem rational_width_lower_bound {u d D w v a : ℝ}
    (hu : 0 < u) (hd : 1 ≤ d) (hD : 0 ≤ D) (hw : 0 < w) (hw1 : w ≤ 1)
    (hv : w / (400 * d) ≤ v) (ha : 1 / (1000 * d * (D + 1)) ≤ a) :
    u * w / (10240000000 * d ^ 3 * (D + 1)) ≤
      min ((u / (6400 * d)) * (a * v / 2)) (u / (8 * (D + 1))) / 2 := by
  have hd0 : 0 < d := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hprod : (1 / (1000 * d * (D + 1))) * (w / (400 * d)) ≤ a * v :=
    mul_le_mul ha hv (by positivity) ha0.le
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply le_min
  · calc
      u * w / (10240000000 * d ^ 3 * (D + 1)) * 2 =
          (u / (6400 * d)) * ((1 / (1000 * d * (D + 1))) * (w / (400 * d)) / 2) := by
        field_simp
        ring
      _ ≤ (u / (6400 * d)) * (a * v / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod (by norm_num)) (by positivity)
  · have hd3 : 1 ≤ d ^ 3 := one_le_pow₀ hd
    have hfrac : w / (5120000000 * d ^ 3) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc
      u * w / (10240000000 * d ^ 3 * (D + 1)) * 2 =
          (u / (D + 1)) * (w / (5120000000 * d ^ 3)) := by
        field_simp
        ring
      _ ≤ (u / (D + 1)) * (1 / 8) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = u / (8 * (D + 1)) := by field_simp

theorem rational_width_ge_exponential {epsilon C p d w : ℝ}
    (hepsilon : 0 < epsilon) (hC : 0 ≤ C) (hp : 0 ≤ p) (hd : 1 ≤ d) (hw : 0 ≤ w) :
    let W := 10240000000 * (C + 1) / epsilon
    w * Real.exp (-((W + 8) * (1 + p + Real.log (2 + d)))) ≤
      epsilon * Real.exp (-p) * w / (10240000000 * d ^ 3 * (C * (p + 1) ^ 4 + 1)) := by
  intro W
  have hW : 0 < W := by dsimp [W]; positivity
  have hd0 : 0 < d := by linarith
  have hbound := mul_le_mul_of_nonneg_left (exp_neg_budget_le_reciprocal hW hp hd) hw
  have hp4 : 1 ≤ (p + 1) ^ 4 := one_le_pow₀ (show 1 ≤ p + 1 by linarith)
  have hden : 10240000000 * d ^ 3 * (C * (p + 1) ^ 4 + 1) ≤
      10240000000 * d ^ 3 * ((C + 1) * (p + 1) ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  calc
    w * Real.exp (-((W + 8) * (1 + p + Real.log (2 + d)))) ≤
        w * (1 / (Real.exp p * W * d ^ 3 * (p + 1) ^ 4)) := hbound
    _ = epsilon * Real.exp (-p) * w /
        (10240000000 * d ^ 3 * ((C + 1) * (p + 1) ^ 4)) := by
      rw [Real.exp_neg]
      dsimp [W]
      field_simp
    _ ≤ epsilon * Real.exp (-p) * w /
        (10240000000 * d ^ 3 * (C * (p + 1) ^ 4 + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end Erdos3.BohrWidthBudget

end

end OAI
end

section
namespace OAI

section

noncomputable section

open Finset Real
open scoped BigOperators ComplexConjugate

namespace Erdos3.RelativeChangSanders

variable {G : Type*} [Fintype G] [AddCommGroup G]

private def signedCoefficient (v : AddChar G ℂ → ℂ)
    (t u : Finset (AddChar G ℂ)) : ℂ :=
  ((∏ psi ∈ u, v psi) * ∏ psi ∈ t \ u, conj (v psi)) /
    (2 : ℂ) ^ t.card

end Erdos3.RelativeChangSanders

end

end

section

open Finset Real
open scoped BigOperators NNReal

namespace Erdos3.RelativeChangSanders

noncomputable section

variable {N : ℕ} [NeZero N]

def localChangDimension (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) : ℝ :=
  2 * (1 + log (2 * (B.carrier.card : ℝ) / X.card)) / eta ^ 2

def localChangCap (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) : ℕ :=
  ⌈localChangDimension B X eta⌉₊ + 1

def localChangBaseScale (B : CyclicBohr.Set N) (X : Finset (ZMod N))
    (eta : ℝ) : NNReal :=
  (100 * ((2 * max B.rank 1 : ℕ) : NNReal) *
    (((2 * localChangCap B X eta + 1 : ℕ) : NNReal)))⁻¹

end

end Erdos3.RelativeChangSanders

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

noncomputable def crootSisaskSampleSize (m : ℕ) (epsilon : ℝ) : ℕ :=
  ⌈256 * (m : ℝ) / epsilon ^ 2⌉₊

end Erdos3.CyclicCrootSisask

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open Finset Fintype
open scoped BigOperators Pointwise

namespace CyclicCrootSisask

variable {N k m : ℕ} [NeZero N]

noncomputable def setAverageTranslate
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  (∑ a ∈ A, f (x - a)) / A.card

end CyclicCrootSisask
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators

variable {N : ℕ} [NeZero N]

def realSetIndicator (M : Finset (ZMod N)) (x : ZMod N) : ℝ := if x ∈ M then 1 else 0

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

variable {N : ℕ}

noncomputable def convolutionMomentOrder (M L : Finset (ZMod N)) : ℕ :=
  ⌈1 + Real.log (max 1 ((M.card : ℝ) / L.card))⌉₊

end Erdos3.CyclicCrootSisask

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

open scoped BigOperators Pointwise

variable {N : ℕ}

theorem setAverageTranslate_eq_expect (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x : ZMod N) :
    setAverageTranslate A f x = 𝔼 a ∈ A, f (x - a) := by
  rw [setAverageTranslate, Finset.expect_eq_sum_div_card]

noncomputable def differenceEventProbability
    (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N) : ℝ :=
  𝔼 a ∈ A₁, 𝔼 b ∈ A₂, realSetIndicator K (a - b + t)

theorem differenceEventProbability_eq_triple
    (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N) :
    differenceEventProbability A₁ A₂ K t =
      setAverageTranslate (-A₁) (setAverageTranslate A₂ (realSetIndicator K)) t := by
  rw [differenceEventProbability, setAverageTranslate_eq_expect, Finset.expect_neg_index]
  apply Finset.expect_congr rfl
  intro a _
  rw [setAverageTranslate_eq_expect]
  apply Finset.expect_congr rfl
  intro b _
  congr 1
  abel

noncomputable def smoothedDifferenceEventProbability
    (A₁ A₂ K R : Finset (ZMod N)) : ℝ :=
  𝔼 t ∈ R, differenceEventProbability A₁ A₂ K t

theorem smoothedDifferenceEventProbability_eq_average
    (A₁ A₂ K R : Finset (ZMod N)) :
    smoothedDifferenceEventProbability A₁ A₂ K R =
      𝔼 a ∈ A₁, 𝔼 b ∈ A₂, 𝔼 t ∈ R, realSetIndicator K (a - b + t) := by
  unfold smoothedDifferenceEventProbability differenceEventProbability
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro a _
  rw [Finset.expect_comm]

theorem smoothedDifferenceEventProbability_sub_le
    (A₁ A₂ K : Finset (ZMod N)) {R : Finset (ZMod N)} (hR : R.Nonempty) {epsilon : ℝ}
    (hshift : ∀ t ∈ R,
      |differenceEventProbability A₁ A₂ K t - differenceEventProbability A₁ A₂ K 0| ≤ epsilon) :
    |smoothedDifferenceEventProbability A₁ A₂ K R - differenceEventProbability A₁ A₂ K 0| ≤
      epsilon := by
  have heq : smoothedDifferenceEventProbability A₁ A₂ K R - differenceEventProbability A₁ A₂ K 0 =
      𝔼 t ∈ R, (differenceEventProbability A₁ A₂ K t - differenceEventProbability A₁ A₂ K 0) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const hR]
    rfl
  rw [heq]
  have hnorm := RCLike.norm_expect_le (K := ℝ)
    (f := fun t => differenceEventProbability A₁ A₂ K t - differenceEventProbability A₁ A₂ K 0)
    (s := R)
  calc
    _ ≤ 𝔼 t ∈ R, |differenceEventProbability A₁ A₂ K t - differenceEventProbability A₁ A₂ K 0| := by
      simpa only [Real.norm_eq_abs] using hnorm
    _ ≤ 𝔼 _t ∈ R, epsilon := Finset.expect_le_expect hshift
    _ = epsilon := Finset.expect_const hR epsilon

theorem differenceEventProbability_smoothing_of_triple_shifts
    (A₁ A₂ K : Finset (ZMod N)) {R : Finset (ZMod N)} (hR : R.Nonempty) {epsilon : ℝ}
    (hshift : ∀ t ∈ R, ∀ x,
      |setAverageTranslate (-A₁) (setAverageTranslate A₂ (realSetIndicator K)) (x + t) -
        setAverageTranslate (-A₁) (setAverageTranslate A₂ (realSetIndicator K)) x| ≤ epsilon) :
    |smoothedDifferenceEventProbability A₁ A₂ K R - differenceEventProbability A₁ A₂ K 0| ≤
      epsilon := by
  apply smoothedDifferenceEventProbability_sub_le A₁ A₂ K hR
  intro t ht
  simpa only [differenceEventProbability_eq_triple, zero_add] using hshift t ht 0

end Erdos3.CyclicCrootSisask

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

theorem exists_moment_separation {alpha threshold epsilon : ℝ}
    (halpha : 0 < alpha) (hthreshold : 0 ≤ threshold) (hgap : threshold < alpha)
    (hepsilon : 0 < epsilon) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, threshold ^ q ≤ epsilon / 2 * alpha ^ q := by
  have hr0 : 0 ≤ threshold / alpha := div_nonneg hthreshold halpha.le
  have hr1 : threshold / alpha < 1 := (div_lt_one halpha).mpr hgap
  obtain ⟨q₀, hq₀⟩ := exists_pow_lt_of_lt_one (show 0 < epsilon / 2 by positivity) hr1
  refine ⟨q₀, ?_⟩
  intro q hq
  have h : (threshold / alpha) ^ q ≤ epsilon / 2 :=
    (pow_le_pow_of_le_one hr0 hr1.le hq).trans hq₀.le
  rw [div_pow] at h
  exact (div_le_iff₀ (pow_pos halpha q)).mp h

theorem sifting_density_ge_exp {M alpha p : ℝ} (hM : 0 < M) (halpha : 1 ≤ alpha)
    (hp : 1 ≤ p) (hcap : M ≤ Real.exp p) (q : ℕ) :
    Real.exp (-(3 * (q : ℝ) * p + 1)) ≤ (alpha / (2 * M ^ 2)) ^ q / 2 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have htwoP : (2 : ℝ) ≤ Real.exp p := htwo.trans (Real.exp_le_exp.mpr hp)
  have hden : 2 * M ^ 2 ≤ Real.exp (3 * p) := by
    calc
      _ ≤ Real.exp p * (Real.exp p) ^ 2 :=
        mul_le_mul htwoP (pow_le_pow_left₀ hM.le hcap 2) (sq_nonneg M) (Real.exp_nonneg p)
      _ = _ := by
        rw [pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hbase : Real.exp (-3 * p) ≤ alpha / (2 * M ^ 2) := by
    calc
      _ = 1 / Real.exp (3 * p) := by rw [one_div, ← Real.exp_neg]; congr 1; ring
      _ ≤ 1 / (2 * M ^ 2) := one_div_le_one_div_of_le (by positivity) hden
      _ ≤ _ := div_le_div_of_nonneg_right halpha (by positivity)
  have hhalf : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) htwo
  have hpow : (Real.exp (-3 * p)) ^ q = Real.exp (-3 * (q : ℝ) * p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ = (Real.exp (-3 * p)) ^ q * Real.exp (-1) := by
      rw [hpow, ← Real.exp_add]
      congr 1
      ring
    _ ≤ (alpha / (2 * M ^ 2)) ^ q * (1 / 2) :=
      mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _) hbase q) hhalf
        (Real.exp_nonneg _) (pow_nonneg (div_nonneg (by linarith) (by positivity)) q)
    _ = _ := by ring

theorem sifting_density_ge_exp_quadratic {M alpha p C : ℝ}
    (hM : 0 < M) (halpha : 1 ≤ alpha) (hp : 1 ≤ p) (hcap : M ≤ Real.exp p)
    (q : ℕ) (hq : (q : ℝ) ≤ C * p) :
    Real.exp (-((3 * C + 1) * p ^ 2)) ≤ (alpha / (2 * M ^ 2)) ^ q / 2 := by
  have hp0 : 0 ≤ p := by linarith
  have hcost : 3 * (q : ℝ) * p + 1 ≤ (3 * C + 1) * p ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hq hp0]
  exact (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (sifting_density_ge_exp hM halpha hp hcap q)

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

theorem crootSisaskSampleSize_le (m : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (crootSisaskSampleSize m epsilon : ℝ) ≤ 256 * (m : ℝ) / epsilon ^ 2 + 1 := by
  apply (Nat.ceil_lt_add_one (show 0 ≤ 256 * (m : ℝ) / epsilon ^ 2 by positivity)).le

variable {N : ℕ}

theorem convolutionMomentOrder_le (M L : Finset (ZMod N)) :
    (convolutionMomentOrder M L : ℝ) ≤ 2 + Real.log (max 1 ((M.card : ℝ) / L.card)) := by
  have hlog := Real.log_nonneg (le_max_left 1 ((M.card : ℝ) / L.card))
  have h := Nat.ceil_lt_add_one (show 0 ≤ 1 + Real.log (max 1 ((M.card : ℝ) / L.card)) by linarith)
  change (⌈1 + Real.log (max 1 ((M.card : ℝ) / L.card))⌉₊ : ℝ) ≤ _
  linarith

theorem convolutionMomentOrder_le_of_ratio (M L : Finset (ZMod N)) {p : ℝ} (hp : 0 ≤ p)
    (hratio : (M.card : ℝ) / L.card ≤ Real.exp p) :
    (convolutionMomentOrder M L : ℝ) ≤ p + 2 := by
  have hmax : max 1 ((M.card : ℝ) / L.card) ≤ Real.exp p :=
    max_le (Real.one_le_exp_iff.mpr hp) hratio
  have hpos : (0 : ℝ) < max 1 ((M.card : ℝ) / L.card) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlog := Real.log_le_log hpos hmax
  rw [Real.log_exp] at hlog
  exact (convolutionMomentOrder_le M L).trans (by linarith)

theorem localBoostedSampleSize_le (M L : Finset (ZMod N)) {p delta : ℝ}
    (hp : 0 ≤ p) (hratio : (M.card : ℝ) / L.card ≤ Real.exp p)
    (hdelta : 0 < delta) (q : ℕ) (hq : 0 < q) :
    (crootSisaskSampleSize (convolutionMomentOrder M L) ((delta / q) / Real.exp 1) : ℝ) ≤
      (256 * Real.exp 1 ^ 2 / delta ^ 2) * (p + 2) * (q : ℝ) ^ 2 + 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have he : 0 < (delta / (q : ℝ)) / Real.exp 1 := by positivity
  have hm := convolutionMomentOrder_le_of_ratio M L hp hratio
  apply (crootSisaskSampleSize_le _ he).trans
  have hid : 256 * (convolutionMomentOrder M L : ℝ) / ((delta / q) / Real.exp 1) ^ 2 + 1 =
      (256 * Real.exp 1 ^ 2 / delta ^ 2) * (convolutionMomentOrder M L : ℝ) * (q : ℝ) ^ 2 + 1 := by
    field_simp
  rw [hid]
  gcongr

end Erdos3.CyclicCrootSisask

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

noncomputable def spectralIterations (epsilon p : ℝ) : ℕ :=
  ⌈(p + Real.log (16 / epsilon)) / Real.log 2⌉₊ + 1

noncomputable def spectralIterationFactor (epsilon : ℝ) : ℝ :=
  (1 + Real.log (16 / epsilon)) / Real.log 2 + 2

theorem spectralIterations_pos (epsilon p : ℝ) : 0 < spectralIterations epsilon p := by
  unfold spectralIterations
  omega

theorem spectralIterations_le {epsilon p : ℝ} (hepsilon : 0 < epsilon)
    (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p) :
    (spectralIterations epsilon p : ℝ) ≤ spectralIterationFactor epsilon * (p + 1) := by
  have hlog : 0 ≤ Real.log (16 / epsilon) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hepsilon]
    linarith
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (p + Real.log (16 / epsilon)) / Real.log 2 by positivity)
  have hfirst : (spectralIterations epsilon p : ℝ) ≤
      (p + Real.log (16 / epsilon)) / Real.log 2 + 2 := by
    unfold spectralIterations
    push_cast
    linarith
  apply hfirst.trans
  unfold spectralIterationFactor
  apply (le_of_sub_nonneg ?_)
  have hid : ((1 + Real.log (16 / epsilon)) / Real.log 2 + 2) * (p + 1) -
      ((p + Real.log (16 / epsilon)) / Real.log 2 + 2) =
      (1 + p * Real.log (16 / epsilon)) / Real.log 2 + 2 * p := by ring
  rw [hid]
  positivity

theorem half_pow_spectralIterations_mul_exp_le {epsilon p : ℝ} (hepsilon : 0 < epsilon) :
    (1 / 2 : ℝ) ^ spectralIterations epsilon p * Real.exp p ≤ epsilon / 16 := by
  let q := spectralIterations epsilon p
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : (p + Real.log (16 / epsilon)) / Real.log 2 ≤ (q : ℝ) := by
    apply (Nat.le_ceil _).trans
    dsimp [q, spectralIterations]
    exact_mod_cast Nat.le_succ _
  have hmul := (div_le_iff₀ htwo).mp hq
  have hpow : (1 / 2 : ℝ) ^ q = Real.exp (-((q : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [one_div, inv_pow]
  calc
    (1 / 2 : ℝ) ^ q * Real.exp p = Real.exp (-((q : ℝ) * Real.log 2) + p) := by
      rw [hpow, ← Real.exp_add]
    _ ≤ Real.exp (-Real.log (16 / epsilon)) := Real.exp_le_exp.mpr (by linarith)
    _ = epsilon / 16 := by
      rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 16 / epsilon)]
      field_simp

end Erdos3.CyclicCrootSisask

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped NNReal Pointwise

theorem samplingDensity_le_of_smallDoubling
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A S T : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) (k : ℕ)
    {K : ℝ} (hK : 0 < K) (hdoubling : ((A + S).card : ℝ) ≤ K * A.card)
    (hcount : (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card)) :
    (S.card : ℝ) / (2 * K ^ k) ≤ T.card := by
  have hsumpos : (0 : ℝ) < (A + S).card := by exact_mod_cast (hA.add hS).card_pos
  have hden : 0 < ((A + S).card : ℝ) ^ k := pow_pos hsumpos _
  have hKden : 0 < 2 * K ^ k := mul_pos (by norm_num) (pow_pos hK _)
  apply le_trans _ hcount
  apply (div_le_div_iff₀ hKden hden).mpr
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hdoubling k
  calc
    _ ≤ (S.card : ℝ) * (K * A.card) ^ k :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow]; ring

namespace RelativeChangSanders

variable {N : ℕ} [NeZero N]

theorem localChangDimension_half_le_of_card
    (B : CyclicBohr.Set N) {T : Finset (ZMod N)} (hT : T.Nonempty)
    {K : ℝ} (hK : 0 < K) (k : ℕ)
    (hcount : (B.carrier.card : ℝ) / (2 * K ^ k) ≤ T.card) :
    localChangDimension B T (1 / 2) ≤ 8 * (1 + Real.log 4 + k * Real.log K) := by
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hBpos : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.card_pos
  have hden : 0 < 2 * K ^ k := by positivity
  have hprod := (div_le_iff₀ hden).mp hcount
  have hratio : 2 * (B.carrier.card : ℝ) / T.card ≤ 4 * K ^ k := by
    rw [div_le_iff₀ hTpos]
    nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < 2 * (B.carrier.card : ℝ) / T.card) hratio
  rw [Real.log_mul (by norm_num) (pow_ne_zero k hK.ne'), Real.log_pow] at hlog
  unfold localChangDimension
  norm_num
  linarith

theorem localChangBaseScale_ge_of_dimension_le
    (B : CyclicBohr.Set N) (T : Finset (ZMod N)) (eta D : ℝ)
    (hD : localChangDimension B T eta ≤ D) :
    (100 * ((2 * max B.rank 1 : ℕ) : ℝ≥0) *
      ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹ ≤ localChangBaseScale B T eta := by
  have hcap : localChangCap B T eta ≤ ⌈D⌉₊ + 1 :=
    Nat.add_le_add_right (Nat.ceil_mono hD) 1
  have hcap' : ((2 * localChangCap B T eta + 1 : ℕ) : ℝ≥0) ≤
      ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcap) 1
  unfold localChangBaseScale
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hcap' (by positivity))

end RelativeChangSanders
end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

noncomputable def samplingCubicFactor (epsilon : ℝ) : ℝ :=
  2 * (256 * Real.exp 1 ^ 2 / (epsilon / 8) ^ 2) * spectralIterationFactor epsilon ^ 2 + 1

theorem samplingCubicFactor_pos (epsilon : ℝ) : 0 < samplingCubicFactor epsilon := by
  unfold samplingCubicFactor
  positivity

theorem local_sample_size_le_cubic {N : ℕ} (M L : Finset (ZMod N))
    {epsilon p : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p)
    (hratio : (M.card : ℝ) / L.card ≤ Real.exp (2 * p)) :
    (crootSisaskSampleSize (convolutionMomentOrder M L)
      (((epsilon / 8) / spectralIterations epsilon p) / Real.exp 1) : ℝ) ≤
        samplingCubicFactor epsilon * (p + 1) ^ 3 := by
  let q := spectralIterations epsilon p
  let H := 256 * Real.exp 1 ^ 2 / (epsilon / 8) ^ 2
  have hH : 0 ≤ H := by positivity
  have hq := spectralIterations_le hepsilon hepsilon1 hp
  have hraw := localBoostedSampleSize_le M L (p := 2 * p) (by positivity) hratio
    (by positivity : 0 < epsilon / 8) q (spectralIterations_pos epsilon p)
  have hp1 : 1 ≤ p + 1 := by linarith
  have hp3 : 1 ≤ (p + 1) ^ 3 := one_le_pow₀ hp1
  calc
    _ ≤ H * (2 * p + 2) * (q : ℝ) ^ 2 + 1 := hraw
    _ ≤ H * (2 * p + 2) * (spectralIterationFactor epsilon * (p + 1)) ^ 2 + 1 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2) (mul_nonneg hH (by positivity))) le_rfl
    _ = (2 * H * spectralIterationFactor epsilon ^ 2) * (p + 1) ^ 3 + 1 := by ring
    _ ≤ samplingCubicFactor epsilon * (p + 1) ^ 3 := by
      unfold samplingCubicFactor
      dsimp [H]
      nlinarith

noncomputable def rankQuarticFactor (epsilon : ℝ) : ℝ :=
  8 * (1 + Real.log 4 + samplingCubicFactor epsilon)

theorem rankQuarticFactor_pos (epsilon : ℝ) : 0 < rankQuarticFactor epsilon := by
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC := samplingCubicFactor_pos epsilon
  unfold rankQuarticFactor
  positivity

end Erdos3.CyclicCrootSisask

namespace Erdos3.RelativeChangSanders

variable {N : ℕ} [NeZero N]

theorem local_dimension_le_quartic_of_cubic_sampling
    (B : CyclicBohr.Set N) {T : Finset (ZMod N)} (hT : T.Nonempty)
    {p C : ℝ} (hp : 0 ≤ p) (_hC : 0 ≤ C) (k : ℕ)
    (hk : (k : ℝ) ≤ C * (p + 1) ^ 3)
    (hcount : (B.carrier.card : ℝ) / (2 * (2 * Real.exp p) ^ k) ≤ T.card) :
    localChangDimension B T (1 / 2) ≤ 8 * (1 + Real.log 4 + C) * (p + 1) ^ 4 := by
  have hdim := localChangDimension_half_le_of_card B hT
    (by positivity : 0 < 2 * Real.exp p) k hcount
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogK : Real.log (2 * Real.exp p) ≤ p + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero p), Real.log_exp]
    linarith
  have hprod : (k : ℝ) * Real.log (2 * Real.exp p) ≤ C * (p + 1) ^ 4 := by
    calc
      _ ≤ (k : ℝ) * (p + 1) := mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg _)
      _ ≤ (C * (p + 1) ^ 3) * (p + 1) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = C * (p + 1) ^ 4 := by ring
  have hp4 : 1 ≤ (p + 1) ^ 4 := one_le_pow₀ (show 1 ≤ p + 1 by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hconst : 1 + Real.log 4 ≤ (1 + Real.log 4) * (p + 1) ^ 4 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp4 (by positivity : 0 ≤ 1 + Real.log 4)
  nlinarith

end Erdos3.RelativeChangSanders

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def goodDifferenceSet (S T : Finset G) (f : G → ℝ) (threshold : ℝ) : Finset G :=
  (S - T).filter (fun x => threshold ≤ f x)

theorem goodDifferenceSet_subset (S T : Finset G) (f : G → ℝ) (threshold : ℝ) :
    goodDifferenceSet S T f threshold ⊆ S - T := Finset.filter_subset _ _

theorem le_of_mem_goodDifferenceSet {S T : Finset G} {f : G → ℝ} {threshold : ℝ} {x : G}
    (hx : x ∈ goodDifferenceSet S T f threshold) : threshold ≤ f x :=
  (Finset.mem_filter.mp hx).2

theorem le_threshold_of_not_mem_goodDifferenceSet
    {S T : Finset G} {f : G → ℝ} {threshold : ℝ} {a b : G}
    (ha : a ∈ S) (hb : b ∈ T) (hnot : a - b ∉ goodDifferenceSet S T f threshold) :
    f (a - b) ≤ threshold := by
  have hmem : a - b ∈ S - T := Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩
  have h : ¬ threshold ≤ f (a - b) := by
    intro hle
    exact hnot (Finset.mem_filter.mpr ⟨hmem, hle⟩)
  exact (lt_of_not_ge h).le

end Erdos3

end

section

namespace Erdos3.CyclicCrootSisask

theorem sqrt_le_exp_of_le_exp_two_mul {beta p : ℝ} (hbeta : beta ≤ Real.exp (2 * p)) :
    Real.sqrt beta ≤ Real.exp p := by
  apply (Real.sqrt_le_left (Real.exp_pos p).le).mpr
  simpa only [two_mul, Real.exp_add, pow_two] using hbeta

theorem old_frequency_scale_le_regularity {epsilon p d : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p) (hd : 0 < d) :
    epsilon * Real.exp (-p) / (6400 * d) ≤ 1 / (200 * d) := by
  have he : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod : epsilon * Real.exp (-p) ≤ 1 :=
    (mul_le_mul_of_nonneg_left he hepsilon).trans (by simpa using hepsilon1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem chosen_scales_error_le
    {epsilon p d D dim beta : ℝ} (hepsilon : 0 < epsilon) (hd : 0 < d)
    (hD : 0 ≤ D) (hdim0 : 0 ≤ dim) (hdim : dim ≤ D)
    (hbeta : beta ≤ Real.exp (2 * p)) :
    2 * (epsilon / 8) +
      (dim * (epsilon * Real.exp (-p) / (8 * (D + 1))) +
        800 * d * (epsilon * Real.exp (-p) / (6400 * d)) +
        2 * (1 / 2 : ℝ) ^ spectralIterations epsilon p) * Real.sqrt beta ≤ epsilon := by
  have hcancel : Real.exp (-p) * Real.exp p = 1 := by
    rw [← Real.exp_add]
    simp
  have hDpos : 0 < D + 1 := by linarith
  have hnew : dim * (epsilon * Real.exp (-p) / (8 * (D + 1))) * Real.exp p ≤ epsilon / 8 := by
    calc
      _ ≤ (D + 1) * (epsilon * Real.exp (-p) / (8 * (D + 1))) * Real.exp p := by
        gcongr
        linarith
      _ = epsilon / 8 := by
        field_simp
        nlinarith [hcancel]
  have hold : 800 * d * (epsilon * Real.exp (-p) / (6400 * d)) * Real.exp p = epsilon / 8 := by
    field_simp
    nlinarith [hcancel]
  have htail : 2 * (1 / 2 : ℝ) ^ spectralIterations epsilon p * Real.exp p ≤ epsilon / 8 := by
    have h := half_pow_spectralIterations_mul_exp_le (p := p) hepsilon
    linarith
  have hsqrt := sqrt_le_exp_of_le_exp_two_mul hbeta
  have hfactor : 0 ≤ dim * (epsilon * Real.exp (-p) / (8 * (D + 1))) +
      800 * d * (epsilon * Real.exp (-p) / (6400 * d)) +
      2 * (1 / 2 : ℝ) ^ spectralIterations epsilon p := by positivity
  have hbound := mul_le_mul_of_nonneg_left hsqrt hfactor
  nlinarith

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators
open CyclicCrootSisask

variable {N : ℕ} [NeZero N]

theorem smoothed_correlation_ge_of_good_probability
    (L A B K R : Finset (ZMod N)) (f : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) {threshold : ℝ}
    (hK : ∀ x ∈ K, threshold ≤ correlation L f f x) :
    threshold * smoothedDifferenceEventProbability A B K R ≤
      𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R, correlation L f f (a - b + t) := by
  rw [smoothedDifferenceEventProbability_eq_average]
  simp only [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro a _
  apply Finset.expect_le_expect
  intro b _
  apply Finset.expect_le_expect
  intro t _
  by_cases h : a - b + t ∈ K
  · simpa only [realSetIndicator, h, ite_true, mul_one] using hK _ h
  · simpa only [realSetIndicator, h, ite_false, mul_zero] using correlation_nonneg L f f hf hf _

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CyclicCrootSisask

open scoped NNReal Pointwise

noncomputable def almostPeriodicityWidthConstant (epsilon : ℝ) : ℝ :=
  10240000000 * (rankQuarticFactor epsilon + 1) / epsilon + 8

theorem almostPeriodicityWidthConstant_pos {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < almostPeriodicityWidthConstant epsilon := by
  have hC := rankQuarticFactor_pos epsilon
  unfold almostPeriodicityWidthConstant
  positivity

theorem rankQuarticFactor_le_widthConstant {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    rankQuarticFactor epsilon ≤ almostPeriodicityWidthConstant epsilon := by
  have hC := rankQuarticFactor_pos epsilon
  have hprod := mul_le_mul_of_nonneg_left hepsilon1 hC.le
  have hquot : rankQuarticFactor epsilon ≤
      10240000000 * (rankQuarticFactor epsilon + 1) / epsilon := by
    rw [le_div_iff₀ hepsilon]
    nlinarith
  unfold almostPeriodicityWidthConstant
  linarith

variable {N : ℕ} [NeZero N]

end Erdos3.CyclicCrootSisask

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem local_alternatives_of_regular_bohr
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (S : Finset (ZMod N)) (hS : S.Nonempty) {kappa : ℝ≥0}
    (hSL : S ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    (hfsum : ∑ x, f x = L.carrier.card) (hgsum : ∑ x, g x = L.carrier.card)
    {M delta : ℝ} (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ M)
    (hdelta : 0 < delta)
    (hsmall : 1200 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ) * M ≤
      min (delta / 2) (localMomentGain delta))
    {m : ℕ} (hm : 0 < m) :
    sumLp S (fun x => convolution L.carrier f g x - 1) (2 * m) ≤ delta ∨
      ∃ h : ZMod N → ℝ, (h = f ∨ h = g) ∧ ∃ m' : ℕ,
        0 < m' ∧ m ≤ m' ∧ m' ≤ localMomentExponentFactor delta * m ∧
        1 + localMomentGain delta ≤ differenceLp S (correlation L.carrier h h) (2 * m') := by
  have hM1 := normalized_cap_ge_one L.carrier_nonempty f hfsupport hfsum hf
  have hM : 0 ≤ M := by linarith
  let eta : ℝ := 400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)
  have heta : 0 ≤ eta := by dsimp [eta]; positivity
  have hbudget : 3 * M * eta ≤ min (delta / 2) (localMomentGain delta) := by
    calc
      _ = 1200 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ) * M := by
        dsimp [eta]
        ring
      _ ≤ _ := hsmall
  have hTV (t : ZMod N) (ht : t ∈ L.ndilate (kappa + kappa)) :
      (∑ x, |realUniformMass L.carrier (x - t) - realUniformMass L.carrier x|) ≤ eta :=
    CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hL hkappa ht
  apply local_alternatives_of_boundary L.carrier S hS f g hdelta hm
  · intro s hs t ht
    have hsum : s + t ∈ L.ndilate (kappa + kappa) :=
      CyclicBohr.Set.add_mem_ndilate (hSL hs) (hSL ht)
    have hsymm : ∀ x, -x ∈ L.carrier ↔ x ∈ L.carrier := fun x => L.neg_mem_iff x
    calc
      _ ≤ M * ∑ x, |realUniformMass L.carrier (x - (s + t)) - realUniformMass L.carrier x| :=
        convolution_indicator_sub_one_le L.carrier_nonempty hsymm g hgsupport hgsum hg (s + t)
      _ ≤ M * eta := mul_le_mul_of_nonneg_left (hTV _ hsum) hM
      _ ≤ 3 * M * eta := by nlinarith [mul_nonneg hM heta]
      _ ≤ delta / 2 := hbudget.trans (min_le_left _ _)
  · intro s hs t ht
    have hsub : s - t ∈ L.ndilate (kappa + kappa) :=
      CyclicBohr.Set.sub_mem_ndilate (hSL hs) (hSL ht)
    have hneg : -(s - t) ∈ L.ndilate (kappa + kappa) :=
      ((L.ndilate (kappa + kappa)).neg_mem_iff _).2 hsub
    exact (centered_correlation_error_le L.carrier_nonempty f hfsupport hfsum hf heta
      (s - t) (hTV _ hsub) (hTV _ hneg)).trans (hbudget.trans (min_le_right _ _))

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

theorem rpow_sub_rpow_ge_tangent {u v θ : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * u ^ (θ - 1) * (u - v) ≤ u ^ θ - v ^ θ := by
  have hratio : (v / u) ^ θ ≤ 1 + θ * (v / u - 1) := by
    have h := rpow_one_add_le_one_add_mul_self
      (s := v / u - 1) (by have := div_nonneg hv hu.le; linarith) hθ0 hθ1
    simpa only [add_sub_cancel] using h
  have hscaled := mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hu.le θ)
  have heq : u ^ θ * (v / u) ^ θ = v ^ θ := by
    rw [Real.div_rpow hv hu.le]
    field_simp
  rw [heq] at hscaled
  rw [Real.rpow_sub_one hu.ne']
  calc
    θ * (u ^ θ / u) * (u - v) =
        u ^ θ - u ^ θ * (1 + θ * (v / u - 1)) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left hscaled _

theorem peeling_rpow {u v u₁ b K θ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hK : 0 < K) (hbu : 0 ≤ b * u₁ ∧ b * u₁ ≤ u) (hKu : K * u ≤ u₁)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * K ^ (1 - θ) * b * (u₁ * v) ^ θ ≤
      (u * v) ^ θ - ((u - b * u₁) * v) ^ θ := by
  have hu₁ : 0 < u₁ := (mul_pos hK hu).trans_le hKu
  have hb : 0 ≤ b := by nlinarith [hbu.1]
  have hremaining : 0 ≤ u - b * u₁ := sub_nonneg.mpr hbu.2
  have hratio : K ≤ u₁ / u := (le_div_iff₀ hu).mpr hKu
  have hratioPow := Real.rpow_le_rpow hK.le hratio (sub_nonneg.mpr hθ1)
  have hinv : u ^ (θ - 1) = (u ^ (1 - θ))⁻¹ := by
    rw [show θ - 1 = -(1 - θ) by ring, Real.rpow_neg hu.le]
  have hidentity : (u₁ / u) ^ (1 - θ) * u₁ ^ θ = u ^ (θ - 1) * u₁ := by
    calc
      _ = (u₁ ^ (1 - θ) * u₁ ^ θ) / u ^ (1 - θ) := by
        rw [Real.div_rpow hu₁.le hu.le]
        ring
      _ = u₁ / u ^ (1 - θ) := by
        rw [← Real.rpow_add hu₁, sub_add_cancel, Real.rpow_one]
      _ = _ := by rw [hinv]; ring
  have hpower : K ^ (1 - θ) * u₁ ^ θ ≤ u ^ (θ - 1) * u₁ := by
    rw [← hidentity]
    exact mul_le_mul_of_nonneg_right hratioPow (Real.rpow_nonneg hu₁.le θ)
  have htangent := rpow_sub_rpow_ge_tangent hu hremaining hθ0 hθ1
  calc
    θ * K ^ (1 - θ) * b * (u₁ * v) ^ θ =
        v ^ θ * (θ * b * (K ^ (1 - θ) * u₁ ^ θ)) := by
      rw [Real.mul_rpow hu₁.le hv.le]
      ring
    _ ≤ v ^ θ * (θ * b * (u ^ (θ - 1) * u₁)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpower (mul_nonneg hθ0 hb)) (Real.rpow_nonneg hv.le θ)
    _ = v ^ θ * (θ * u ^ (θ - 1) * (u - (u - b * u₁))) := by ring
    _ ≤ v ^ θ * (u ^ θ - (u - b * u₁) ^ θ) :=
      mul_le_mul_of_nonneg_left htangent (Real.rpow_nonneg hv.le θ)
    _ = _ := by
      rw [Real.mul_rpow hu.le hv.le, Real.mul_rpow hremaining hv.le]
      ring

theorem peeling_quarter {u v u₁ b K : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hK : 0 < K) (hbu : 0 ≤ b * u₁ ∧ b * u₁ ≤ u) (hKu : K * u ≤ u₁) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * b * (u₁ * v) ^ (1 / 4 : ℝ) ≤
      (u * v) ^ (1 / 4 : ℝ) - ((u - b * u₁) * v) ^ (1 / 4 : ℝ) := by
  convert peeling_rpow hu hv hK hbu hKu (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) using 1
  norm_num

theorem sq_deviation_le_sqrt_gap {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    (x - 1) ^ 2 ≤ 2 * (1 + Real.sqrt M) ^ 2 * ((1 + x) / 2 - Real.sqrt x) := by
  have hsx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have hsq : Real.sqrt x ≤ Real.sqrt M := Real.sqrt_le_sqrt hxM
  have hgap : 0 ≤ (1 + x) / 2 - Real.sqrt x := by
    nlinarith [sq_nonneg (Real.sqrt x - 1)]
  have hfac : 2 * (1 + Real.sqrt x) ^ 2 ≤ 2 * (1 + Real.sqrt M) ^ 2 := by
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg M]
  calc
    (x - 1) ^ 2 = 2 * (1 + Real.sqrt x) ^ 2 * ((1 + x) / 2 - Real.sqrt x) := by
      have hid : ((Real.sqrt x) ^ 2 - 1) ^ 2 =
          2 * (1 + Real.sqrt x) ^ 2 * ((1 + (Real.sqrt x) ^ 2) / 2 - Real.sqrt x) := by
        ring
      simpa only [hsx] using hid
    _ ≤ _ := mul_le_mul_of_nonneg_right hfac hgap

theorem sqrt_average_le_of_second_moment {ι : Type*} [Fintype ι]
    (w X : ι → ℝ) {M c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i) (hXM : ∀ i, X i ≤ M)
    (hmean : ∑ i, w i * X i ≤ 1)
    (hsecond : 1 + c ≤ ∑ i, w i * (X i) ^ 2) :
    (∑ i, w i * Real.sqrt (X i)) ≤
      1 - c / (2 * (1 + Real.sqrt M) ^ 2) := by
  have hden : 0 < 2 * (1 + Real.sqrt M) ^ 2 := by
    positivity
  have hvariance : c ≤ ∑ i, w i * (X i - 1) ^ 2 := by
    have heq : (∑ i, w i * (X i - 1) ^ 2) =
        (∑ i, w i * (X i) ^ 2) - 2 * (∑ i, w i * X i) + 1 := by
      calc
        _ = ∑ i, (w i * (X i) ^ 2 - 2 * (w i * X i) + w i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hwSum]
    rw [heq]
    linarith
  have hbound : (∑ i, w i * (X i - 1) ^ 2) ≤
      2 * (1 + Real.sqrt M) ^ 2 *
        ((1 + ∑ i, w i * X i) / 2 - ∑ i, w i * Real.sqrt (X i)) := by
    calc
      _ ≤ ∑ i, w i * (2 * (1 + Real.sqrt M) ^ 2 *
          ((1 + X i) / 2 - Real.sqrt (X i))) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (sq_deviation_le_sqrt_gap (hX i) (hXM i)) (hw i)
      _ = _ := by
        have hid : ∀ i, w i * (2 * (1 + Real.sqrt M) ^ 2 *
            ((1 + X i) / 2 - Real.sqrt (X i))) =
            2 * (1 + Real.sqrt M) ^ 2 *
              ((w i + w i * X i) / 2 - w i * Real.sqrt (X i)) := by
          intro i
          ring
        simp_rw [hid]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
          Finset.sum_add_distrib, hwSum]
  have hfinal : c ≤ 2 * (1 + Real.sqrt M) ^ 2 *
      (1 - ∑ i, w i * Real.sqrt (X i)) := by
    have hm : (1 + ∑ i, w i * X i) / 2 - ∑ i, w i * Real.sqrt (X i) ≤
        1 - ∑ i, w i * Real.sqrt (X i) := by linarith
    exact hvariance.trans (hbound.trans (mul_le_mul_of_nonneg_left hm hden.le))
  have hdiv : c / (2 * (1 + Real.sqrt M) ^ 2) ≤
      1 - ∑ i, w i * Real.sqrt (X i) := (div_le_iff₀ hden).mpr (by nlinarith)
  linarith

theorem sqrt_average_sq_le {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1) (hX : ∀ i, 0 ≤ X i) :
    (∑ i, w i * Real.sqrt (X i)) ^ 2 ≤ ∑ i, w i * X i := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i ↦ w i * Real.sqrt (X i)) (f := w) (g := fun i ↦ w i * X i)
    (fun i _ ↦ hw i) (fun i _ ↦ mul_nonneg (hw i) (hX i))
    (fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hX i)]; nlinarith)
  simpa only [hwSum, one_mul] using h

theorem fourth_root_product_average_le {ι : Type*} [Fintype ι]
    (w X Y : ι → ℝ) {M c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) (hXM : ∀ i, X i ≤ M)
    (hmeanX : ∑ i, w i * X i ≤ 1) (hmeanY : ∑ i, w i * Y i ≤ 1)
    (hsecond : 1 + c ≤ ∑ i, w i * (X i) ^ 2) :
    (∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) ≤
      1 - c / (4 * (1 + Real.sqrt M) ^ 2) := by
  have hroot (i : ι) : (X i * Y i) ^ (1 / 4 : ℝ) =
      Real.sqrt (Real.sqrt (X i * Y i)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_nonneg (hX i) (hY i))]
    norm_num
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i ↦ w i * (X i * Y i) ^ (1 / 4 : ℝ))
    (f := fun i ↦ w i * Real.sqrt (X i)) (g := fun i ↦ w i * Real.sqrt (Y i))
    (fun i _ ↦ mul_nonneg (hw i) (Real.sqrt_nonneg _))
    (fun i _ ↦ mul_nonneg (hw i) (Real.sqrt_nonneg _)) (fun i _ ↦ by
      rw [hroot, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_mul (hX i)]
      exact le_of_eq (by ring))
  have hYsq := sqrt_average_sq_le w Y hw hwSum hY
  have hYmean : (∑ i, w i * Real.sqrt (Y i)) ≤ 1 := by nlinarith
  have hXnonneg : 0 ≤ ∑ i, w i * Real.sqrt (X i) :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hw i) (Real.sqrt_nonneg _))
  have hprod := mul_le_mul_of_nonneg_left hYmean hXnonneg
  simp only [mul_one] at hprod
  have hXmean := sqrt_average_le_of_second_moment w X hw hwSum hX hXM hmeanX hsecond
  have hsq : (∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) ^ 2 ≤
      1 - c / (2 * (1 + Real.sqrt M) ^ 2) := by
    exact hcs.trans (hprod.trans hXmean)
  have hhalf : c / (4 * (1 + Real.sqrt M) ^ 2) =
      (c / (2 * (1 + Real.sqrt M) ^ 2)) / 2 := by
    rw [div_div]
    congr 1
    ring
  rw [hhalf]
  nlinarith [sq_nonneg ((∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) - 1)]

end Erdos3

end

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem step_mass_bounds (B C : Finset G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ B → f x = 0) :
    0 ≤ (C.card : ℝ) / B.card * (𝔼 x ∈ C, f x) ∧
      (C.card : ℝ) / B.card * (𝔼 x ∈ C, f x) ≤ 𝔼 x ∈ B, f x := by
  constructor
  · exact mul_nonneg (by positivity) (Finset.expect_nonneg (fun x _ => hf x))
  · have h := Finset.expect_nonneg (s := B) (fun x _ => remainder_nonneg C f hf x)
    rw [expect_remainder B C f hsupport] at h
    linarith

theorem step_potential_le (B C : Finset G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ B → f x = 0)
    {v K : ℝ} (hu : 0 < 𝔼 x ∈ B, f x) (hv : 0 < v) (hK : 0 < K)
    (hconc : K * (𝔼 x ∈ B, f x) ≤ 𝔼 x ∈ C, f x) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * ((C.card : ℝ) / B.card) *
        ((𝔼 x ∈ C, f x) * v) ^ (1 / 4 : ℝ) ≤
      ((𝔼 x ∈ B, f x) * v) ^ (1 / 4 : ℝ) -
        ((𝔼 x ∈ B, remainder C f x) * v) ^ (1 / 4 : ℝ) := by
  rw [expect_remainder B C f hsupport]
  exact peeling_quarter hu hv hK (step_mass_bounds B C f hf hsupport) hconc

theorem step_coefficient_le_mass_drop (B C : Finset G) (f : G → ℝ)
    (hsupport : ∀ x, x ∉ B → f x = 0) {K kappa : ℝ}
    (hK : 0 ≤ K) (hactive : kappa ≤ 𝔼 x ∈ B, f x)
    (hconc : K * (𝔼 x ∈ B, f x) ≤ 𝔼 x ∈ C, f x) :
    (K * kappa) * ((C.card : ℝ) / B.card) ≤
      (𝔼 x ∈ B, f x) - 𝔼 x ∈ B, remainder C f x := by
  have hlower := (mul_le_mul_of_nonneg_left hactive hK).trans hconc
  have h := mul_le_mul_of_nonneg_right hlower (show 0 ≤ (C.card : ℝ) / B.card by positivity)
  rw [expect_remainder B C f hsupport]
  nlinarith

end Erdos3.Peeling

end

section

namespace Erdos3

open scoped BigOperators

theorem fourth_root_product_average_le_means {ι : Type*} [Fintype ι]
    (w X Y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) :
    (∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) ≤
      ((∑ i, w i * X i) * ∑ i, w i * Y i) ^ (1 / 4 : ℝ) := by
  have hroot (i : ι) : (X i * Y i) ^ (1 / 4 : ℝ) =
      Real.sqrt (Real.sqrt (X i * Y i)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (hX i) (hY i))]
    norm_num
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => w i * (X i * Y i) ^ (1 / 4 : ℝ))
    (f := fun i => w i * Real.sqrt (X i)) (g := fun i => w i * Real.sqrt (Y i))
    (fun i _ => mul_nonneg (hw i) (Real.sqrt_nonneg _))
    (fun i _ => mul_nonneg (hw i) (Real.sqrt_nonneg _)) (fun i _ => by
      rw [hroot, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_mul (hX i)]
      exact le_of_eq (by ring))
  have hXs := sqrt_average_sq_le w X hw hwSum hX
  have hYs := sqrt_average_sq_le w Y hw hwSum hY
  have hXm : 0 ≤ ∑ i, w i * X i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hX i))
  have hYm : 0 ≤ ∑ i, w i * Y i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hY i))
  have hprod := mul_le_mul hXs hYs (sq_nonneg _) hXm
  have hfour := pow_le_pow_left₀ (sq_nonneg _) hcs 2
  have hfour' : (∑ i, w i * (X i * Y i) ^ (1 / 4 : ℝ)) ^ 4 ≤
      (∑ i, w i * X i) * ∑ i, w i * Y i := by
    nlinarith
  have hrootPow : (((∑ i, w i * X i) * ∑ i, w i * Y i) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
      (∑ i, w i * X i) * ∑ i, w i * Y i := by
    simpa only [Nat.cast_ofNat, one_div] using
      Real.rpow_inv_natCast_pow (mul_nonneg hXm hYm) (by norm_num : (4 : ℕ) ≠ 0)
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
    (Real.rpow_nonneg (mul_nonneg hXm hYm) (1 / 4 : ℝ))
  rwa [hrootPow]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem expect_quarter_product_le (S : Finset ι) (hS : S.Nonempty) (X Y : ι → ℝ)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) {u v : ℝ}
    (hu : (𝔼 i ∈ S, X i) ≤ u) (hv : (𝔼 i ∈ S, Y i) ≤ v) :
    (𝔼 i ∈ S, (X i * Y i) ^ (1 / 4 : ℝ)) ≤ (u * v) ^ (1 / 4 : ℝ) := by
  have h := fourth_root_product_average_le_means (realUniformMass S) X Y
    (realUniformMass_nonneg S) (sum_realUniformMass hS) hX hY
  simp only [sum_uniformMass_mul_eq_expect] at h
  apply h.trans
  apply Real.rpow_le_rpow
  · exact mul_nonneg (Finset.expect_nonneg (fun i _ => hX i)) (Finset.expect_nonneg (fun i _ => hY i))
  · exact mul_le_mul hu hv (Finset.expect_nonneg (fun i _ => hY i))
      ((Finset.expect_nonneg (fun i _ => hX i)).trans hu)
  · norm_num

theorem expect_quarter_product_contraction (S : Finset ι) (hS : S.Nonempty) (X Y : ι → ℝ)
    {M c : ℝ} (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) (hXM : ∀ i, X i ≤ M)
    (hmeanX : (𝔼 i ∈ S, X i) ≤ 1) (hmeanY : (𝔼 i ∈ S, Y i) ≤ 1)
    (hsecond : 1 + c ≤ 𝔼 i ∈ S, X i ^ 2) :
    (𝔼 i ∈ S, (X i * Y i) ^ (1 / 4 : ℝ)) ≤ 1 - c / (4 * (1 + Real.sqrt M) ^ 2) := by
  have h := fourth_root_product_average_le (realUniformMass S) X Y
    (realUniformMass_nonneg S) (sum_realUniformMass hS) hX hY hXM
    (by simpa only [sum_uniformMass_mul_eq_expect] using hmeanX)
    (by simpa only [sum_uniformMass_mul_eq_expect] using hmeanY)
    (by simpa only [sum_uniformMass_mul_eq_expect] using hsecond)
  simpa only [sum_uniformMass_mul_eq_expect] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normalized_quarter_potential_contraction
    (S : Finset ι) (hS : S.Nonempty) (U V : ι → ℝ) {u v M c : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i)
    (hmeanU : (𝔼 i ∈ S, U i) ≤ u) (hmeanV : (𝔼 i ∈ S, V i) ≤ v)
    (hcap : ∀ i, U i / u ≤ M)
    (hsecond : 1 + c ≤ 𝔼 i ∈ S, (U i / u) ^ 2) :
    (𝔼 i ∈ S, (U i * V i) ^ (1 / 4 : ℝ)) ≤
      (1 - c / (4 * (1 + Real.sqrt M) ^ 2)) * (u * v) ^ (1 / 4 : ℝ) := by
  have hX : ∀ i, 0 ≤ U i / u := fun i => div_nonneg (hU i) hu.le
  have hY : ∀ i, 0 ≤ V i / v := fun i => div_nonneg (hV i) hv.le
  have hxmean : (𝔼 i ∈ S, U i / u) ≤ 1 := by
    rw [← Finset.expect_div]
    exact (div_le_one hu).mpr hmeanU
  have hymean : (𝔼 i ∈ S, V i / v) ≤ 1 := by
    rw [← Finset.expect_div]
    exact (div_le_one hv).mpr hmeanV
  have h := expect_quarter_product_contraction S hS (fun i => U i / u) (fun i => V i / v)
    hX hY hcap hxmean hymean hsecond
  have hpoint (i : ι) : (U i * V i) ^ (1 / 4 : ℝ) =
      (u * v) ^ (1 / 4 : ℝ) * ((U i / u) * (V i / v)) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (mul_nonneg hu.le hv.le) (mul_nonneg (hX i) (hY i))]
    congr 1
    field_simp
  calc
    _ = (u * v) ^ (1 / 4 : ℝ) *
        (𝔼 i ∈ S, ((U i / u) * (V i / v)) ^ (1 / 4 : ℝ)) := by
      simp_rw [hpoint]
      rw [← Finset.mul_expect]
    _ ≤ (u * v) ^ (1 / 4 : ℝ) * (1 - c / (4 * (1 + Real.sqrt M) ^ 2)) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (mul_nonneg hu.le hv.le) _)
    _ = _ := mul_comm _ _

theorem normalized_quarter_potential_contraction_either
    (S : Finset ι) (hS : S.Nonempty) (U V : ι → ℝ) {u v M c : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i)
    (hmeanU : (𝔼 i ∈ S, U i) ≤ u) (hmeanV : (𝔼 i ∈ S, V i) ≤ v)
    (hcapU : ∀ i, U i / u ≤ M) (hcapV : ∀ i, V i / v ≤ M)
    (hsecond : (1 + c ≤ 𝔼 i ∈ S, (U i / u) ^ 2) ∨
      (1 + c ≤ 𝔼 i ∈ S, (V i / v) ^ 2)) :
    (𝔼 i ∈ S, (U i * V i) ^ (1 / 4 : ℝ)) ≤
      (1 - c / (4 * (1 + Real.sqrt M) ^ 2)) * (u * v) ^ (1 / 4 : ℝ) := by
  rcases hsecond with hsecond | hsecond
  · exact normalized_quarter_potential_contraction S hS U V hu hv hU hV hmeanU hmeanV hcapU hsecond
  · simpa only [mul_comm] using
      normalized_quarter_potential_contraction S hS V U hv hu hV hU hmeanV hmeanU hcapV hsecond

theorem quarter_contraction_factor_bounds {M c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    3 / 4 ≤ 1 - c / (4 * (1 + Real.sqrt M) ^ 2) ∧
      1 - c / (4 * (1 + Real.sqrt M) ^ 2) < 1 := by
  have hden : 0 < 4 * (1 + Real.sqrt M) ^ 2 := by positivity
  have hratio : c / (4 * (1 + Real.sqrt M) ^ 2) ≤ 1 / 4 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [Real.sqrt_nonneg M, sq_nonneg (Real.sqrt M)]
  have hpos := div_pos hc hden
  constructor <;> linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem parent_cell_potential_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B L : Finset G) (hB : B.Nonempty) (hL : L.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    (𝔼 x ∈ B, 𝔼 y ∈ B, (cellAverage L f x * cellAverage L g y) ^ (1 / 4 : ℝ)) ≤
      ((𝔼 x ∈ B, f x) * (𝔼 y ∈ B, g y)) ^ (1 / 4 : ℝ) := by
  have hfmean := expect_cellAverage_comp_le B L hL f hf hfsupport id Function.injective_id
  have hgmean := expect_cellAverage_comp_le B L hL g hg hgsupport id Function.injective_id
  have h := expect_quarter_product_le (B ×ˢ B) (hB.product hB)
    (fun z => cellAverage L f z.1) (fun z => cellAverage L g z.2)
    (fun z => cellAverage_nonneg L f hf z.1) (fun z => cellAverage_nonneg L g hg z.2)
    (u := 𝔼 x ∈ B, f x) (v := 𝔼 y ∈ B, g y)
    (by simpa only [id_eq, Finset.expect_product, Finset.expect_const hB] using hfmean)
    (by simpa only [id_eq, Finset.expect_product, Finset.expect_const hB] using hgmean)
  simpa only [Finset.expect_product] using h

theorem normalized_cell_cap {a u u₀ c₀ K : ℝ}
    (hu : 0 < u) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hlower : c₀ * u ≤ u₀) (hcell : a ≤ K * u) : a / u₀ ≤ K / c₀ := by
  have hu₀ : 0 < u₀ := (mul_pos hc₀ hu).trans_le hlower
  apply (div_le_div_iff₀ hu₀ hc₀).mpr
  nlinarith [mul_le_mul_of_nonneg_left hlower hK,
    mul_le_mul_of_nonneg_right hcell hc₀.le]

theorem small_ratio_quarter_potential_le {a b u v c₀ K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hau : a ≤ c₀ * u) (hbv : b ≤ K * v)
    (hsmall : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2) :
    (a * b) ^ (1 / 4 : ℝ) ≤ (u * v) ^ (1 / 4 : ℝ) / 2 := by
  have hab : a * b ≤ (c₀ * K) * (u * v) := by
    nlinarith [mul_le_mul hau hbv hb (mul_nonneg hc₀ hu)]
  calc
    _ ≤ ((c₀ * K) * (u * v)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg ha hb) hab (by norm_num)
    _ = (c₀ * K) ^ (1 / 4 : ℝ) * (u * v) ^ (1 / 4 : ℝ) :=
      Real.mul_rpow (mul_nonneg hc₀ hK) (mul_nonneg hu hv)
    _ ≤ (1 / 2) * (u * v) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (mul_nonneg hu hv) _)
    _ = _ := by ring

theorem combine_matched_potential_contractions {A B Phi rho : ℝ}
    (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1) (hsmall : A ≤ Phi / 2) (htotal : A + B ≤ Phi) :
    A + rho * B ≤ ((1 + rho) / 2) * Phi := by
  nlinarith [mul_le_mul_of_nonneg_left htotal hrho,
    mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr hrho1)]

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def replacementPotential (D Q C : Finset G) (f g : G → ℝ) : ℝ :=
  𝔼 z ∈ Q, ((𝔼 x ∈ D, f x) * cellAverage C g z) ^ (1 / 4 : ℝ)

theorem replacementPotential_nonneg (D Q C : Finset G) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ replacementPotential D Q C f g := by
  apply Finset.expect_nonneg
  intro z _
  exact Real.rpow_nonneg
    (mul_nonneg (Finset.expect_nonneg (fun x _ => hf x)) (cellAverage_nonneg C g hg z)) _

variable [Fintype G] [DecidableEq G]

theorem replacementPotential_le (D Q C : Finset G) (hQ : Q.Nonempty) (hC : C.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hgsupport : ∀ x, x ∉ Q → g x = 0) :
    replacementPotential D Q C f g ≤
      ((𝔼 x ∈ D, f x) * (𝔼 y ∈ Q, g y)) ^ (1 / 4 : ℝ) := by
  apply expect_quarter_product_le Q hQ (fun _ => 𝔼 x ∈ D, f x) (cellAverage C g)
  · intro _
    exact Finset.expect_nonneg (fun x _ => hf x)
  · exact cellAverage_nonneg C g hg
  · exact (Finset.expect_const hQ _).le
  · exact expect_cellAverage_comp_le Q C hC g hg hgsupport id Function.injective_id

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem cellAverage_le_shifted (C : Finset G) (f F : G → ℝ) (x : G)
    (hF : ∀ r, F r ≤ f (x + r)) (z : G) :
    cellAverage C F z ≤ cellAverage C f (x + z) := by
  unfold cellAverage
  apply Finset.expect_le_expect
  intro c _
  simpa only [add_assoc] using hF (z + c)

omit [Fintype G] in
theorem translated_slice_le (L : Finset G) (f : G → ℝ) (hf : ∀ r, 0 ≤ f r)
    (x r : G) : Peeling.slice L (fun t => f (x + t)) r ≤ f (x + r) := by
  by_cases hr : r ∈ L <;> simp [Peeling.slice, hr, hf]

omit [Fintype G] in
theorem translated_slice_nonneg (L : Finset G) (f : G → ℝ) (hf : ∀ r, 0 ≤ f r)
    (x r : G) : 0 ≤ Peeling.slice L (fun t => f (x + t)) r := by
  by_cases hr : r ∈ L <;> simp [Peeling.slice, hr, hf]

omit [Fintype G] in
theorem expect_translated_slice (L : Finset G) (f : G → ℝ) (x : G) :
    (𝔼 r ∈ L, Peeling.slice L (fun t => f (x + t)) r) = cellAverage L f x := by
  apply Finset.expect_congr rfl
  intro r hr
  simp only [Peeling.slice, hr, ite_true]

omit [Fintype G] [DecidableEq G] in
theorem normalized_local_cell_cap (C : Finset G) (f F : G → ℝ) (x : G)
    (hF : ∀ r, F r ≤ f (x + r)) {u u₀ c₀ K : ℝ}
    (hu : 0 < u) (hc₀ : 0 < c₀) (hK : 0 ≤ K) (hlower : c₀ * u ≤ u₀)
    (hparent : ∀ z, cellAverage C f z ≤ K * u) (z : G) :
    cellAverage C F z / u₀ ≤ K / c₀ :=
  normalized_cell_cap hu hc₀ hK hlower ((cellAverage_le_shifted C f F x hF z).trans
    (hparent (x + z)))

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def matchedCellSpace (L S : Finset G) : Finset (G × (G × G)) := L ×ˢ (S ×ˢ S)

noncomputable def matchedFirstCell (C : Finset G) (f : G → ℝ) (z : G × (G × G)) : ℝ :=
  cellAverage C f z.1

noncomputable def matchedSecondCell (C : Finset G) (f : G → ℝ) (z : G × (G × G)) : ℝ :=
  cellAverage C f (-z.1 + z.2.1 + z.2.2)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem matchedCellSpace_nonempty {L S : Finset G} (hL : L.Nonempty) (hS : S.Nonempty) :
    (matchedCellSpace L S).Nonempty := hL.product (hS.product hS)

omit [Fintype G] [DecidableEq G] in
theorem expect_matchedFirstCell (L S C : Finset G) (hS : S.Nonempty) (f : G → ℝ) :
    (𝔼 z ∈ matchedCellSpace L S, matchedFirstCell C f z) = 𝔼 r ∈ L, cellAverage C f r := by
  simp only [matchedCellSpace, Finset.expect_product, matchedFirstCell, Finset.expect_const hS]

theorem mean_matchedFirstCell_le (L S C : Finset G) (hS : S.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ L → f x = 0) :
    (𝔼 z ∈ matchedCellSpace L S, matchedFirstCell C f z) ≤ 𝔼 r ∈ L, f r := by
  rw [expect_matchedFirstCell L S C hS]
  exact expect_cellAverage_comp_le L C hC f hf hsupport id Function.injective_id

theorem mean_matchedSecondCell_le (L S C : Finset G) (hS : S.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ L → f x = 0) :
    (𝔼 z ∈ matchedCellSpace L S, matchedSecondCell C f z) ≤ 𝔼 r ∈ L, f r := by
  have hpoint (s t : G) : (𝔼 r ∈ L, cellAverage C f (-r + s + t)) ≤ 𝔼 r ∈ L, f r :=
    expect_cellAverage_comp_le L C hC f hf hsupport (fun r => -r + s + t)
      (fun _ _ h => neg_injective (add_right_cancel (add_right_cancel h)))
  have h := Finset.expect_le_expect (fun s (_ : s ∈ S) =>
    Finset.expect_le_expect (fun t (_ : t ∈ S) => hpoint s t))
  simp only [Finset.expect_const hS] at h
  simp only [matchedCellSpace, Finset.expect_product, matchedSecondCell]
  have horder : (𝔼 r ∈ L, 𝔼 s ∈ S, 𝔼 t ∈ S, cellAverage C f (-r + s + t)) =
      𝔼 s ∈ S, 𝔼 t ∈ S, 𝔼 r ∈ L, cellAverage C f (-r + s + t) := by
    rw [Finset.expect_comm L S]
    apply Finset.expect_congr rfl
    intro s _
    exact Finset.expect_comm L S _
  rwa [horder]

theorem matched_cell_potential_le (L S C : Finset G)
    (hL : L.Nonempty) (hS : S.Nonempty) (hC : C.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hgsupport : ∀ x, x ∉ L → g x = 0) :
    (𝔼 z ∈ matchedCellSpace L S,
      (matchedFirstCell C f z * matchedSecondCell C g z) ^ (1 / 4 : ℝ)) ≤
      ((𝔼 r ∈ L, f r) * (𝔼 r ∈ L, g r)) ^ (1 / 4 : ℝ) := by
  exact expect_quarter_product_le (matchedCellSpace L S) (matchedCellSpace_nonempty hL hS)
    (matchedFirstCell C f) (matchedSecondCell C g)
    (fun z => cellAverage_nonneg C f hf z.1)
    (fun z => cellAverage_nonneg C g hg (-z.1 + z.2.1 + z.2.2))
    (mean_matchedFirstCell_le L S C hS hC f hf hfsupport)
    (mean_matchedSecondCell_le L S C hS hC g hg hgsupport)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem expect_outside_reflected_le (L : Finset G) (hsymm : -L = L) (q : G)
    {eta : ℝ} (hTV : (∑ x, |realUniformMass L (x - q) - realUniformMass L x|) ≤ eta) :
    (𝔼 r ∈ L, if -r + q ∈ L then (0 : ℝ) else 1) ≤ eta := by
  let out : G → ℝ := fun x => if x ∈ L then 0 else 1
  have hbound (x : G) : |out x| ≤ 1 := by
    dsimp [out]
    split_ifs <;> norm_num
  have hzero : (𝔼 x ∈ L, out x) = 0 := by
    calc
      _ = 𝔼 _x ∈ L, (0 : ℝ) := Finset.expect_congr rfl (fun x hx => by simp [out, hx])
      _ = 0 := by simp
  have h := abs_expect_add_sub_le L out q hbound
  rw [hzero, sub_zero, one_mul] at h
  change (𝔼 r ∈ L, out (-r + q)) ≤ eta
  rw [expect_neg_add_eq L hsymm out q]
  exact (le_abs_self _).trans (h.trans hTV)

theorem abs_reflected_restriction_le (L : Finset G) (hsymm : -L = L)
    (F : G → G → ℝ) (q : G) {M eta : ℝ} (hM : 0 ≤ M) (hF : ∀ x y, |F x y| ≤ M)
    (hTV : (∑ x, |realUniformMass L (x - q) - realUniformMass L x|) ≤ eta) :
    |(𝔼 r ∈ L, F r (-r + q)) -
      𝔼 r ∈ L, if -r + q ∈ L then F r (-r + q) else 0| ≤ M * eta := by
  rw [← Finset.expect_sub_distrib]
  have hnorm := RCLike.norm_expect_le (K := ℝ) (s := L)
    (f := fun r => F r (-r + q) - if -r + q ∈ L then F r (-r + q) else 0)
  calc
    _ ≤ 𝔼 r ∈ L, |F r (-r + q) - if -r + q ∈ L then F r (-r + q) else 0| := by
      simpa only [Real.norm_eq_abs] using hnorm
    _ ≤ 𝔼 r ∈ L, M * (if -r + q ∈ L then (0 : ℝ) else 1) := by
      apply Finset.expect_le_expect
      intro r _
      by_cases hr : -r + q ∈ L
      · simp only [hr, ite_true, sub_self, abs_zero, mul_zero, le_refl]
      · simpa only [hr, ite_false, sub_zero, mul_one] using hF r (-r + q)
    _ = M * (𝔼 r ∈ L, if -r + q ∈ L then (0 : ℝ) else 1) := (Finset.mul_expect _ _ _).symm
    _ ≤ M * eta := mul_le_mul_of_nonneg_left (expect_outside_reflected_le L hsymm q hTV) hM

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem bilinearIntegral_restrict (A B : Finset G) (a f g : G → ℝ) :
    bilinearIntegral A B a (Peeling.slice A f) (Peeling.slice B g) =
      bilinearIntegral A B a f g := by
  apply Finset.expect_congr rfl
  intro x hx
  apply Finset.expect_congr rfl
  intro y hy
  simp only [Peeling.slice, hx, hy, ite_true]

theorem bilinearIntegral_translate (A B : Finset G) (a f g : G → ℝ) (x₀ y₀ : G) :
    bilinearIntegral (A.image (fun x => x₀ + x)) (B.image (fun y => y₀ + y)) a f g =
      bilinearIntegral A B (fun z => a (x₀ + y₀ + z)) (fun x => f (x₀ + x))
        (fun y => g (y₀ + y)) := by
  unfold bilinearIntegral
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]
  apply Finset.expect_congr rfl
  intro y _
  have heq : x₀ + x + (y₀ + y) = x₀ + y₀ + (x + y) := by abel
  rw [heq]

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def matchedPairAverage (L S : Finset G) (F : G → G → ℝ) : ℝ :=
  𝔼 r ∈ L, 𝔼 s ∈ S, 𝔼 t ∈ S, F r (-r + s + t)

theorem matchedPairAverage_eq_space (L S : Finset G) (F : G → G → ℝ) :
    matchedPairAverage L S F =
      𝔼 z ∈ matchedCellSpace L S, F z.1 (-z.1 + z.2.1 + z.2.2) := by
  simp only [matchedPairAverage, matchedCellSpace, Finset.expect_product]

theorem expect_matchedPairAverage {ι : Type*} (I : Finset ι) (L S : Finset G)
    (F : ι → G → G → ℝ) :
    (𝔼 i ∈ I, matchedPairAverage L S (F i)) =
      matchedPairAverage L S (fun x y => 𝔼 i ∈ I, F i x y) := by
  unfold matchedPairAverage
  rw [Finset.expect_comm I L]
  apply Finset.expect_congr rfl
  intro r _
  rw [Finset.expect_comm I S]
  apply Finset.expect_congr rfl
  intro s _
  exact Finset.expect_comm I S _

theorem matchedPairAverage_const (L S : Finset G) (hL : L.Nonempty) (hS : S.Nonempty) (b : ℝ) :
    matchedPairAverage L S (fun _ _ => b) = b := by
  simp only [matchedPairAverage, Finset.expect_const hL, Finset.expect_const hS]

variable [Fintype G] [DecidableEq G]

theorem abs_matchedPairAverage_shift_sub_le
    (L S : Finset G) (hL : L.Nonempty) (hS : S.Nonempty) (F : G → G → ℝ)
    (u v : G) {M etaL etaS : ℝ} (hM : 0 ≤ M) (hF : ∀ x y, |F x y| ≤ M)
    (hLshift : (∑ x, |realUniformMass L (x - u) - realUniformMass L x|) ≤ etaL)
    (hSshift : (∑ x, |realUniformMass S (x - (u + v)) - realUniformMass S x|) ≤ etaS) :
    |matchedPairAverage L S (fun x y => F (x + u) (y + v)) -
      matchedPairAverage L S F| ≤ M * (etaL + etaS) := by
  have horder (H : G → G → ℝ) : matchedPairAverage L S H =
      𝔼 t ∈ S, 𝔼 r ∈ L, 𝔼 s ∈ S, H r (-r + s + t) := by
    unfold matchedPairAverage
    have hin (r : G) : (𝔼 s ∈ S, 𝔼 t ∈ S, H r (-r + s + t)) =
        𝔼 t ∈ S, 𝔼 s ∈ S, H r (-r + s + t) := Finset.expect_comm S S _
    simp_rw [hin]
    exact Finset.expect_comm L S _
  rw [horder, horder]
  apply abs_expect_sub_expect_le S hS
  intro t _
  have h := abs_expect_pair_add_sub_le L S hL hS (fun r s => F r (-r + s + t))
    u (u + v) hM (fun r s => hF r (-r + s + t)) hLshift hSshift
  have heq (r s : G) : -(r + u) + (s + (u + v)) + t = (-r + s + t) + v := by abel
  simpa only [heq] using h

end Erdos3.CellRefinement

end

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem cellAverage_div (C : Finset G) (f : G → ℝ) (u : ℝ) (x : G) :
    cellAverage C (fun y => f y / u) x = cellAverage C f x / u :=
  (Finset.expect_div C (fun c => f (x + c)) u).symm

theorem matchedSecondCell_second_moment_ge
    (L S C : Finset G) (hL : -L = L) (hS : S.Nonempty) (hC : C.Nonempty)
    (f : G → ℝ) {M eta : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ eta) :
    (𝔼 x ∈ L, cellAverage C f x ^ 2) - M ^ 2 * eta ≤
      𝔼 z ∈ matchedCellSpace L S, matchedSecondCell C f z ^ 2 := by
  have hbound (x : G) : |cellAverage C f x ^ 2| ≤ M ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (cellAverage_nonneg C f (fun y => (hf y).1) x)
      (cellAverage_le hC f (fun y => (hf y).2) x) 2
  have hshift (s : G) (hs : s ∈ S) (t : G) (ht : t ∈ S) :
      (𝔼 x ∈ L, cellAverage C f x ^ 2) - M ^ 2 * eta ≤
        𝔼 x ∈ L, cellAverage C f (-x + s + t) ^ 2 := by
    simpa only [add_assoc] using reflected_average_sub_le L hL
      (fun x => cellAverage C f x ^ 2) (s + t) (sq_nonneg M) hbound (hTV s hs t ht)
  have h := Finset.expect_le_expect (fun s (hs : s ∈ S) =>
    Finset.expect_le_expect (fun t (ht : t ∈ S) => hshift s hs t ht))
  simp only [Finset.expect_const hS] at h
  simp only [matchedCellSpace, Finset.expect_product, matchedSecondCell]
  have horder : (𝔼 x ∈ L, 𝔼 s ∈ S, 𝔼 t ∈ S, cellAverage C f (-x + s + t) ^ 2) =
      𝔼 s ∈ S, 𝔼 t ∈ S, 𝔼 x ∈ L, cellAverage C f (-x + s + t) ^ 2 := by
    rw [Finset.expect_comm L S]
    apply Finset.expect_congr rfl
    intro s _
    exact Finset.expect_comm L S _
  rwa [horder]

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def matchedIndependentAverage (L S C : Finset G) (F : G → G → ℝ) : ℝ :=
  𝔼 u ∈ C, 𝔼 v ∈ C, matchedPairAverage L S (fun x y => F (x + u) (y + v))

theorem matchedIndependentAverage_eq_average (L S C : Finset G) (F : G → G → ℝ) :
    matchedIndependentAverage L S C F =
      matchedPairAverage L S (fun x y => 𝔼 u ∈ C, 𝔼 v ∈ C, F (x + u) (y + v)) := by
  unfold matchedIndependentAverage
  simp_rw [expect_matchedPairAverage]

variable [DecidableEq G]

theorem matchedIndependentAverage_eq_cells (L S C : Finset G) (a f g : G → ℝ) :
    matchedIndependentAverage L S C (fun x y => f x * g y * a (x + y)) =
      𝔼 z ∈ matchedCellSpace L S,
        bilinearIntegral (C.image (fun t => z.1 + t))
          (C.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g := by
  rw [matchedIndependentAverage_eq_average, matchedPairAverage_eq_space]
  apply Finset.expect_congr rfl
  intro z _
  unfold bilinearIntegral
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]
  apply Finset.expect_congr rfl
  intro u _
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]

theorem expect_translated_cell (C : Finset G) (f : G → ℝ) (z : G) :
    (𝔼 x ∈ C.image (fun t => z + t), f x) = cellAverage C f z := by
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)]
  rfl

variable [Fintype G]

theorem abs_matchedIndependentAverage_sub_le
    (L S C : Finset G) (hL : L.Nonempty) (hS : S.Nonempty) (hC : C.Nonempty)
    (F : G → G → ℝ) {M etaL etaS : ℝ} (hM : 0 ≤ M) (hF : ∀ x y, |F x y| ≤ M)
    (hLshift : ∀ u ∈ C, (∑ x, |realUniformMass L (x - u) - realUniformMass L x|) ≤ etaL)
    (hSshift : ∀ u ∈ C, ∀ v ∈ C,
      (∑ x, |realUniformMass S (x - (u + v)) - realUniformMass S x|) ≤ etaS) :
    |matchedIndependentAverage L S C F - matchedPairAverage L S F| ≤ M * (etaL + etaS) := by
  calc
    _ = |(𝔼 u ∈ C, 𝔼 v ∈ C, matchedPairAverage L S (fun x y => F (x + u) (y + v))) -
        𝔼 _u ∈ C, 𝔼 _v ∈ C, matchedPairAverage L S F| := by
      rw [Finset.expect_const hC, Finset.expect_const hC]
      rfl
    _ ≤ M * (etaL + etaS) := by
      apply abs_expect_sub_expect_le C hC
      intro u hu
      apply abs_expect_sub_expect_le C hC
      intro v hv
      exact abs_matchedPairAverage_shift_sub_le L S hL hS F u v hM hF
        (hLshift u hu) (hSshift u hu v hv)

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G]

noncomputable def matchedIntegral (L S : Finset G) (a f g : G → ℝ) : ℝ :=
  matchedPairAverage L S (fun x y => f x * g y * a (x + y))

theorem matchedIntegral_sum_order (L S : Finset G) (a f g : G → ℝ) :
    matchedIntegral L S a f g =
      𝔼 s ∈ S, 𝔼 t ∈ S, 𝔼 r ∈ L, f r * g (-r + (s + t)) * a (s + t) := by
  unfold matchedIntegral matchedPairAverage
  rw [Finset.expect_comm L S]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm L S]
  apply Finset.expect_congr rfl
  intro t _
  apply Finset.expect_congr rfl
  intro r _
  dsimp only
  have heq : r + (-r + s + t) = s + t := by abel
  rw [heq, add_assoc (-r) s t]

theorem matchedIntegral_div_weights (L S : Finset G) (a f g : G → ℝ) (u v : ℝ) :
    matchedIntegral L S a (fun x => f x / u) (fun y => g y / v) =
      matchedIntegral L S a f g / (u * v) := by
  simp only [matchedIntegral_sum_order]
  have heq (r s t : G) : f r / u * (g (-r + (s + t)) / v) * a (s + t) =
      (f r * g (-r + (s + t)) * a (s + t)) / (u * v) := by ring
  simp_rw [heq, ← Finset.expect_div]

variable [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem matchedIntegral_eq_convolution (L S : Finset G) (a f g : G → ℝ)
    (hfsupport : ∀ x, x ∉ L → f x = 0) :
    matchedIntegral L S a f g =
      𝔼 s ∈ S, 𝔼 t ∈ S, a (s + t) * LocalConvolution.convolution L f g (s + t) := by
  rw [matchedIntegral_sum_order]
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro t _
  have heq (r : G) : -r + (s + t) = (s + t) - r := by abel
  simp_rw [heq]
  rw [← Finset.expect_mul, Peeling.expect_eq_total_div L (fun r => f r * g ((s + t) - r))]
  · unfold LocalConvolution.convolution
    ring
  · intro r hr
    rw [hfsupport r hr, zero_mul]

theorem abs_matchedIntegral_restrict_sub_le
    (L S : Finset G) (hsymm : -L = L) (hS : S.Nonempty) (a f g : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ eta) :
    |matchedIntegral L S a f g - matchedIntegral L S a (Peeling.slice L f) (Peeling.slice L g)| ≤
      M * eta := by
  simp only [matchedIntegral_sum_order]
  apply abs_expect_sub_expect_le S hS
  intro s hs
  apply abs_expect_sub_expect_le S hS
  intro t ht
  have htrunc :
      (𝔼 r ∈ L, Peeling.slice L f r * Peeling.slice L g (-r + (s + t)) * a (s + t)) =
        𝔼 r ∈ L, if -r + (s + t) ∈ L then f r * g (-r + (s + t)) * a (s + t) else 0 := by
    apply Finset.expect_congr rfl
    intro r hr
    by_cases hy : -r + (s + t) ∈ L <;> simp [Peeling.slice, hr, hy]
  rw [htrunc]
  exact abs_reflected_restriction_le L hsymm (fun r y => f r * g y * a (s + t)) (s + t)
    hM (fun r y => abs_unit_weighted_mul_le (hf r) (hg y) (ha (s + t))) (hTV s hs t ht)

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem matched_flat_integral_le (L S : Finset G) (A B f g : G → ℝ)
    {q : ℕ} (hq : 0 < q) {epsilon delta W M eta : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hepsilon : 0 ≤ epsilon)
    (hdelta : 0 < delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta))
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ W) (hB : ∀ x, 0 ≤ B x ∧ B x ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ M)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hfmass : (∑ x, f x) / (L.card : ℝ) = 1)
    (hflat : LocalConvolution.sumLp S (fun x => LocalConvolution.convolution L f g x - 1) q ≤ delta)
    (hmean : (𝔼 s ∈ S, 𝔼 t ∈ S, (A (s + t) - B (s + t))) ≤ eta) :
    matchedIntegral L S (fun x => A x - (1 + epsilon) * B x) f g ≤
      (1 + 2 * delta) * eta + W * (M + 2) * (1 / 2 : ℝ) ^ q := by
  have h := flat_weighted_average_le (S ×ˢ S)
    (fun z => A (z.1 + z.2)) (fun z => B (z.1 + z.2))
    (fun z => LocalConvolution.convolution L f g (z.1 + z.2)) hq
    hW hM hepsilon hdelta hdelta2 hcoeff (fun z _ => hA _) (fun z _ => hB _)
    (fun z _ => ⟨LocalConvolution.convolution_nonneg L f g hf (fun x => (hg x).1) _,
      LocalConvolution.convolution_le_of_mass L f g hf (fun x => (hg x).2) hfmass _⟩)
    hflat (by simpa only [Finset.expect_product] using hmean)
  rw [matchedIntegral_eq_convolution L S _ f g hfsupport]
  simpa only [Finset.expect_product] using h

theorem matched_flat_integral_le_normalized (L S : Finset G) (A B f g : G → ℝ)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {q : ℕ} (hq : 0 < q)
    {epsilon delta W M eta : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M) (hepsilon : 0 ≤ epsilon)
    (hdelta : 0 < delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta))
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ W) (hB : ∀ x, 0 ≤ B x ∧ B x ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hgcap : ∀ x, g x / v ≤ M)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hfmean : (𝔼 x ∈ L, f x) = u)
    (hflat : LocalConvolution.sumLp S
      (fun x => LocalConvolution.convolution L (fun y => f y / u) (fun y => g y / v) x - 1) q ≤ delta)
    (hmean : (𝔼 s ∈ S, 𝔼 t ∈ S, (A (s + t) - B (s + t))) ≤ eta) :
    matchedIntegral L S (fun x => A x - (1 + epsilon) * B x) f g ≤
      (u * v) * ((1 + 2 * delta) * eta + W * (M + 2) * (1 / 2 : ℝ) ^ q) := by
  have hnorm := LocalConvolution.normalized_mass_one L f hfsupport hu hfmean
  have h := matched_flat_integral_le L S A B (fun x => f x / u) (fun x => g x / v)
    hq hW hM hepsilon hdelta hdelta2 hcoeff hA hB
    (fun x => div_nonneg (hf x) hu.le) (fun x => ⟨div_nonneg (hg x) hv.le, hgcap x⟩)
    (fun x hx => by rw [hfsupport x hx, zero_div]) hnorm hflat hmean
  rw [matchedIntegral_div_weights] at h
  simpa only [mul_comm] using (div_le_iff₀ (mul_pos hu hv)).mp h

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G]

noncomputable def parentMatchedAverage (A B L S : Finset G) (F : G → G → ℝ) : ℝ :=
  𝔼 x ∈ A, 𝔼 y ∈ B, matchedPairAverage L S (fun r q => F (x + r) (y + q))

theorem parentMatchedAverage_eq_average (A B L S : Finset G) (F : G → G → ℝ) :
    parentMatchedAverage A B L S F =
      matchedPairAverage L S (fun r q => 𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + q)) := by
  unfold parentMatchedAverage
  simp_rw [expect_matchedPairAverage]

theorem parentMatchedAverage_eq_integrals (A B L S : Finset G) (a f g : G → ℝ) :
    parentMatchedAverage A B L S (fun x y => f x * g y * a (x + y)) =
      𝔼 x ∈ A, 𝔼 y ∈ B, matchedIntegral L S (fun z => a (x + y + z))
        (fun r => f (x + r)) (fun q => g (y + q)) := by
  unfold parentMatchedAverage
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  unfold matchedIntegral
  apply congrArg (matchedPairAverage L S)
  funext r q
  dsimp only
  rw [show (x + r) + (y + q) = x + y + (r + q) by abel]

variable [DecidableEq G]

noncomputable def parentTruncatedIntegral (A B L S : Finset G) (a f g : G → ℝ) : ℝ :=
  𝔼 x ∈ A, 𝔼 y ∈ B, matchedIntegral L S (fun z => a (x + y + z))
    (Peeling.slice L (fun r => f (x + r))) (Peeling.slice L (fun q => g (y + q)))

variable [Fintype G]

theorem abs_parentMatchedAverage_sub_le
    (A B L S : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
    (F : G → G → ℝ) {M etaA etaB : ℝ} (hM : 0 ≤ M) (hF : ∀ x y, |F x y| ≤ M)
    (hAshift : ∀ r ∈ L, (∑ x, |realUniformMass A (x - r) - realUniformMass A x|) ≤ etaA)
    (hBshift : ∀ r ∈ L, ∀ s ∈ S, ∀ t ∈ S,
      (∑ y, |realUniformMass B (y - (-r + s + t)) - realUniformMass B y|) ≤ etaB) :
    |parentMatchedAverage A B L S F - 𝔼 x ∈ A, 𝔼 y ∈ B, F x y| ≤ M * (etaA + etaB) := by
  rw [parentMatchedAverage_eq_average]
  calc
    _ = |matchedPairAverage L S (fun r q => 𝔼 x ∈ A, 𝔼 y ∈ B, F (x + r) (y + q)) -
        matchedPairAverage L S (fun _ _ => 𝔼 x ∈ A, 𝔼 y ∈ B, F x y)| := by
      rw [matchedPairAverage_const L S hL hS]
    _ ≤ M * (etaA + etaB) := by
      unfold matchedPairAverage
      apply abs_expect_sub_expect_le L hL
      intro r hr
      apply abs_expect_sub_expect_le S hS
      intro s hs
      apply abs_expect_sub_expect_le S hS
      intro t ht
      exact abs_expect_pair_add_sub_le A B hA hB F r (-r + s + t) hM hF
        (hAshift r hr) (hBshift r hr s hs t ht)

theorem abs_parentMatchedAverage_sub_truncated_le
    (A B L S : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hsymm : -L = L) (hS : S.Nonempty)
    (a f g : G → ℝ) {M etaL : ℝ} (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ etaL) :
    |parentMatchedAverage A B L S (fun x y => f x * g y * a (x + y)) -
      parentTruncatedIntegral A B L S a f g| ≤ M * etaL := by
  rw [parentMatchedAverage_eq_integrals]
  unfold parentTruncatedIntegral
  apply abs_expect_sub_expect_le A hA
  intro x _
  apply abs_expect_sub_expect_le B hB
  intro y _
  exact abs_matchedIntegral_restrict_sub_le L S hsymm hS _ _ _ hM
    (fun z => ha (x + y + z)) (fun r => hf (x + r)) (fun q => hg (y + q)) hTV

theorem parent_integral_truncated_comparison
    (A B L S : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
    (hsymm : -L = L) (a f g : G → ℝ) {M etaA etaB etaL : ℝ} (hM : 0 ≤ M)
    (ha : ∀ x, |a x| ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hAshift : ∀ r ∈ L, (∑ x, |realUniformMass A (x - r) - realUniformMass A x|) ≤ etaA)
    (hBshift : ∀ r ∈ L, ∀ s ∈ S, ∀ t ∈ S,
      (∑ y, |realUniformMass B (y - (-r + s + t)) - realUniformMass B y|) ≤ etaB)
    (hLshift : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ etaL) :
    |bilinearIntegral A B a f g - parentTruncatedIntegral A B L S a f g| ≤
      M * (etaA + etaB + etaL) := by
  have hfirst := abs_parentMatchedAverage_sub_le A B L S hA hB hL hS
    (fun x y => f x * g y * a (x + y)) hM
    (fun x y => abs_unit_weighted_mul_le (hf x) (hg y) (ha (x + y))) hAshift hBshift
  have hsecond := abs_parentMatchedAverage_sub_truncated_le A B L S hA hB hsymm hS a f g
    hM ha hf hg hLshift
  calc
    _ ≤ |bilinearIntegral A B a f g -
          parentMatchedAverage A B L S (fun x y => f x * g y * a (x + y))| +
        |parentMatchedAverage A B L S (fun x y => f x * g y * a (x + y)) -
          parentTruncatedIntegral A B L S a f g| := abs_sub_le _ _ _
    _ ≤ M * (etaA + etaB) + M * etaL :=
      add_le_add (by simpa only [bilinearIntegral, abs_sub_comm] using hfirst) hsecond
    _ = _ := by ring

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def centerSlice (L : Finset G) (f : G → ℝ) (x : G) : G → ℝ :=
  Peeling.slice L (fun r => f (x + r))

theorem centerSlice_bounds (L : Finset G) (f : G → ℝ)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (x r : G) :
    0 ≤ centerSlice L f x r ∧ centerSlice L f x r ≤ 1 := by
  exact ⟨translated_slice_nonneg L f (fun t => (hf t).1) x r,
    (translated_slice_le L f (fun t => (hf t).1) x r).trans (hf (x + r)).2⟩

theorem centerSlice_supported (L : Finset G) (f : G → ℝ) (x : G) :
    ∀ r, r ∉ L → centerSlice L f x r = 0 := by
  intro r hr
  simp only [centerSlice, Peeling.slice, hr, ite_false]

theorem centerSlice_mean (L : Finset G) (f : G → ℝ) (x : G) :
    (𝔼 r ∈ L, centerSlice L f x r) = cellAverage L f x :=
  expect_translated_slice L f x

theorem centerSlice_normalized_cap (L : Finset G) (f : G → ℝ)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (x : G) {U c₀ M : ℝ}
    (hU : 0 < U) (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hcap : 1 ≤ M * (c₀ * U)) (hlower : c₀ * U ≤ cellAverage L f x) (r : G) :
    centerSlice L f x r / cellAverage L f x ≤ M := by
  have hmean : 0 < cellAverage L f x := (mul_pos hc₀ hU).trans_le hlower
  apply (div_le_iff₀ hmean).mpr
  exact (centerSlice_bounds L f hf x r).2.trans
    (hcap.trans (mul_le_mul_of_nonneg_left hlower hM))

noncomputable def centerPotential (L : Finset G) (f g : G → ℝ) (z : G × G) : ℝ :=
  (cellAverage L f z.1 * cellAverage L g z.2) ^ (1 / 4 : ℝ)

noncomputable def centerMatchedIntegral (L S : Finset G) (a f g : G → ℝ) (z : G × G) : ℝ :=
  matchedIntegral L S (fun r => a (z.1 + z.2 + r)) (centerSlice L f z.1) (centerSlice L g z.2)

noncomputable def centerChildIntegral (L S : Finset G) (a f g : G → ℝ)
    (z : G × G) (C : Finset G) : ℝ :=
  𝔼 t ∈ matchedCellSpace L S,
    bilinearIntegral (C.image (fun r => t.1 + r))
      (C.image (fun r => (-t.1 + t.2.1 + t.2.2) + r))
      (fun r => a (z.1 + z.2 + r)) (centerSlice L f z.1) (centerSlice L g z.2)

noncomputable def centerChildPotential (L S : Finset G) (f g : G → ℝ)
    (z : G × G) (C : Finset G) : ℝ :=
  𝔼 t ∈ matchedCellSpace L S,
    (matchedFirstCell C (centerSlice L f z.1) t *
      matchedSecondCell C (centerSlice L g z.2) t) ^ (1 / 4 : ℝ)

theorem centerMatchedIntegral_mean (B L S : Finset G) (a f g : G → ℝ) :
    (𝔼 z ∈ B ×ˢ B, centerMatchedIntegral L S a f g z) =
      parentTruncatedIntegral B B L S a f g := by
  rw [Finset.expect_product]
  rfl

omit [DecidableEq G] in
theorem centerPotential_nonneg (L : Finset G) (f g : G → ℝ)
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r) (z : G × G) :
    0 ≤ centerPotential L f g z :=
  Real.rpow_nonneg (mul_nonneg (cellAverage_nonneg L f hf z.1) (cellAverage_nonneg L g hg z.2)) _

variable [Fintype G]

theorem centerPotential_mean_le (B L : Finset G) (hB : B.Nonempty) (hL : L.Nonempty)
    (f g : G → ℝ) (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (hfsupport : ∀ r, r ∉ B → f r = 0) (hgsupport : ∀ r, r ∉ B → g r = 0) :
    (𝔼 z ∈ B ×ˢ B, centerPotential L f g z) ≤
      ((𝔼 r ∈ B, f r) * (𝔼 r ∈ B, g r)) ^ (1 / 4 : ℝ) := by
  simpa only [Finset.expect_product, centerPotential] using
    parent_cell_potential_le B L hB hL f g hf hg hfsupport hgsupport

theorem centerChildPotential_le (L S C : Finset G)
    (hL : L.Nonempty) (hS : S.Nonempty) (hC : C.Nonempty)
    (f g : G → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (z : G × G) : centerChildPotential L S f g z C ≤ centerPotential L f g z := by
  have h := matched_cell_potential_le L S C hL hS hC (centerSlice L f z.1) (centerSlice L g z.2)
    (fun r => (centerSlice_bounds L f hf z.1 r).1) (fun r => (centerSlice_bounds L g hg z.2 r).1)
    (centerSlice_supported L f z.1) (centerSlice_supported L g z.2)
  simpa only [centerChildPotential, centerPotential, centerSlice_mean] using h

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem bilinearIntegral_translated_centerSlices (C : Finset G) (a f g : G → ℝ) (x y : G) :
    bilinearIntegral (C.image (fun r => x + r)) (C.image (fun r => y + r)) a f g =
      bilinearIntegral C C (fun r => a (x + y + r)) (centerSlice C f x) (centerSlice C g y) := by
  rw [bilinearIntegral_translate]
  exact (bilinearIntegral_restrict C C (fun r => a (x + y + r))
    (fun r => f (x + r)) (fun r => g (y + r))).symm

theorem centerChildIntegral_eq_rebased (L S C : Finset G) (a f g : G → ℝ) (z : G × G) :
    centerChildIntegral L S a f g z C =
      𝔼 t ∈ matchedCellSpace L S,
        bilinearIntegral C C (fun r => a (z.1 + z.2 + (t.2.1 + t.2.2) + r))
          (centerSlice C (centerSlice L f z.1) t.1)
          (centerSlice C (centerSlice L g z.2) (-t.1 + t.2.1 + t.2.2)) := by
  unfold centerChildIntegral
  apply Finset.expect_congr rfl
  intro t _
  rw [bilinearIntegral_translated_centerSlices]
  congr 1
  funext r
  congr 1
  abel

theorem centerChildPotential_eq_rebased (L S C : Finset G) (f g : G → ℝ) (z : G × G) :
    centerChildPotential L S f g z C =
      𝔼 t ∈ matchedCellSpace L S,
        ((𝔼 r ∈ C, centerSlice C (centerSlice L f z.1) t.1 r) *
          (𝔼 r ∈ C, centerSlice C (centerSlice L g z.2) (-t.1 + t.2.1 + t.2.2) r)) ^ (1 / 4 : ℝ) := by
  simp only [centerSlice_mean, centerChildPotential, matchedFirstCell, matchedSecondCell]

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

def CellBilinearBound (C : Finset G) (a : G → ℝ) (T : ℝ) : Prop :=
  ∀ origin : G, ∀ f g : G → ℝ,
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
    (∀ x, x ∉ C → f x = 0) → (∀ x, x ∉ C → g x = 0) →
    bilinearIntegral C C (fun x => a (origin + x)) f g ≤
      T * ((𝔼 x ∈ C, f x) * (𝔼 x ∈ C, g x)) ^ (1 / 4 : ℝ)

theorem CellBilinearBound.mono {C : Finset G} {a : G → ℝ} {T U : ℝ}
    (h : CellBilinearBound C a T) (hTU : T ≤ U) : CellBilinearBound C a U := by
  intro origin f g hf hg hfs hgs
  exact (h origin f g hf hg hfs hgs).trans (mul_le_mul_of_nonneg_right hTU
    (Real.rpow_nonneg (mul_nonneg (Finset.expect_nonneg (fun x _ => (hf x).1))
      (Finset.expect_nonneg (fun x _ => (hg x).1))) _))

theorem cellBilinearBound_of_upper (C : Finset G) (hC : C.Nonempty)
    (a : G → ℝ) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ x, a x ≤ M) :
    CellBilinearBound C a M := by
  intro origin f g hf hg _ _
  have hu : 0 ≤ 𝔼 x ∈ C, f x := Finset.expect_nonneg (fun x _ => (hf x).1)
  have hv : 0 ≤ 𝔼 x ∈ C, g x := Finset.expect_nonneg (fun x _ => (hg x).1)
  have hu1 : (𝔼 x ∈ C, f x) ≤ 1 :=
    (Finset.expect_le_expect (fun x (_ : x ∈ C) => (hf x).2)).trans_eq (Finset.expect_const hC 1)
  have hv1 : (𝔼 x ∈ C, g x) ≤ 1 :=
    (Finset.expect_le_expect (fun x (_ : x ∈ C) => (hg x).2)).trans_eq (Finset.expect_const hC 1)
  have hprod : (𝔼 x ∈ C, f x) * (𝔼 x ∈ C, g x) ≤ 1 := by nlinarith
  have hpower := Real.self_le_rpow_of_le_one (mul_nonneg hu hv) hprod (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h := bilinearIntegral_le C C (fun x => a (origin + x)) f g
    (fun x => ha (origin + x)) (fun x => (hf x).1) (fun x => (hg x).1)
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpower hM)

variable [DecidableEq G]

theorem translated_integral_le_of_cellBilinearBound
    (C : Finset G) (a f g : G → ℝ) (origin x y : G) {T : ℝ}
    (hbound : CellBilinearBound C a T)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    bilinearIntegral (C.image (fun r => x + r)) (C.image (fun r => y + r))
        (fun r => a (origin + r)) f g ≤
      T * (cellAverage C f x * cellAverage C g y) ^ (1 / 4 : ℝ) := by
  rw [bilinearIntegral_translated_centerSlices]
  have h := hbound (origin + (x + y)) (centerSlice C f x) (centerSlice C g y)
    (centerSlice_bounds C f hf x) (centerSlice_bounds C g hg y)
    (centerSlice_supported C f x) (centerSlice_supported C g y)
  simpa only [centerSlice_mean, add_assoc] using h

theorem centerChildIntegral_le_of_cellBilinearBound
    (L S C : Finset G) (a f g : G → ℝ) (origin : G) (z : G × G) {T : ℝ}
    (hbound : CellBilinearBound C a T)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    centerChildIntegral L S (fun r => a (origin + r)) f g z C ≤
      T * centerChildPotential L S f g z C := by
  rw [centerChildIntegral_eq_rebased, centerChildPotential_eq_rebased]
  calc
    _ ≤ 𝔼 t ∈ matchedCellSpace L S,
        T * ((𝔼 r ∈ C, centerSlice C (centerSlice L f z.1) t.1 r) *
          (𝔼 r ∈ C, centerSlice C (centerSlice L g z.2) (-t.1 + t.2.1 + t.2.2) r)) ^ (1 / 4 : ℝ) := by
      apply Finset.expect_le_expect
      intro t _
      have h := hbound (origin + (z.1 + z.2 + (t.2.1 + t.2.2)))
        (centerSlice C (centerSlice L f z.1) t.1)
        (centerSlice C (centerSlice L g z.2) (-t.1 + t.2.1 + t.2.2))
        (centerSlice_bounds C _ (centerSlice_bounds L f hf z.1) t.1)
        (centerSlice_bounds C _ (centerSlice_bounds L g hg z.2) (-t.1 + t.2.1 + t.2.2))
        (centerSlice_supported C _ t.1)
        (centerSlice_supported C _ (-t.1 + t.2.1 + t.2.2))
      simpa only [add_assoc] using h
    _ = _ := (Finset.mul_expect _ _ T).symm

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] {I : Type*}

theorem finite_cell_refinement (carrier : I → Finset G) (family : ℕ → I → Prop)
    (a : G → ℝ) (n : ℕ) {W rho error : ℝ}
    (hW : 0 ≤ W) (hrho : 0 ≤ rho) (hrho1 : rho < 1) (herror : 0 ≤ error)
    (ha : ∀ r, a r ≤ W)
    (hnonempty : ∀ j C, family j C → (carrier C).Nonempty)
    (hstep : ∀ j, j < n → ∀ T : ℝ, 0 ≤ T →
      (∀ C, family (j + 1) C → CellBilinearBound (carrier C) a T) →
      ∀ C, family j C → CellBilinearBound (carrier C) a (rho * T + error)) :
    ∀ C, family 0 C →
      CellBilinearBound (carrier C) a (rho ^ n * W + error / (1 - rho)) := by
  have hgap : 0 < 1 - rho := by linarith
  have herr : 0 ≤ error / (1 - rho) := div_nonneg herror hgap.le
  have aux : ∀ k j : ℕ, j + k ≤ n → ∀ C, family j C →
      CellBilinearBound (carrier C) a (rho ^ k * W + error / (1 - rho)) := by
    intro k
    induction k with
    | zero =>
      intro j _ C hC
      apply (cellBilinearBound_of_upper (carrier C) (hnonempty j C hC) a hW ha).mono
      simpa only [pow_zero, one_mul] using le_add_of_nonneg_right herr
    | succ k ih =>
      intro j hj C hC
      have hT : 0 ≤ rho ^ k * W + error / (1 - rho) :=
        add_nonneg (mul_nonneg (pow_nonneg hrho _) hW) herr
      have h := hstep j (by omega) _ hT
        (fun D hD => ih (j + 1) (by omega) D hD) C hC
      apply h.mono
      apply le_of_eq
      rw [pow_succ]
      field_simp
      ring
  exact aux n 0 (by omega)

theorem refinement_coefficient_le {rho W error Q R : ℝ} {n : ℕ}
    (hrho : 0 ≤ rho) (hrho1 : rho < 1) (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q)
    (hdepth : Q + R ≤ (1 - rho) * n)
    (herror : error ≤ (1 - rho) * Real.exp (-R)) :
    rho ^ n * W + error / (1 - rho) ≤ 2 * Real.exp (-R) := by
  have hgap : 0 < 1 - rho := by linarith
  have hrhoExp : rho ≤ Real.exp (-(1 - rho)) := by
    linarith [Real.add_one_le_exp (-(1 - rho))]
  have hdecay : rho ^ n * W ≤ Real.exp (-R) := by
    calc
      _ ≤ (Real.exp (-(1 - rho))) ^ n * Real.exp Q :=
        mul_le_mul (pow_le_pow_left₀ hrho hrhoExp _) hWcap hW (by positivity)
      _ = Real.exp ((n : ℝ) * (-(1 - rho)) + Q) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hnoise : error / (1 - rho) ≤ Real.exp (-R) :=
    (div_le_iff₀ hgap).mpr (by simpa only [mul_comm] using herror)
  linarith

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators Pointwise NNReal

variable {N : ℕ} [NeZero N]

theorem bohr_parent_truncated_comparison
    (B L S : CyclicBohr.Set N) (hB : B.IsRankRegular) (hL : L.IsRankRegular)
    {ell sigma delta : ℝ≥0}
    (hLB : L.carrier ⊆ (B.ndilate ell).carrier)
    (hSB : S.carrier ⊆ (B.ndilate sigma).carrier)
    (hSL : S.carrier ⊆ (L.ndilate delta).carrier)
    (hparent : ell + sigma + sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (hlocal : delta + delta ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (a f g : ZMod N → ℝ) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |bilinearIntegral B.carrier B.carrier a f g -
      parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤
      M * (2 * (400 * (max B.rank 1 : ℕ) * ((ell + sigma + sigma : ℝ≥0) : ℝ)) +
        400 * (max L.rank 1 : ℕ) * ((delta + delta : ℝ≥0) : ℝ)) := by
  have hsymm : -L.carrier = L.carrier := by
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp h
      exact (L.neg_mem_iff y).2 hy
    · intro h
      exact Finset.mem_neg.mpr ⟨-x, (L.neg_mem_iff x).2 h, neg_neg x⟩
  have hfirst : ∀ r ∈ L.carrier,
      (∑ x, |realUniformMass B.carrier (x - r) - realUniformMass B.carrier x|) ≤
        400 * (max B.rank 1 : ℕ) * ((ell + sigma + sigma : ℝ≥0) : ℝ) := by
    intro r hr
    apply CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hB hparent
    exact CyclicBohr.Set.carrier_ndilate_mono
      (show ell ≤ ell + sigma + sigma from (le_self_add).trans le_self_add) (hLB hr)
  have hsecond : ∀ r ∈ L.carrier, ∀ s ∈ S.carrier, ∀ t ∈ S.carrier,
      (∑ x, |realUniformMass B.carrier (x - (-r + s + t)) - realUniformMass B.carrier x|) ≤
        400 * (max B.rank 1 : ℕ) * ((ell + sigma + sigma : ℝ≥0) : ℝ) := by
    intro r hr s hs t ht
    apply CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hB hparent
    have hmem := CyclicBohr.Set.sub_mem_ndilate
      (CyclicBohr.Set.add_mem_ndilate (hSB hs) (hSB ht)) (hLB hr)
    have hscale : sigma + sigma + ell = ell + sigma + sigma := by ac_rfl
    have hpoint : (s + t) - r = -r + s + t := by abel
    rwa [hscale, hpoint] at hmem
  have hboundary : ∀ s ∈ S.carrier, ∀ t ∈ S.carrier,
      (∑ x, |realUniformMass L.carrier (x - (s + t)) - realUniformMass L.carrier x|) ≤
        400 * (max L.rank 1 : ℕ) * ((delta + delta : ℝ≥0) : ℝ) := by
    intro s hs t ht
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hL hlocal
      (CyclicBohr.Set.add_mem_ndilate (hSL hs) (hSL ht))
  have h := parent_integral_truncated_comparison B.carrier B.carrier L.carrier S.carrier
    B.carrier_nonempty B.carrier_nonempty L.carrier_nonempty S.carrier_nonempty hsymm
    a f g hM ha hf hg hfirst hsecond hboundary
  simpa only [two_mul] using h

theorem bohr_matched_independent_integral_error
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular) (hS : S.IsRankRegular)
    (C : Finset (ZMod N)) (hC : C.Nonempty) {ell sigma : ℝ≥0}
    (hCL : C ⊆ (L.ndilate ell).carrier) (hCS : C ⊆ (S.ndilate sigma).carrier)
    (hell : ell ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hsigma : sigma + sigma ≤ 1 / (100 * (2 * max S.rank 1 : ℕ) : ℝ≥0))
    (a f g : ZMod N → ℝ) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
        bilinearIntegral (C.image (fun t => z.1 + t))
          (C.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
      matchedIntegral L.carrier S.carrier a f g| ≤
      M * (400 * (max L.rank 1 : ℕ) * (ell : ℝ) +
        400 * (max S.rank 1 : ℕ) * ((sigma + sigma : ℝ≥0) : ℝ)) := by
  have hfirst : ∀ u ∈ C,
      (∑ x, |realUniformMass L.carrier (x - u) - realUniformMass L.carrier x|) ≤
        400 * (max L.rank 1 : ℕ) * (ell : ℝ) := by
    intro u hu
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hL hell (hCL hu)
  have hsecond : ∀ u ∈ C, ∀ v ∈ C,
      (∑ x, |realUniformMass S.carrier (x - (u + v)) - realUniformMass S.carrier x|) ≤
        400 * (max S.rank 1 : ℕ) * ((sigma + sigma : ℝ≥0) : ℝ) := by
    intro u hu v hv
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hS hsigma
      (CyclicBohr.Set.add_mem_ndilate (hCS hu) (hCS hv))
  have h := abs_matchedIndependentAverage_sub_le L.carrier S.carrier C L.carrier_nonempty
    S.carrier_nonempty hC (fun x y => f x * g y * a (x + y)) hM
    (fun x y => abs_unit_weighted_mul_le (hf x) (hg y) (ha (x + y))) hfirst hsecond
  rw [matchedIndependentAverage_eq_cells] at h
  exact h

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_bohr_matching_scales_with_scales
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    {M epsilon : ℝ} (hM : 0 ≤ M) (hepsilon : 0 < epsilon)
    (kappa tau : ℝ≥0) (hkappa0 : 0 < kappa)
    (hkappaScale : kappa ≤ localizedAverageScale B.rank M (epsilon / 4))
    (htau0 : 0 < tau) (htau : tau ≤ kappa / 2) :
    ∃ L S : CyclicBohr.Set N,
      L.frequencies = B.frequencies ∧ S.frequencies = B.frequencies ∧
      L.IsRankRegular ∧ S.IsRankRegular ∧ 0 < L.radius ∧ 0 < S.radius ∧
      (kappa : ℝ) * B.radius / 6 ≤ L.radius ∧ L.radius ≤ (kappa : ℝ) * B.radius / 3 ∧
      (kappa : ℝ) * (tau : ℝ) * B.radius / 12 ≤ S.radius ∧ S.radius ≤ (tau : ℝ) * L.radius ∧
      L.carrier ⊆ (B.ndilate (kappa / 3)).carrier ∧
      S.carrier ⊆ (L.ndilate tau).carrier ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ M) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |bilinearIntegral B.carrier B.carrier a f g -
          parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤ epsilon := by
  obtain ⟨_, hlimit, hbound⟩ := localizedAverageScale_spec B.rank hM
    (show 0 < epsilon / 4 by positivity)
  have hkappa := hkappaScale.trans hlimit
  have hscaleR : (kappa : ℝ) ≤ localizedAverageScale B.rank M (epsilon / 4) := by
    exact_mod_cast hkappaScale
  have herror : M * (400 * (max B.rank 1 : ℕ) * (kappa : ℝ)) ≤ epsilon / 4 := by
    apply le_trans _ hbound
    gcongr
  have hkappaR : (0 : ℝ) < kappa := by exact_mod_cast hkappa0
  have hkappa1 : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)
  have hell0 : 0 < kappa / 3 := div_pos hkappa0 (by norm_num)
  have hell1 : kappa / 3 ≤ 1 :=
    (div_le_self (by positivity) (by norm_num)).trans hkappa1
  obtain ⟨L, hLfreq, hLreg, hLlo, hLhi, hLB, _⟩ :=
    B.exists_controlled_regular_subdilate hBpos (kappa / 3) hell0 hell1
  change (kappa : ℝ) / 3 * B.radius / 2 ≤ L.radius at hLlo
  change L.radius ≤ (kappa : ℝ) / 3 * B.radius at hLhi
  have hLlower : (kappa : ℝ) * B.radius / 6 ≤ L.radius := by nlinarith [hLlo]
  have hLupper : L.radius ≤ (kappa : ℝ) * B.radius / 3 := by nlinarith [hLhi]
  have hLpos : 0 < L.radius := (show 0 < (kappa : ℝ) * B.radius / 6 by positivity).trans_le hLlower
  have hLrank : L.rank = B.rank := by simp only [CyclicBohr.Set.rank, hLfreq]
  have htau1 : tau ≤ 1 := htau.trans
    ((div_le_self (by positivity) (by norm_num)).trans hkappa1)
  have htauR : (0 : ℝ) < tau := by exact_mod_cast htau0
  obtain ⟨S, hSfreq, hSreg, hSlo, hShi, hSL, _⟩ :=
    L.exists_controlled_regular_subdilate hLpos tau htau0 htau1
  have hSpos : 0 < S.radius :=
    (show 0 < (tau : ℝ) * L.radius / 2 by positivity).trans_le hSlo
  have hSlower : (kappa : ℝ) * (tau : ℝ) * B.radius / 12 ≤ S.radius := by
    have h := mul_le_mul_of_nonneg_left hLlower (show (0 : ℝ) ≤ tau / 2 by positivity)
    nlinarith [hSlo]
  have hSLbase : S.carrier ⊆ L.carrier := by
    have h := hSL.trans (CyclicBohr.Set.carrier_ndilate_mono (B := L) htau1)
    simpa only [CyclicBohr.Set.ndilate_one] using h
  refine ⟨L, S, hLfreq, hSfreq.trans hLfreq, hLreg, hSreg, hLpos, hSpos,
    hLlower, hLupper, hSlower, hShi, hLB, hSL, ?_⟩
  intro a f g ha hf hg
  have hthirds : kappa / 3 + kappa / 3 + kappa / 3 = kappa := by ring
  have htaus : tau + tau ≤ kappa := by
    have h := add_le_add htau htau
    simpa only [add_halves] using h
  have hparent : kappa / 3 + kappa / 3 + kappa / 3 ≤
      1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0) := by rwa [hthirds]
  have hlocal : tau + tau ≤
      1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) := by
    rw [hLrank]
    exact htaus.trans hkappa
  have h := bohr_parent_truncated_comparison B L S hB hLreg hLB (hSLbase.trans hLB) hSL
    hparent hlocal a f g hM ha hf hg
  rw [hthirds, hLrank] at h
  have htausR : ((tau + tau : ℝ≥0) : ℝ) ≤ kappa := by exact_mod_cast htaus
  have hlocalError : M * (400 * (max B.rank 1 : ℕ) * ((tau + tau : ℝ≥0) : ℝ)) ≤ epsilon / 4 := by
    apply le_trans _ herror
    gcongr
  exact h.trans (by nlinarith [herror, hlocalError])

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

theorem localizedAverageScale_mono_error (rank : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Monotone (fun epsilon : ℝ => localizedAverageScale rank R epsilon) := by
  intro a b hab
  unfold localizedAverageScale
  apply Real.toNNReal_mono
  exact min_le_min le_rfl (div_le_div_of_nonneg_right hab (by positivity))

theorem localizedAverageScale_exp_lower_of_error (rank : ℕ) {W A E epsilon : ℝ}
    (hW : 0 ≤ W) (hWA : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hepsilon : Real.exp (-E) / 2 ≤ epsilon) :
    Real.exp (-((rank : ℝ) + A + E + 1600)) ≤ (localizedAverageScale rank W epsilon : ℝ) := by
  apply (localizedAverageScale_exp_lower rank hW hWA hA hE).trans
  exact_mod_cast localizedAverageScale_mono_error rank hW hepsilon

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped NNReal

noncomputable def outerMatchingScale (rank : ℕ) (W epsilon : ℝ) (scale : ℝ≥0) : ℝ≥0 :=
  min scale (localizedAverageScale rank W (epsilon / 4))

theorem outerMatchingScale_spec (rank : ℕ) {W epsilon : ℝ} {scale : ℝ≥0}
    (hW : 0 ≤ W) (hepsilon : 0 < epsilon) (hscale : 0 < scale) :
    0 < outerMatchingScale rank W epsilon scale ∧
      outerMatchingScale rank W epsilon scale ≤ scale ∧
      outerMatchingScale rank W epsilon scale ≤ localizedAverageScale rank W (epsilon / 4) := by
  exact ⟨lt_min hscale (localizedAverageScale_spec rank hW (show 0 < epsilon / 4 by positivity)).1,
    min_le_left _ _, min_le_right _ _⟩

noncomputable def outerMatchingScaleLoss (rank : ℕ) (A E T : ℝ) : ℝ :=
  T + rank + A + E + 1602

theorem outerMatchingScaleLoss_nonneg (rank : ℕ) {A E T : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    0 ≤ outerMatchingScaleLoss rank A E T := by
  unfold outerMatchingScaleLoss
  positivity

theorem outerMatchingScale_exp_lower (rank : ℕ) {W A E T : ℝ} {scale : ℝ≥0}
    (hW : 0 ≤ W) (hcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hscale : Real.exp (-T) ≤ (scale : ℝ)) :
    Real.exp (-outerMatchingScaleLoss rank A E T) ≤
      (outerMatchingScale rank W (Real.exp (-E)) scale : ℝ) := by
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have herror : Real.exp (-(E + 2)) / 2 ≤ Real.exp (-E) / 4 := by
    have h := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg (-E))
    rw [← Real.exp_add] at h
    have heq : -E + -2 = -(E + 2) := by ring
    rw [heq] at h
    linarith
  have hlocal := localizedAverageScale_exp_lower_of_error rank hW hcap hA
    (show 0 ≤ E + 2 by positivity) herror
  change _ ≤ min (scale : ℝ) (localizedAverageScale rank W (Real.exp (-E) / 4) : ℝ)
  apply le_min
  · apply le_trans _ hscale
    apply Real.exp_le_exp.mpr
    unfold outerMatchingScaleLoss
    have hrank : (0 : ℝ) ≤ rank := Nat.cast_nonneg rank
    linarith
  · apply le_trans _ hlocal
    apply Real.exp_le_exp.mpr
    unfold outerMatchingScaleLoss
    linarith

end Erdos3.CellRefinement

end

section

namespace Erdos3.LocalConvolution

open scoped NNReal

noncomputable def controlledLocalMomentScale (rank : ℕ) (M delta : ℝ) : ℝ≥0 :=
  localizedAverageScale rank M (min (delta / 2) (localMomentGain delta) / 3) / 2

noncomputable def localMomentErrorBudget (delta : ℝ) : ℝ :=
  -Real.log (2 * min (delta / 2) (localMomentGain delta) / 3)

theorem controlledLocalMomentScale_spec (rank : ℕ) {M delta : ℝ}
    (hM : 0 ≤ M) (hdelta : 0 < delta) :
    0 < controlledLocalMomentScale rank M delta ∧
      controlledLocalMomentScale rank M delta + controlledLocalMomentScale rank M delta ≤
        1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      1200 * (max rank 1 : ℕ) *
          ((controlledLocalMomentScale rank M delta + controlledLocalMomentScale rank M delta : ℝ≥0) : ℝ) * M ≤
        min (delta / 2) (localMomentGain delta) := by
  have hc : 0 < min (delta / 2) (localMomentGain delta) :=
    lt_min (by positivity) (localMomentGain_pos delta)
  obtain ⟨hr, hsmall, herror⟩ := localizedAverageScale_spec rank hM
    (show 0 < min (delta / 2) (localMomentGain delta) / 3 by positivity)
  have heq : controlledLocalMomentScale rank M delta + controlledLocalMomentScale rank M delta =
      localizedAverageScale rank M (min (delta / 2) (localMomentGain delta) / 3) := by
    unfold controlledLocalMomentScale
    ring
  refine ⟨div_pos hr (by norm_num), ?_, ?_⟩
  · rwa [heq]
  · rw [heq]
    nlinarith

theorem localMomentErrorBudget_spec {delta : ℝ} (hdelta : 0 < delta) :
    0 ≤ localMomentErrorBudget delta ∧
      Real.exp (-localMomentErrorBudget delta) / 2 = min (delta / 2) (localMomentGain delta) / 3 := by
  have hc : 0 < min (delta / 2) (localMomentGain delta) :=
    lt_min (by positivity) (localMomentGain_pos delta)
  have hc1 : min (delta / 2) (localMomentGain delta) ≤ 1 / 2 :=
    (min_le_right _ _).trans (localMomentGain_le_half delta)
  unfold localMomentErrorBudget
  constructor
  · exact neg_nonneg.mpr (Real.log_nonpos (by positivity) (by linarith))
  · rw [neg_neg, Real.exp_log (by positivity)]
    ring

theorem controlledLocalMomentScale_exp_lower (rank : ℕ) {M delta A : ℝ}
    (hM : 0 ≤ M) (hcap : M ≤ Real.exp A) (hA : 0 ≤ A) (hdelta : 0 < delta) :
    Real.exp (-((rank : ℝ) + A + localMomentErrorBudget delta + 1602)) ≤
      (controlledLocalMomentScale rank M delta : ℝ) := by
  obtain ⟨hE, hEeq⟩ := localMomentErrorBudget_spec hdelta
  have hbase := localizedAverageScale_exp_lower rank hM hcap hA hE
  rw [hEeq] at hbase
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  calc
    _ = Real.exp (-((rank : ℝ) + A + localMomentErrorBudget delta + 1600)) * Real.exp (-2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (localizedAverageScale rank M (min (delta / 2) (localMomentGain delta) / 3) : ℝ) * (1 / 2) :=
      mul_le_mul hbase htwo (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      change _ = (localizedAverageScale rank M (min (delta / 2) (localMomentGain delta) / 3) : ℝ) / 2
      ring

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem normalized_local_alternatives_at_scale
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (S : Finset (ZMod N)) (hS : S.Nonempty)
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M delta : ℝ} (hu : 0 < u) (hv : 0 < v) (hM : 0 ≤ M) (hdelta : 0 < delta)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) = u) (hmeang : (𝔼 x ∈ L.carrier, g x) = v)
    (hcapf : ∀ x, f x / u ≤ M) (hcapg : ∀ x, g x / v ≤ M)
    (hSL : S ⊆ (L.ndilate (controlledLocalMomentScale L.rank M delta)).carrier)
    (m : ℕ) (hm : 0 < m) :
    sumLp S (fun x => convolution L.carrier (fun y => f y / u) (fun y => g y / v) x - 1)
        (2 * m) ≤ delta ∨
      ∃ h : ZMod N → ℝ, (h = (fun x => f x / u) ∨ h = (fun x => g x / v)) ∧
        ∃ m' : ℕ, 0 < m' ∧ m ≤ m' ∧ m' ≤ localMomentExponentFactor delta * m ∧
          1 + localMomentGain delta ≤ differenceLp S (correlation L.carrier h h) (2 * m') := by
  have hfnorm := normalized_mass_one L.carrier f hfsupport hu hmeanf
  have hgnorm := normalized_mass_one L.carrier g hgsupport hv hmeang
  have hcard : (L.carrier.card : ℝ) ≠ 0 := by exact_mod_cast L.card_pos.ne'
  have hfsum : (∑ x, f x / u) = L.carrier.card := by
    simpa only [one_mul] using (div_eq_iff hcard).mp hfnorm
  have hgsum : (∑ x, g x / v) = L.carrier.card := by
    simpa only [one_mul] using (div_eq_iff hcard).mp hgnorm
  obtain ⟨_, hsmall, herror⟩ := controlledLocalMomentScale_spec L.rank hM hdelta
  apply local_alternatives_of_regular_bohr L hL S hS hSL hsmall
    (fun x => f x / u) (fun x => g x / v) _ _ hfsum hgsum _ _ hdelta herror hm
  · intro x hx
    rw [hfsupport x hx, zero_div]
  · intro x hx
    rw [hgsupport x hx, zero_div]
  · intro x
    exact (abs_of_nonneg (div_nonneg (hf x) hu.le)).le.trans (hcapf x)
  · intro x
    exact (abs_of_nonneg (div_nonneg (hg x) hv.le)).le.trans (hcapg x)

end Erdos3.LocalConvolution

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators NNReal

noncomputable def independentReturnScale (rank : ℕ) (M epsilon : ℝ) : ℝ≥0 :=
  localizedAverageScale rank M (epsilon / 2) / 2

theorem independentReturnScale_spec (rank : ℕ) {M epsilon : ℝ}
    (hM : 0 ≤ M) (hepsilon : 0 < epsilon) :
    0 < independentReturnScale rank M epsilon ∧
      independentReturnScale rank M epsilon ≤ 1 ∧
      independentReturnScale rank M epsilon + independentReturnScale rank M epsilon ≤
        1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      M * (400 * (max rank 1 : ℕ) * (independentReturnScale rank M epsilon : ℝ) +
        400 * (max rank 1 : ℕ) *
          ((independentReturnScale rank M epsilon + independentReturnScale rank M epsilon : ℝ≥0) : ℝ)) ≤
        epsilon := by
  obtain ⟨hr, hsmall, herror⟩ := localizedAverageScale_spec rank hM
    (show 0 < epsilon / 2 by positivity)
  have heq : independentReturnScale rank M epsilon + independentReturnScale rank M epsilon =
      localizedAverageScale rank M (epsilon / 2) := by
    unfold independentReturnScale
    ring
  have hone : independentReturnScale rank M epsilon ≤ 1 := by
    change localizedAverageScale rank M (epsilon / 2) / 2 ≤ 1
    exact (div_le_self (by positivity) (by norm_num : (1 : ℝ≥0) ≤ 2)).trans
      (localizedAverageScale_le_one rank hM (show 0 < epsilon / 2 by positivity))
  refine ⟨div_pos hr (by norm_num), hone, ?_, ?_⟩
  · rwa [heq]
  · rw [heq]
    change M * (400 * (max rank 1 : ℕ) *
      ((localizedAverageScale rank M (epsilon / 2) : ℝ) / 2) +
      400 * (max rank 1 : ℕ) * (localizedAverageScale rank M (epsilon / 2) : ℝ)) ≤ epsilon
    nlinarith

theorem independentReturnScale_exp_lower (rank : ℕ) {M A E : ℝ}
    (hM : 0 ≤ M) (hcap : M ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    Real.exp (-((rank : ℝ) + A + E + 1602)) ≤
      (independentReturnScale rank M (Real.exp (-E)) : ℝ) := by
  have hbase := localizedAverageScale_exp_lower rank hM hcap hA hE
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  calc
    _ = Real.exp (-((rank : ℝ) + A + E + 1600)) * Real.exp (-2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (localizedAverageScale rank M (Real.exp (-E) / 2) : ℝ) * (1 / 2) :=
      mul_le_mul hbase htwo (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      change _ = (localizedAverageScale rank M (Real.exp (-E) / 2) : ℝ) / 2
      ring

variable {N : ℕ} [NeZero N]

theorem bohr_matched_independent_at_return_scale
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular) (hS : S.IsRankRegular)
    (hfreq : S.frequencies = L.frequencies) (hwidth : S.radius ≤ L.radius)
    (C : Finset (ZMod N)) (hC : C.Nonempty)
    (a f g : ZMod N → ℝ) {M epsilon : ℝ} (hM : 0 ≤ M) (hepsilon : 0 < epsilon)
    (hCS : C ⊆ (S.ndilate (independentReturnScale S.rank M epsilon)).carrier)
    (ha : ∀ x, |a x| ≤ M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
        bilinearIntegral (C.image (fun t => z.1 + t))
          (C.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
      matchedIntegral L.carrier S.carrier a f g| ≤ epsilon := by
  let zeta := independentReturnScale S.rank M epsilon
  have hrank : L.rank = S.rank := (congrArg Finset.card hfreq).symm
  have hSL : (S.ndilate zeta).carrier ⊆ (L.ndilate zeta).carrier := by
    apply CyclicBohr.Set.carrier_mono
    · change L.frequencies ⊆ S.frequencies
      rw [hfreq]
    · simp only [CyclicBohr.Set.radius_ndilate]
      exact mul_le_mul_of_nonneg_left hwidth zeta.coe_nonneg
  obtain ⟨_, _, hsmall, herror⟩ := independentReturnScale_spec S.rank hM hepsilon
  have hell : zeta ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) := by
    rw [hrank]
    exact le_trans le_self_add hsmall
  have h := bohr_matched_independent_integral_error L S hL hS C hC (hCS.trans hSL) hCS
    hell hsmall a f g hM ha hf hg
  rw [hrank] at h
  exact h.trans herror

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

noncomputable def flatComparisonDelta (epsilon : ℝ) : ℝ := epsilon / (4 * (2 + epsilon))

theorem flatComparisonDelta_spec {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < flatComparisonDelta epsilon ∧ flatComparisonDelta epsilon ≤ 1 / 4 ∧
      1 + 2 * flatComparisonDelta epsilon ≤
        (1 + epsilon) * (1 - 2 * flatComparisonDelta epsilon) := by
  have hden : 0 < 4 * (2 + epsilon) := by positivity
  have hprod : flatComparisonDelta epsilon * (4 * (2 + epsilon)) = epsilon :=
    div_mul_cancel₀ _ hden.ne'
  refine ⟨div_pos hepsilon hden, ?_, ?_⟩
  · unfold flatComparisonDelta
    apply (div_le_iff₀ hden).mpr
    linarith
  · nlinarith

theorem exp_mul_half_pow_le {a b : ℝ} (q : ℕ)
    (hq : a + b ≤ (q : ℝ) * Real.log 2) :
    Real.exp a * (1 / 2 : ℝ) ^ q ≤ Real.exp (-b) := by
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hhalf, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem flat_exception_error_le {A B D p W M : ℝ}
    (hp : 1 ≤ p) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hWcap : W ≤ Real.exp (A * p)) (hMcap : M ≤ Real.exp (B * p))
    (q : ℕ) (hq : (A + B + D + Real.log 3) * p ≤ (q : ℝ) * Real.log 2) :
    W * (M + 2) * (1 / 2 : ℝ) ^ q ≤ Real.exp (-(D * p)) := by
  have hp0 : 0 ≤ p := by linarith
  have hone : 1 ≤ Real.exp (B * p) := Real.one_le_exp_iff.mpr (mul_nonneg hB hp0)
  have hMtwo : M + 2 ≤ 3 * Real.exp (B * p) := by linarith
  have hproduct : W * (M + 2) ≤ 3 * Real.exp ((A + B) * p) := by
    calc
      _ ≤ Real.exp (A * p) * (3 * Real.exp (B * p)) :=
        mul_le_mul hWcap hMtwo (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [add_mul, Real.exp_add]; ring
  have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  have hthreshold : Real.log 3 + (A + B) * p + D * p ≤ (q : ℝ) * Real.log 2 := by
    have hlog := mul_le_mul_of_nonneg_left hp hlog3
    nlinarith
  calc
    _ ≤ (3 * Real.exp ((A + B) * p)) * (1 / 2 : ℝ) ^ q :=
      mul_le_mul_of_nonneg_right hproduct (by positivity)
    _ = Real.exp (Real.log 3 + (A + B) * p) * (1 / 2 : ℝ) ^ q := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    _ ≤ _ := exp_mul_half_pow_le q hthreshold

theorem exists_flat_moment_slope {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℝ, 1 ≤ p → ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ C * p ∧
      (A + B + D + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2 := by
  let R : ℝ := (A + B + D + Real.log 3) / (2 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hR : 0 ≤ R := div_nonneg (by positivity) (by positivity)
  have hRprod : R * (2 * Real.log 2) = A + B + D + Real.log 3 :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨R + 2, by linarith, ?_⟩
  intro p hp
  let m : ℕ := ⌈(R + 1) * p⌉₊
  have hp0 : 0 ≤ p := by linarith
  have hlow : (R + 1) * p ≤ (m : ℝ) := Nat.le_ceil _
  have hhigh : (m : ℝ) < (R + 1) * p + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmreal : 0 < (m : ℝ) := by nlinarith [mul_nonneg hR hp0]
  have hm : 0 < m := by exact_mod_cast hmreal
  refine ⟨m, hm, by nlinarith, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 2 * Real.log 2 by positivity)
  have heq : (R + 1) * p * (2 * Real.log 2) =
      (A + B + D + Real.log 3) * p + p * (2 * Real.log 2) := by
    calc
      _ = R * (2 * Real.log 2) * p + p * (2 * Real.log 2) := by ring
      _ = _ := by rw [hRprod]
  rw [heq] at hmul
  push_cast
  nlinarith [mul_nonneg hp0 hlog2.le]

end Erdos3

end

section

namespace Erdos3

theorem exp_extra_decay_le_half {D p : ℝ} (hp : 1 ≤ p) :
    Real.exp (-((D + 1) * p)) ≤ Real.exp (-(D * p)) / 2 := by
  have htwo : (2 : ℝ) ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  calc
    _ = Real.exp (-(D * p)) / Real.exp p := by
      rw [← Real.exp_sub]
      congr 1
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) htwo

theorem flat_total_error_le_exp {A B D p W M delta eta : ℝ}
    (hp : 1 ≤ p) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hWcap : W ≤ Real.exp (A * p)) (hMcap : M ≤ Real.exp (B * p))
    (hdelta : 0 ≤ delta) (hdelta2 : delta ≤ 1 / 2)
    (heta : eta ≤ Real.exp (-(D * p)) / 4)
    (q : ℕ) (hq : (A + B + (D + 1) + Real.log 3) * p ≤ (q : ℝ) * Real.log 2) :
    (1 + 2 * delta) * eta + W * (M + 2) * (1 / 2 : ℝ) ^ q ≤ Real.exp (-(D * p)) := by
  have hexception := (flat_exception_error_le hp hB hM hWcap hMcap q hq).trans
    (exp_extra_decay_le_half (D := D) hp)
  have hmean := mul_le_mul_of_nonneg_left heta (show 0 ≤ 1 + 2 * delta by positivity)
  have hsmall := mul_le_mul_of_nonneg_right hdelta2 (Real.exp_nonneg (-(D * p)))
  nlinarith

end Erdos3

end

section

namespace Erdos3.LocalConvolution

theorem unbalanced_error_control {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    0 < c / 64 ∧ c / 64 ≤ 1 ∧
      1 + c / 8 ≤ (1 + c / 4) * (1 - c / 64 - c / 64) ∧
      1 + c / 16 ≤ (1 + c / 4) * (1 - c / 64 - c / 64) - c / 64 - c / 64 := by
  have hquad : 0 ≤ c * (1 - c) := mul_nonneg hc.le (sub_nonneg.mpr hc1)
  constructor
  · positivity
  constructor
  · linarith
  constructor <;> nlinarith

theorem exists_unbalanced_moment_threshold {c : ℝ} (hc : 0 < c) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∀ m' ≥ m,
      (1 + c / 4) ^ (2 * m') ≤ (c / 64) / 2 * (1 + c / 2) ^ (2 * m') := by
  obtain ⟨q₀, hq₀⟩ := exists_moment_separation
    (show 0 < 1 + c / 2 by linarith) (show 0 ≤ 1 + c / 4 by linarith)
    (show 1 + c / 4 < 1 + c / 2 by linarith) (show 0 < c / 64 by positivity)
  refine ⟨q₀ + 1, by omega, ?_⟩
  intro m hm m' hm'
  exact hq₀ (2 * m') (by omega)

end Erdos3.LocalConvolution

end

section

namespace Erdos3

theorem exists_joint_moment_orders {A B D c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hc : 0 < c) (R : ℕ) (hR : 0 < R) :
    ∃ C H : ℝ, 1 ≤ C ∧ 0 ≤ H ∧ ∀ p : ℝ, 1 ≤ p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ C * p ∧
        (A + B + D + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2 ∧
        ∀ m' : ℕ, m ≤ m' → m' ≤ R * m →
          ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
          (1 + c / 4) ^ (2 * m') ≤ (c / 64) / 2 * (1 + c / 2) ^ (2 * m') := by
  obtain ⟨C₀, hC₀, hflat⟩ := exists_flat_moment_slope hA hB hD
  obtain ⟨m₀, _, hsep⟩ := LocalConvolution.exists_unbalanced_moment_threshold hc
  let C := C₀ + (m₀ : ℝ)
  let H := 2 * (R : ℝ) * C
  have hC : 1 ≤ C := by
    dsimp [C]
    have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
    linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨C, H, hC, hH, ?_⟩
  intro p hp
  obtain ⟨m₁, hm₁, hm₁C, horder⟩ := hflat p hp
  let m := m₁ + m₀
  have hm : 0 < m := by dsimp [m]; omega
  have hmC : (m : ℝ) ≤ C * p := by
    have hmul := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)
    dsimp [m, C]
    push_cast
    nlinarith
  refine ⟨m, hm, hmC, ?_, ?_⟩
  · apply horder.trans
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    exact_mod_cast (show 2 * m₁ ≤ 2 * m by dsimp [m]; omega)
  · intro m' hmm' hm'R
    refine ⟨?_, hsep m (by dsimp [m]; omega) m' hmm'⟩
    have hm'Rreal : (m' : ℝ) ≤ (R : ℝ) * m := by exact_mod_cast hm'R
    have hmul := mul_le_mul_of_nonneg_left hmC (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    dsimp [H]
    push_cast
    nlinarith

end Erdos3

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem matched_flat_integral_decay
    (L S : Finset G) (A B f g : G → ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) {q : ℕ} (hq : 0 < q)
    {epsilon delta W M eta a b D p : ℝ}
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hepsilon : 0 ≤ epsilon)
    (hdelta : 0 < delta) (hdelta2 : delta ≤ 1 / 2)
    (hcoeff : 1 + 2 * delta ≤ (1 + epsilon) * (1 - 2 * delta))
    (hp : 1 ≤ p) (hb : 0 ≤ b) (hWcap : W ≤ Real.exp (a * p)) (hMcap : M ≤ Real.exp (b * p))
    (heta : eta ≤ Real.exp (-(D * p)) / 4)
    (horder : (a + b + (D + 1) + Real.log 3) * p ≤ (q : ℝ) * Real.log 2)
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ W) (hB : ∀ x, 0 ≤ B x ∧ B x ≤ W)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hgcap : ∀ x, g x / v ≤ M)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hfmean : (𝔼 x ∈ L, f x) = u)
    (hflat : LocalConvolution.sumLp S
      (fun x => LocalConvolution.convolution L (fun y => f y / u) (fun y => g y / v) x - 1) q ≤ delta)
    (hmean : (𝔼 s ∈ S, 𝔼 t ∈ S, (A (s + t) - B (s + t))) ≤ eta) :
    matchedIntegral L S (fun x => A x - (1 + epsilon) * B x) f g ≤
      Real.exp (-(D * p)) * (u * v) ^ (1 / 4 : ℝ) := by
  have hbase := matched_flat_integral_le_normalized L S A B f g hu hv hq hW hM hepsilon
    hdelta hdelta2 hcoeff hA hB hf hg hgcap hfsupport hfmean hflat hmean
  have herr := flat_total_error_le_exp hp hb hM hWcap hMcap hdelta.le hdelta2 heta q horder
  have hroot : u * v ≤ (u * v) ^ (1 / 4 : ℝ) :=
    Real.self_le_rpow_of_le_one (mul_nonneg hu.le hv.le)
      ((mul_le_mul hu1 hv1 hv.le (by norm_num)).trans_eq (one_mul 1)) (by norm_num)
  calc
    _ ≤ (u * v) * Real.exp (-(D * p)) :=
      hbase.trans (mul_le_mul_of_nonneg_left herr (mul_nonneg hu.le hv.le))
    _ ≤ (u * v) ^ (1 / 4 : ℝ) * Real.exp (-(D * p)) :=
      mul_le_mul_of_nonneg_right hroot (Real.exp_nonneg _)
    _ = _ := mul_comm _ _

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

noncomputable def potentialCost (B : Finset G) (v : ℝ) : (G → ℝ) → List (Finset G) → ℝ
  | _, [] => 0
  | f, C :: cs => (C.card : ℝ) / B.card * ((𝔼 x ∈ C, f x) * v) ^ (1 / 4 : ℝ) +
      potentialCost B v (remainder C f) cs

noncomputable def coefficientCost (B : Finset G) (cs : List (Finset G)) : ℝ :=
  (cs.map (fun C => (C.card : ℝ) / B.card)).sum

theorem Chain.potential_budget {B : Finset G} {Admissible : Finset G → Prop} {K kappa v : ℝ}
    {f g : G → ℝ} {cs : List (Finset G)} (h : Chain B Admissible K kappa f g cs)
    (hK : 0 < K) (hkappa : 0 < kappa) (hv : 0 < v) :
    (∀ x, 0 ≤ f x) → (∀ x, x ∉ B → f x = 0) →
      (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * potentialCost B v f cs ≤
        ((𝔼 x ∈ B, f x) * v) ^ (1 / 4 : ℝ) - ((𝔼 x ∈ B, g x) * v) ^ (1 / 4 : ℝ) := by
  induction h with
  | nil f => intro _ _; simp [potentialCost]
  | @step f g cs C hactive _ hconc _ ih =>
    intro hf hsupport
    have hstep := step_potential_le B C f hf hsupport (hkappa.trans_le hactive) hv hK hconc.le
    have htail := ih (remainder_nonneg C f hf) (remainder_supported B C f hsupport)
    simp only [potentialCost]
    nlinarith

theorem Chain.coefficient_budget {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f g : G → ℝ} {cs : List (Finset G)} (h : Chain B Admissible K kappa f g cs)
    (hK : 0 ≤ K) : (∀ x, x ∉ B → f x = 0) →
      (K * kappa) * coefficientCost B cs ≤ (𝔼 x ∈ B, f x) - 𝔼 x ∈ B, g x := by
  induction h with
  | nil f => intro _; simp [coefficientCost]
  | @step f g cs C hactive _ hconc _ ih =>
    intro hsupport
    have hstep := step_coefficient_le_mass_drop B C f hsupport hK hactive hconc.le
    have htail := ih (remainder_supported B C f hsupport)
    simp only [coefficientCost, List.map_cons, List.sum_cons] at htail ⊢
    nlinarith

end Erdos3.Peeling

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem potentialCost_zero (B : Finset G) (f : G → ℝ) (cs : List (Finset G)) :
    potentialCost B 0 f cs = 0 := by
  induction cs generalizing f with
  | nil => rfl
  | cons C cs ih =>
    simp only [potentialCost, mul_zero, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), zero_add]
    exact ih (remainder C f)

theorem Chain.potential_budget_nonneg {B : Finset G} {Admissible : Finset G → Prop}
    {K kappa v : ℝ} {f g : G → ℝ} {cs : List (Finset G)}
    (h : Chain B Admissible K kappa f g cs) (hK : 0 < K) (hkappa : 0 < kappa) (hv : 0 ≤ v)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ B → f x = 0) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * potentialCost B v f cs ≤
      ((𝔼 x ∈ B, f x) * v) ^ (1 / 4 : ℝ) - ((𝔼 x ∈ B, g x) * v) ^ (1 / 4 : ℝ) := by
  rcases hv.eq_or_lt with hv | hv
  · subst v
    simp only [potentialCost_zero, mul_zero, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), sub_self, le_refl]
  · exact h.potential_budget hK hkappa hv hf hsupport

theorem pair_potential_budget {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Chain B Admissible K kappa f f' cs) (hG : Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) *
        (potentialCost B (𝔼 x ∈ B, g x) f cs + potentialCost B (𝔼 x ∈ B, f' x) g ds) ≤
      ((𝔼 x ∈ B, f x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) -
        ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) := by
  have h₁ := hF.potential_budget_nonneg hK hkappa (Finset.expect_nonneg (s := B) (fun x _ => hg x)) hf hfsupport
  have h₂ := hG.potential_budget_nonneg hK hkappa
    (Finset.expect_nonneg (s := B) (fun x _ => (hF.bounds hf x).1)) hg hgsupport
  have h₂' : (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) * potentialCost B (𝔼 x ∈ B, f' x) g ds ≤
      ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) -
        ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) := by
    simpa only [mul_comm] using h₂
  nlinarith

theorem pair_coefficient_budget {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Chain B Admissible K kappa f f' cs) (hG : Chain B Admissible K kappa g g' ds)
    (hK : 0 ≤ K) (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    (K * kappa) * (coefficientCost B cs + coefficientCost B ds) ≤
      ((𝔼 x ∈ B, f x) - 𝔼 x ∈ B, f' x) + ((𝔼 x ∈ B, g x) - 𝔼 x ∈ B, g' x) := by
  have h₁ := hF.coefficient_budget hK hfsupport
  have h₂ := hG.coefficient_budget hK hgsupport
  nlinarith

end Erdos3.Peeling

end

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem pair_coefficientCost_le {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Chain B Admissible K kappa f f' cs) (hG : Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    coefficientCost B cs + coefficientCost B ds ≤
      ((𝔼 x ∈ B, f x) + 𝔼 x ∈ B, g x) / (K * kappa) := by
  have h := pair_coefficient_budget hF hG hK.le hfsupport hgsupport
  have hf' := Finset.expect_nonneg (s := B) (fun x _ => (hF.bounds hf x).1)
  have hg' := Finset.expect_nonneg (s := B) (fun x _ => (hG.bounds hg x).1)
  apply (le_div_iff₀ (mul_pos hK hkappa)).mpr
  nlinarith

theorem weighted_pair_error_le {B : Finset G} {Admissible : Finset G → Prop} {K kappa epsilon : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Chain B Admissible K kappa f f' cs) (hG : Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hepsilon : 0 ≤ epsilon)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    epsilon * (coefficientCost B cs + coefficientCost B ds) ≤
      epsilon * (((𝔼 x ∈ B, f x) + 𝔼 x ∈ B, g x) / (K * kappa)) :=
  mul_le_mul_of_nonneg_left (pair_coefficientCost_le hF hG hK hkappa hf hg hfsupport hgsupport) hepsilon

theorem contraction_after_peeling {P remainder initial a rho : ℝ}
    (hP : 0 ≤ P) (ha : 2 ≤ a) (hrho : 1 / 2 ≤ rho)
    (hbudget : a * P + remainder ≤ initial) :
    P + rho * remainder ≤ rho * initial := by
  have hrho0 : 0 ≤ rho := by linarith
  have hprod : 1 ≤ rho * a := by
    have h := mul_le_mul hrho ha (by norm_num : (0 : ℝ) ≤ 2) hrho0
    norm_num at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_right hprod hP,
    mul_le_mul_of_nonneg_left hbudget hrho0]

end Erdos3.Peeling

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def replacementPotentialSum (A Q : Finset G) (shape : Finset G → Finset G)
    (g : G → ℝ) : (G → ℝ) → List (Finset G) → ℝ
  | _, [] => 0
  | f, D :: ds => (D.card : ℝ) / A.card * replacementPotential D Q (shape D) f g +
      replacementPotentialSum A Q shape g (Peeling.remainder D f) ds

theorem replacementPotentialSum_nonneg (A Q : Finset G) (shape : Finset G → Finset G)
    (g : G → ℝ) (hg : ∀ x, 0 ≤ g x) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ds : List (Finset G)) : 0 ≤ replacementPotentialSum A Q shape g f ds := by
  induction ds generalizing f with
  | nil => simp [replacementPotentialSum]
  | cons D ds ih =>
    exact add_nonneg (mul_nonneg (by positivity) (replacementPotential_nonneg D Q (shape D) f g hf hg))
      (ih (Peeling.remainder D f) (Peeling.remainder_nonneg D f hf))

variable [Fintype G]

theorem replacementPotentialSum_le_cost (A Q : Finset G) (hQ : Q.Nonempty)
    (shape : Finset G → Finset G) (g : G → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hgsupport : ∀ x, x ∉ Q → g x = 0) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ds : List (Finset G)) (hshape : ∀ D ∈ ds, (shape D).Nonempty) :
    replacementPotentialSum A Q shape g f ds ≤ Peeling.potentialCost A (𝔼 y ∈ Q, g y) f ds := by
  induction ds generalizing f with
  | nil => simp [replacementPotentialSum, Peeling.potentialCost]
  | cons D ds ih =>
    simp only [replacementPotentialSum, Peeling.potentialCost]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (replacementPotential_le D Q (shape D) hQ (hshape D (List.mem_cons_self)) f g hf hg hgsupport)
        (by positivity))
      (ih (Peeling.remainder D f) (Peeling.remainder_nonneg D f hf)
        (fun C hC => hshape C (List.mem_cons_of_mem D hC)))

theorem pair_replacement_potential_budget
    {B : Finset G} (hB : B.Nonempty) {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (shape : Finset G → Finset G)
    (hshape : ∀ D, Admissible D → (shape D).Nonempty)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) *
      (replacementPotentialSum B B shape g f cs + replacementPotentialSum B B shape f' g ds) ≤
        ((𝔼 x ∈ B, f x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) -
          ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) := by
  have hfirst := replacementPotentialSum_le_cost B B hB shape g hg hgsupport f hf cs
    (fun D hD => hshape D (hF.admissible_mem D hD))
  have hsecond := replacementPotentialSum_le_cost B B hB shape f'
    (fun x => (hF.bounds hf x).1) (hF.supported hf hfsupport) g hg ds
    (fun D hD => hshape D (hG.admissible_mem D hD))
  exact (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
    (by positivity)).trans (Peeling.pair_potential_budget hF hG hK hkappa hf hg hfsupport hgsupport)

theorem pair_replacement_contraction
    {B : Finset G} (hB : B.Nonempty) {Admissible : Finset G → Prop} {K kappa rho : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hrho : 1 / 2 ≤ rho) (shape : Finset G → Finset G)
    (hshape : ∀ D, Admissible D → (shape D).Nonempty)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0) :
    replacementPotentialSum B B shape g f cs + replacementPotentialSum B B shape f' g ds +
      rho * ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) ≤
        rho * ((𝔼 x ∈ B, f x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) := by
  have hbudget := pair_replacement_potential_budget hB hF hG hK hkappa shape hshape hf hg
    hfsupport hgsupport
  apply Peeling.contraction_after_peeling
    (add_nonneg (replacementPotentialSum_nonneg B B shape g hg f hf cs)
      (replacementPotentialSum_nonneg B B shape f' (fun x => (hF.bounds hf x).1) g hg ds))
    hKfactor hrho
  linarith

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem exists_terminal_pair (B : Finset G) (Admissible : Finset G → Prop)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f g : G → ℝ) :
    ∃ f' g' cs ds, Chain B Admissible K kappa f f' cs ∧ Chain B Admissible K kappa g g' ds ∧
      ((𝔼 x ∈ B, f' x) < kappa ∨ (𝔼 x ∈ B, g' x) < kappa ∨
        ((∀ C, Admissible C → (𝔼 x ∈ C, f' x) ≤ K * (𝔼 x ∈ B, f' x)) ∧
         (∀ C, Admissible C → (𝔼 x ∈ C, g' x) ≤ K * (𝔼 x ∈ B, g' x)))) := by
  classical
  by_cases hgsmall : (𝔼 x ∈ B, g x) < kappa
  · exact ⟨f, g, [], [], Chain.nil f, Chain.nil g, Or.inr (Or.inl hgsmall)⟩
  obtain ⟨f', cs, hF, hfstop⟩ := exists_terminal_chain B Admissible hK hkappa f
  by_cases hfsmall : (𝔼 x ∈ B, f' x) < kappa
  · exact ⟨f', g, cs, [], hF, Chain.nil g, Or.inl hfsmall⟩
  have hffree := hfstop.resolve_left hfsmall
  obtain ⟨g', ds, hG, hgstop⟩ := exists_terminal_chain B Admissible hK hkappa g
  refine ⟨f', g', cs, ds, hF, hG, Or.inr ?_⟩
  rcases hgstop with hgsmall | hgfree
  · exact Or.inl hgsmall
  · exact Or.inr ⟨hffree, hgfree⟩

end Erdos3.Peeling

end

section

namespace Erdos3.Peeling

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def translatedCellFamily (Shape : Finset G → Prop) (A : Finset G) : Prop :=
  ∃ C, Shape C ∧ ∃ z : G, A = C.image (fun t => z + t)

omit [Fintype G] in
theorem cap_of_translated_terminal (B : Finset G) (Shape : Finset G → Prop)
    (f : G → ℝ) {K : ℝ}
    (hflat : ∀ A, translatedCellFamily Shape A → (𝔼 x ∈ A, f x) ≤ K * (𝔼 x ∈ B, f x)) :
    ∀ C, Shape C → ∀ z, cellAverage C f z ≤ K * (𝔼 x ∈ B, f x) := by
  intro C hC z
  have h := hflat (C.image (fun t => z + t)) ⟨C, hC, z, rfl⟩
  rw [Finset.expect_image (fun _ _ _ _ h => add_left_cancel h)] at h
  exact h

theorem exists_terminal_pair_with_cell_caps (B : Finset G) (Shape : Finset G → Prop)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f g : G → ℝ) :
    ∃ f' g' cs ds,
      Chain B (translatedCellFamily Shape) K kappa f f' cs ∧
      Chain B (translatedCellFamily Shape) K kappa g g' ds ∧
      ((𝔼 x ∈ B, f' x) < kappa ∨ (𝔼 x ∈ B, g' x) < kappa ∨
        ((∀ C, Shape C → ∀ z, cellAverage C f' z ≤ K * (𝔼 x ∈ B, f' x)) ∧
         (∀ C, Shape C → ∀ z, cellAverage C g' z ≤ K * (𝔼 x ∈ B, g' x)))) := by
  obtain ⟨f', g', cs, ds, hF, hG, hterminal⟩ :=
    exists_terminal_pair B (translatedCellFamily Shape) hK hkappa f g
  refine ⟨f', g', cs, ds, hF, hG, ?_⟩
  rcases hterminal with hfsmall | hgsmall | ⟨hfflat, hgflat⟩
  · exact Or.inl hfsmall
  · exact Or.inr (Or.inl hgsmall)
  · exact Or.inr (Or.inr ⟨cap_of_translated_terminal B Shape f' hfflat,
      cap_of_translated_terminal B Shape g' hgflat⟩)

end Erdos3.Peeling

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def replacementIntegralSum (A Q : Finset G) (shape : Finset G → Finset G)
    (a g : G → ℝ) : (G → ℝ) → List (Finset G) → ℝ
  | _, [] => 0
  | f, D :: ds => (D.card : ℝ) / A.card * replacementIntegral D Q (shape D) a f g +
      replacementIntegralSum A Q shape a g (Peeling.remainder D f) ds

variable [Fintype G]

theorem chain_replacement_integral_error
    {A : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' : G → ℝ} {ds : List (Finset G)} (h : Peeling.Chain A Admissible K kappa f f' ds)
    (Q : Finset G) (shape : Finset G → Finset G) (a g : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta) (ha : ∀ x, |a x| ≤ M)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hshape : ∀ D, Admissible D → D.Nonempty ∧ (shape D).Nonempty ∧
      ∀ t ∈ shape D, (∑ y, |realUniformMass Q (y - t) - realUniformMass Q y|) ≤ eta) :
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, x ∉ A → f x = 0) →
    |bilinearIntegral A Q a f g -
      (bilinearIntegral A Q a f' g + replacementIntegralSum A Q shape a g f ds)| ≤
        (M * eta) * Peeling.coefficientCost A ds := by
  induction h with
  | nil f => intro _ _; simp [replacementIntegralSum, Peeling.coefficientCost]
  | @step f f' ds D _ hD _ _ ih =>
    intro hf hsupport
    have hrem : ∀ x, 0 ≤ Peeling.remainder D f x ∧ Peeling.remainder D f x ≤ 1 := by
      intro x
      exact ⟨Peeling.remainder_nonneg D f (fun y => (hf y).1) x,
        (Peeling.remainder_le D f (fun y => (hf y).1) x).trans (hf x).2⟩
    have htail := ih hrem (Peeling.remainder_supported A D f hsupport)
    obtain ⟨hDn, hCn, hTV⟩ := hshape D hD
    have hstep := abs_slice_sub_replacement_le A Q D (shape D) hDn hCn a f g
      hM heta ha hf hg hsupport hTV
    rw [bilinearIntegral_peeling A Q D a f g]
    simp only [replacementIntegralSum, Peeling.coefficientCost, List.map_cons,
      List.sum_cons] at htail ⊢
    calc
      _ = |(bilinearIntegral A Q a (Peeling.remainder D f) g -
          (bilinearIntegral A Q a f' g +
            replacementIntegralSum A Q shape a g (Peeling.remainder D f) ds)) +
          (bilinearIntegral A Q a (Peeling.slice D f) g -
            (D.card : ℝ) / A.card * replacementIntegral D Q (shape D) a f g)| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add htail hstep
      _ = _ := by ring

theorem pair_replacement_integral_error
    {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (shape : Finset G → Finset G) (a : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0)
    (hshape : ∀ D, Admissible D → D.Nonempty ∧ (shape D).Nonempty ∧
      ∀ t ∈ shape D, (∑ y, |realUniformMass B (y - t) - realUniformMass B y|) ≤ eta) :
    |bilinearIntegral B B a f g -
      (bilinearIntegral B B a f' g' + replacementIntegralSum B B shape a g f cs +
        replacementIntegralSum B B shape a f' g ds)| ≤
      (M * eta) * (Peeling.coefficientCost B cs + Peeling.coefficientCost B ds) := by
  have hf' : ∀ x, 0 ≤ f' x ∧ f' x ≤ 1 := by
    intro x
    have h := hF.bounds (fun y => (hf y).1) x
    exact ⟨h.1, h.2.trans (hf x).2⟩
  have hfirst := chain_replacement_integral_error hF B shape a g hM heta ha hg hshape hf hfsupport
  have hsecond := chain_replacement_integral_error hG B shape a f' hM heta ha hf' hshape hg hgsupport
  rw [bilinearIntegral_swap B B a g f', bilinearIntegral_swap B B a g' f'] at hsecond
  calc
    _ = |(bilinearIntegral B B a f g -
        (bilinearIntegral B B a f' g + replacementIntegralSum B B shape a g f cs)) +
        (bilinearIntegral B B a f' g -
          (bilinearIntegral B B a f' g' + replacementIntegralSum B B shape a f' g ds))| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hfirst hsecond
    _ = _ := by ring

theorem pair_replacement_integral_error_le_mass
    {B : Finset G} {Admissible : Finset G → Prop} {K kappa : ℝ}
    {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (shape : Finset G → Finset G) (a : G → ℝ)
    {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta) (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0)
    (hshape : ∀ D, Admissible D → D.Nonempty ∧ (shape D).Nonempty ∧
      ∀ t ∈ shape D, (∑ y, |realUniformMass B (y - t) - realUniformMass B y|) ≤ eta) :
    |bilinearIntegral B B a f g -
      (bilinearIntegral B B a f' g' + replacementIntegralSum B B shape a g f cs +
        replacementIntegralSum B B shape a f' g ds)| ≤
      (M * eta) * (((𝔼 x ∈ B, f x) + 𝔼 x ∈ B, g x) / (K * kappa)) :=
  (pair_replacement_integral_error hF hG shape a hM heta ha hf hg hfsupport hgsupport hshape).trans
    (Peeling.weighted_pair_error_le hF hG hK hkappa (mul_nonneg hM heta)
      (fun x => (hf x).1) (fun x => (hg x).1) hfsupport hgsupport)

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem replacementIntegral_le_of_cellBilinearBound
    (D Q C : Finset G) (a f g : G → ℝ) (origin : G) {T : ℝ}
    (hD : ∃ x, D = C.image (fun r => x + r)) (hbound : CellBilinearBound C a T)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    replacementIntegral D Q C (fun r => a (origin + r)) f g ≤ T * replacementPotential D Q C f g := by
  obtain ⟨x, rfl⟩ := hD
  rw [replacementIntegral_eq_cells]
  unfold replacementPotential
  rw [expect_translated_cell]
  calc
    _ ≤ 𝔼 y ∈ Q, T * (cellAverage C f x * cellAverage C g y) ^ (1 / 4 : ℝ) := by
      apply Finset.expect_le_expect
      intro y _
      exact translated_integral_le_of_cellBilinearBound C a f g origin x y hbound hf hg
    _ = _ := (Finset.mul_expect _ _ T).symm

theorem replacementIntegralSum_le_of_cellBilinearBound
    (A Q : Finset G) (shape : Finset G → Finset G) (a g : G → ℝ) (origin : G)
    (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) {T : ℝ} (ds : List (Finset G))
    (hshape : ∀ D ∈ ds, (∃ x, D = (shape D).image (fun r => x + r)) ∧
      CellBilinearBound (shape D) a T)
    (f : G → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    replacementIntegralSum A Q shape (fun r => a (origin + r)) g f ds ≤
      T * replacementPotentialSum A Q shape g f ds := by
  induction ds generalizing f with
  | nil => simp [replacementIntegralSum, replacementPotentialSum]
  | cons D ds ih =>
    have hrem : ∀ r, 0 ≤ Peeling.remainder D f r ∧ Peeling.remainder D f r ≤ 1 := by
      intro r
      exact ⟨Peeling.remainder_nonneg D f (fun t => (hf t).1) r,
        (Peeling.remainder_le D f (fun t => (hf t).1) r).trans (hf r).2⟩
    have hhead := replacementIntegral_le_of_cellBilinearBound D Q (shape D) a f g origin
      (hshape D List.mem_cons_self).1 (hshape D List.mem_cons_self).2 hf hg
    have htail := ih (fun C hC => hshape C (List.mem_cons_of_mem D hC)) (Peeling.remainder D f) hrem
    simp only [replacementIntegralSum, replacementPotentialSum]
    calc
      _ ≤ (D.card : ℝ) / A.card * (T * replacementPotential D Q (shape D) f g) +
          T * replacementPotentialSum A Q shape g (Peeling.remainder D f) ds :=
        add_le_add (mul_le_mul_of_nonneg_left hhead (by positivity)) htail
      _ = _ := by ring

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem peeling_parent_bound_of_remainder
    {B : Finset G} (hB : B.Nonempty) {Admissible : Finset G → Prop}
    {K kappa T rho error M eta : ℝ} {f f' g g' : G → ℝ} {cs ds : List (Finset G)}
    (hF : Peeling.Chain B Admissible K kappa f f' cs)
    (hG : Peeling.Chain B Admissible K kappa g g' ds)
    (hK : 0 < K) (hkappa : 0 < kappa) (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hT : 0 ≤ T) (hrho : 1 / 2 ≤ rho) (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (shape : Finset G → Finset G) (a : G → ℝ) (origin : G)
    (ha : ∀ x, |a x| ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0)
    (hshape : ∀ D, Admissible D → D.Nonempty ∧ (shape D).Nonempty ∧
      (∃ x, D = (shape D).image (fun r => x + r)) ∧ CellBilinearBound (shape D) a T ∧
      ∀ t ∈ shape D, (∑ y, |realUniformMass B (y - t) - realUniformMass B y|) ≤ eta)
    (hremainder : bilinearIntegral B B (fun r => a (origin + r)) f' g' ≤
      T * rho * ((𝔼 x ∈ B, f' x) * (𝔼 x ∈ B, g' x)) ^ (1 / 4 : ℝ) + error) :
    bilinearIntegral B B (fun r => a (origin + r)) f g ≤
      T * rho * ((𝔼 x ∈ B, f x) * (𝔼 x ∈ B, g x)) ^ (1 / 4 : ℝ) + error +
        (M * eta) * (((𝔼 x ∈ B, f x) + 𝔼 x ∈ B, g x) / (K * kappa)) := by
  have hf' : ∀ x, 0 ≤ f' x ∧ f' x ≤ 1 := by
    intro x
    have h := hF.bounds (fun y => (hf y).1) x
    exact ⟨h.1, h.2.trans (hf x).2⟩
  have hfirst := replacementIntegralSum_le_of_cellBilinearBound B B shape a g origin hg cs
    (fun D hD => ⟨(hshape D (hF.admissible_mem D hD)).2.2.1,
      (hshape D (hF.admissible_mem D hD)).2.2.2.1⟩) f hf
  have hsecond := replacementIntegralSum_le_of_cellBilinearBound B B shape a f' origin hf' ds
    (fun D hD => ⟨(hshape D (hG.admissible_mem D hD)).2.2.1,
      (hshape D (hG.admissible_mem D hD)).2.2.2.1⟩) g hg
  have hbudget := pair_replacement_contraction hB hF hG hK hkappa hKfactor hrho shape
    (fun D hD => (hshape D hD).2.1) (fun x => (hf x).1) (fun x => (hg x).1)
    hfsupport hgsupport
  have hbudgetT := mul_le_mul_of_nonneg_left hbudget hT
  have herr := pair_replacement_integral_error_le_mass hF hG hK hkappa shape
    (fun r => a (origin + r)) hM heta (fun r => ha (origin + r)) hf hg hfsupport hgsupport
    (fun D hD => ⟨(hshape D hD).1, (hshape D hD).2.1, (hshape D hD).2.2.2.2⟩)
  have herrUpper := (abs_le.mp herr).2
  nlinarith only [hfirst, hsecond, hbudgetT, hremainder, herrUpper]

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators

theorem tiny_product_quarter_le {u v kappa : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1)
    (hsmall : u ≤ kappa ∨ v ≤ kappa) :
    u * v ≤ kappa ^ (3 / 4 : ℝ) * (u * v) ^ (1 / 4 : ℝ) := by
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have huvK : u * v ≤ kappa := by
    rcases hsmall with hsmall | hsmall
    · calc
        u * v ≤ u := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv1 hu
        _ ≤ kappa := hsmall
    · calc
        u * v ≤ v := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu1 hv
        _ ≤ kappa := hsmall
  by_cases hzero : u * v = 0
  · simp only [hzero, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero, le_refl]
  have hpos : 0 < u * v := lt_of_le_of_ne huv (Ne.symm hzero)
  calc
    _ = (u * v) ^ (3 / 4 : ℝ) * (u * v) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hpos]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow huv huvK (by norm_num)) (Real.rpow_nonneg huv _)

variable {G : Type*} [AddCommGroup G]

theorem tiny_cell_integral_le (B : Finset G) (hB : B.Nonempty) (a f g : G → ℝ) (origin : G)
    {M kappa : ℝ} (hM : 0 ≤ M) (ha : ∀ r, a r ≤ M)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (htiny : min (𝔼 r ∈ B, f r) (𝔼 r ∈ B, g r) < kappa) :
    bilinearIntegral B B (fun r => a (origin + r)) f g ≤
      (M * kappa ^ (3 / 4 : ℝ)) * ((𝔼 r ∈ B, f r) * (𝔼 r ∈ B, g r)) ^ (1 / 4 : ℝ) := by
  have hu : 0 ≤ 𝔼 r ∈ B, f r := Finset.expect_nonneg (fun r _ => (hf r).1)
  have hv : 0 ≤ 𝔼 r ∈ B, g r := Finset.expect_nonneg (fun r _ => (hg r).1)
  have hu1 : (𝔼 r ∈ B, f r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ B) => (hf r).2)).trans_eq (Finset.expect_const hB 1)
  have hv1 : (𝔼 r ∈ B, g r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ B) => (hg r).2)).trans_eq (Finset.expect_const hB 1)
  have hprod := tiny_product_quarter_le hu hv hu1 hv1 ((min_lt_iff.mp htiny).imp le_of_lt le_of_lt)
  have h := bilinearIntegral_le B B (fun r => a (origin + r)) f g
    (fun r => ha (origin + r)) (fun r => (hf r).1) (fun r => (hg r).1)
  have hscaled := mul_le_mul_of_nonneg_left hprod hM
  nlinarith only [h, hscaled]

omit [AddCommGroup G] in
theorem quarter_cell_potential_mono (B : Finset G) (f f' g g' : G → ℝ)
    (hf' : ∀ r, 0 ≤ f' r) (hg' : ∀ r, 0 ≤ g' r)
    (hff' : ∀ r, f' r ≤ f r) (hgg' : ∀ r, g' r ≤ g r) :
    ((𝔼 r ∈ B, f' r) * (𝔼 r ∈ B, g' r)) ^ (1 / 4 : ℝ) ≤
      ((𝔼 r ∈ B, f r) * (𝔼 r ∈ B, g r)) ^ (1 / 4 : ℝ) := by
  have hF := Finset.expect_nonneg (s := B) (fun r _ => hf' r)
  have hG := Finset.expect_nonneg (s := B) (fun r _ => hg' r)
  have hFl := Finset.expect_le_expect (s := B) (fun r _ => hff' r)
  have hGl := Finset.expect_le_expect (s := B) (fun r _ => hgg' r)
  exact Real.rpow_le_rpow (mul_nonneg hF hG) (mul_le_mul hFl hGl hG (hF.trans hFl)) (by norm_num)

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators

theorem cutoff_sq_le_quarter_potential {u v cutoff : ℝ}
    (hcutoff : 0 ≤ cutoff) (hu : cutoff ≤ u) (hv : cutoff ≤ v)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    cutoff ^ 2 ≤ (u * v) ^ (1 / 4 : ℝ) := by
  have hu0 : 0 ≤ u := hcutoff.trans hu
  have hv0 : 0 ≤ v := hcutoff.trans hv
  have hprod : u * v ≤ 1 := by nlinarith
  calc
    cutoff ^ 2 ≤ u * v := by
      simpa only [pow_two] using mul_le_mul hu hv hcutoff hu0
    _ ≤ _ := Real.self_le_rpow_of_le_one (mul_nonneg hu0 hv0) hprod (by norm_num)

theorem refinement_error_le_potential {u v cutoff K error loss : ℝ}
    (hcutoff : 0 < cutoff) (hK : 0 < K) (herror : 0 ≤ error) (hloss : 0 ≤ loss)
    (hu : cutoff ≤ u) (hv : cutoff ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    error + loss * ((u + v) / (K * cutoff)) ≤
      (error / cutoff ^ 2 + 2 * loss / (K * cutoff ^ 3)) * (u * v) ^ (1 / 4 : ℝ) := by
  have hpotential := cutoff_sq_le_quarter_potential hcutoff.le hu hv hu1 hv1
  have he : error ≤ error / cutoff ^ 2 * (u * v) ^ (1 / 4 : ℝ) := by
    calc
      error = error / cutoff ^ 2 * cutoff ^ 2 := by
        exact (div_mul_cancel₀ error (pow_ne_zero 2 hcutoff.ne')).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hpotential (div_nonneg herror (sq_nonneg cutoff))
  have hl : loss * ((u + v) / (K * cutoff)) ≤
      (2 * loss / (K * cutoff ^ 3)) * (u * v) ^ (1 / 4 : ℝ) := by
    calc
      loss * ((u + v) / (K * cutoff)) ≤ loss * (2 / (K * cutoff)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith)
          (mul_pos hK hcutoff).le) hloss
      _ = (2 * loss / (K * cutoff ^ 3)) * cutoff ^ 2 := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpotential (by positivity)
  nlinarith only [he, hl]

variable {G : Type*} [AddCommGroup G]

theorem cellBilinearBound_of_refinement
    (C : Finset G) (hC : C.Nonempty) (a : G → ℝ)
    {W cutoff K T epsilon error loss : ℝ}
    (hW : 0 ≤ W) (ha : ∀ r, a r ≤ W) (hcutoff : 0 < cutoff) (hK : 0 < K)
    (hT : 0 ≤ T) (herror : 0 ≤ error) (hloss : 0 ≤ loss)
    (htiny : W * cutoff ^ (3 / 4 : ℝ) ≤ epsilon)
    (hstep : ∀ origin : G, ∀ f g : G → ℝ,
      (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      (∀ r, r ∉ C → f r = 0) → (∀ r, r ∉ C → g r = 0) →
      cutoff ≤ (𝔼 r ∈ C, f r) → cutoff ≤ (𝔼 r ∈ C, g r) →
      bilinearIntegral C C (fun r => a (origin + r)) f g ≤
        (T + epsilon) * ((𝔼 r ∈ C, f r) * (𝔼 r ∈ C, g r)) ^ (1 / 4 : ℝ) + error +
          loss * (((𝔼 r ∈ C, f r) + 𝔼 r ∈ C, g r) / (K * cutoff))) :
    CellBilinearBound C a
      (T + epsilon + error / cutoff ^ 2 + 2 * loss / (K * cutoff ^ 3)) := by
  intro origin f g hf hg hfs hgs
  have hu1 : (𝔼 r ∈ C, f r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ C) => (hf r).2)).trans_eq (Finset.expect_const hC 1)
  have hv1 : (𝔼 r ∈ C, g r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ C) => (hg r).2)).trans_eq (Finset.expect_const hC 1)
  have hPhi : 0 ≤ ((𝔼 r ∈ C, f r) * (𝔼 r ∈ C, g r)) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (Finset.expect_nonneg (fun r _ => (hf r).1))
      (Finset.expect_nonneg (fun r _ => (hg r).1))) _
  by_cases hsmall : min (𝔼 r ∈ C, f r) (𝔼 r ∈ C, g r) < cutoff
  · have h := tiny_cell_integral_le C hC a f g origin hW ha hf hg hsmall
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hPhi
    have he : 0 ≤ error / cutoff ^ 2 := by positivity
    have hl : 0 ≤ 2 * loss / (K * cutoff ^ 3) := by positivity
    linarith
  · obtain ⟨hu, hv⟩ := le_min_iff.mp (le_of_not_gt hsmall)
    have h := hstep origin f g hf hg hfs hgs hu hv
    have he := refinement_error_le_potential hcutoff hK herror hloss hu hv hu1 hv1
    nlinarith only [h, he]

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.Peeling

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

def admissibleBohrShape (B : CyclicBohr.Set N) (scale : ℝ≥0) (rankExtra : ℕ)
    (minimumWidth : ℝ) (C : CyclicBohr.Set N) : Prop :=
  C.IsRankRegular ∧ C.carrier ⊆ (B.ndilate scale).carrier ∧
    C.rank ≤ B.rank + rankExtra ∧ minimumWidth ≤ C.radius

def admissibleBohrCarriers (B : CyclicBohr.Set N) (scale : ℝ≥0) (rankExtra : ℕ)
    (minimumWidth : ℝ) (A : Finset (ZMod N)) : Prop :=
  ∃ C : CyclicBohr.Set N, admissibleBohrShape B scale rankExtra minimumWidth C ∧ A = C.carrier

theorem exists_budgeted_bohr_peeling
    (B : CyclicBohr.Set N) (scale : ℝ≥0) (rankExtra : ℕ) (minimumWidth : ℝ)
    {K kappa : ℝ} (hK : 0 < K) (hkappa : 0 < kappa) (f g : ZMod N → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B.carrier → f x = 0) (hgsupport : ∀ x, x ∉ B.carrier → g x = 0) :
    let Shapes := admissibleBohrCarriers B scale rankExtra minimumWidth
    ∃ f' g' cs ds, Chain B.carrier (translatedCellFamily Shapes) K kappa f f' cs ∧
      Chain B.carrier (translatedCellFamily Shapes) K kappa g g' ds ∧
      cs.length + ds.length ≤ (positiveSupport f).card + (positiveSupport g).card ∧
      (∀ x, 0 ≤ f' x ∧ f' x ≤ f x) ∧ (∀ x, 0 ≤ g' x ∧ g' x ≤ g x) ∧
      (∀ x, x ∉ B.carrier → f' x = 0) ∧ (∀ x, x ∉ B.carrier → g' x = 0) ∧
      (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ) *
          (potentialCost B.carrier (𝔼 x ∈ B.carrier, g x) f cs +
            potentialCost B.carrier (𝔼 x ∈ B.carrier, f' x) g ds) ≤
        ((𝔼 x ∈ B.carrier, f x) * (𝔼 x ∈ B.carrier, g x)) ^ (1 / 4 : ℝ) -
          ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) ∧
      coefficientCost B.carrier cs + coefficientCost B.carrier ds ≤
        ((𝔼 x ∈ B.carrier, f x) + 𝔼 x ∈ B.carrier, g x) / (K * kappa) ∧
      ((𝔼 x ∈ B.carrier, f' x) < kappa ∨ (𝔼 x ∈ B.carrier, g' x) < kappa ∨
        ((∀ C, admissibleBohrShape B scale rankExtra minimumWidth C → ∀ z,
            cellAverage C.carrier f' z ≤ K * (𝔼 x ∈ B.carrier, f' x)) ∧
         (∀ C, admissibleBohrShape B scale rankExtra minimumWidth C → ∀ z,
            cellAverage C.carrier g' z ≤ K * (𝔼 x ∈ B.carrier, g' x)))) := by
  intro Shapes
  obtain ⟨f', g', cs, ds, hF, hG, hterminal⟩ :=
    exists_terminal_pair_with_cell_caps B.carrier Shapes hK hkappa f g
  refine ⟨f', g', cs, ds, hF, hG,
    Nat.add_le_add (hF.length_le_support hK hkappa) (hG.length_le_support hK hkappa),
    hF.bounds hf, hG.bounds hg, hF.supported hf hfsupport, hG.supported hg hgsupport,
    pair_potential_budget hF hG hK hkappa hf hg hfsupport hgsupport,
    pair_coefficientCost_le hF hG hK hkappa hf hg hfsupport hgsupport, ?_⟩
  rcases hterminal with hfsmall | hgsmall | ⟨hfcap, hgcap⟩
  · exact Or.inl hfsmall
  · exact Or.inr (Or.inl hgsmall)
  · exact Or.inr (Or.inr ⟨fun C hC z => hfcap C.carrier ⟨C, hC, rfl⟩ z,
      fun C hC z => hgcap C.carrier ⟨C, hC, rfl⟩ z⟩)

end Erdos3.Peeling

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_bohr_average_square_mean
    (L A B : Finset (ZMod N)) (hL : L.Nonempty) (hA : A.Nonempty) (hB : B.Nonempty)
    (R : CyclicBohr.Set N) (hRpos : 0 < R.radius) (hRreg : R.IsRankRegular)
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L → f x = 0)
    {M beta epsilon : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hepsilon : 0 < epsilon)
    (hlarge : beta ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R.carrier, correlation L f f (a - b + t)) :
    let sigma := localizedAverageScale R.rank (M ^ 2) epsilon
    ∃ C : CyclicBohr.Set N, C.frequencies = R.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (sigma : ℝ) * R.radius / 4 ≤ C.radius ∧ C.radius ≤ sigma * R.radius / 2 ∧
      C.carrier ⊆ R.carrier ∧
      beta - epsilon ≤ (∑ x, (𝔼 c ∈ C.carrier, f (x + c)) ^ 2) / L.card := by
  intro sigma
  obtain ⟨hsigma0, hsigma, herror⟩ := localizedAverageScale_spec R.rank (sq_nonneg M) hepsilon
  change 0 < sigma at hsigma0
  change sigma ≤ _ at hsigma
  change M ^ 2 * (400 * (max R.rank 1 : ℕ) * (sigma : ℝ)) ≤ epsilon at herror
  have hsigma1 : sigma ≤ 1 := by
    apply hsigma.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max R.rank 1) by omega)
  let kappa : ℝ≥0 := sigma / 2
  have hkappa0 : 0 < kappa := by dsimp [kappa]; positivity
  have hkappa1 : kappa ≤ 1 :=
    (div_le_self hsigma0.le (by norm_num : (1 : ℝ≥0) ≤ 2)).trans hsigma1
  have hkappasum : kappa + kappa = sigma := by dsimp [kappa]; ring
  obtain ⟨C, hfreq, hreg, hlo, hhi, hsub, _⟩ :=
    R.exists_controlled_regular_subdilate hRpos kappa hkappa0 hkappa1
  have hkappaR : (0 : ℝ) < kappa := by exact_mod_cast hkappa0
  have hCpos : 0 < C.radius := (show 0 < (kappa : ℝ) * R.radius / 2 by positivity).trans_le hlo
  have hlo' : (sigma : ℝ) * R.radius / 4 ≤ C.radius := by
    have h : (kappa : ℝ) * R.radius / 2 = (sigma : ℝ) * R.radius / 4 := by
      dsimp [kappa]
      ring
    rwa [h] at hlo
  have hhi' : C.radius ≤ (sigma : ℝ) * R.radius / 2 := by
    have h : (kappa : ℝ) * R.radius = (sigma : ℝ) * R.radius / 2 := by
      dsimp [kappa]
      ring
    rwa [h] at hhi
  have hCR : C.carrier ⊆ R.carrier := by
    apply hsub.trans
    simpa only [CyclicBohr.Set.ndilate_one] using
      CyclicBohr.Set.carrier_ndilate_mono (B := R) hkappa1
  have hTV : ∀ c ∈ C.carrier, ∀ d ∈ C.carrier,
      (∑ x, |realUniformMass R.carrier (x - (c - d)) - realUniformMass R.carrier x|) ≤
        400 * (max R.rank 1 : ℕ) * (sigma : ℝ) := by
    intro c hc d hd
    have hdiff := CyclicBohr.Set.sub_mem_ndilate (hsub hc) (hsub hd)
    rw [hkappasum] at hdiff
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hRreg hsigma hdiff
  have henergy := triple_smoothed_correlation_le_square_mean L A B R.carrier C.carrier
    hL hA hB R.carrier_nonempty C.carrier_nonempty f hsupport hf hTV
  refine ⟨C, hfreq, hreg, hCpos, hlo', hhi', hCR, ?_⟩
  linarith

end Erdos3.LocalConvolution

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_bohr_average_local_second_moment
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (A B : Finset (ZMod N)) (hA : A.Nonempty) (hB : B.Nonempty)
    (R : CyclicBohr.Set N) (hRpos : 0 < R.radius) (hRreg : R.IsRankRegular)
    {kappa : ℝ≥0} (hRL : R.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M beta epsilon : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hepsilon : 0 < epsilon)
    (hlarge : beta ≤ 𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R.carrier, correlation L.carrier f f (a - b + t)) :
    let sigma := localizedAverageScale R.rank (M ^ 2) epsilon
    ∃ C : CyclicBohr.Set N, C.frequencies = R.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (sigma : ℝ) * R.radius / 4 ≤ C.radius ∧ C.radius ≤ sigma * R.radius / 2 ∧
      C.carrier ⊆ R.carrier ∧
      beta - epsilon - 200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2 ≤
        𝔼 x ∈ L.carrier, (𝔼 c ∈ C.carrier, f (x + c)) ^ 2 := by
  intro sigma
  obtain ⟨C, hfreq, hreg, hpos, hlo, hhi, hCR, henergy⟩ :=
    exists_bohr_average_square_mean L.carrier A B L.carrier_nonempty hA hB R hRpos hRreg
      f hsupport hf hepsilon hlarge
  have hlocal := square_mean_le_local_add_boundary L hL C.carrier C.carrier_nonempty
    (hCR.trans hRL) hkappa f hsupport hf
  refine ⟨C, hfreq, hreg, hpos, hlo, hhi, hCR, ?_⟩
  linarith

end Erdos3.LocalConvolution

end

section

namespace Erdos3.Peeling

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_admissible_shape_selection
    (B : CyclicBohr.Set N) (scale : ℝ≥0) (rankExtra : ℕ) (minimumWidth : ℝ) :
    ∃ shape : Finset (ZMod N) → CyclicBohr.Set N, ∀ D,
      translatedCellFamily (admissibleBohrCarriers B scale rankExtra minimumWidth) D →
        admissibleBohrShape B scale rankExtra minimumWidth (shape D) ∧
          ∃ z, D = (shape D).carrier.image (fun t => z + t) := by
  classical
  have hex : ∀ D : Finset (ZMod N), ∃ C : CyclicBohr.Set N,
      translatedCellFamily (admissibleBohrCarriers B scale rankExtra minimumWidth) D →
        admissibleBohrShape B scale rankExtra minimumWidth C ∧
          ∃ z, D = C.carrier.image (fun t => z + t) := by
    intro D
    by_cases hD : translatedCellFamily (admissibleBohrCarriers B scale rankExtra minimumWidth) D
    · obtain ⟨E, ⟨C, hC, hE⟩, z, hz⟩ := hD
      exact ⟨C, fun _ => ⟨hC, z, by simpa only [hE] using hz⟩⟩
    · exact ⟨B, fun h => False.elim (hD h)⟩
  choose shape hshape using hex
  exact ⟨shape, hshape⟩

theorem admissible_shape_translation_control
    (B : CyclicBohr.Set N) (hB : B.IsRankRegular) {scale : ℝ≥0}
    (hscale : scale ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    {rankExtra : ℕ} {minimumWidth : ℝ} (D : Finset (ZMod N)) (C : CyclicBohr.Set N)
    (hC : admissibleBohrShape B scale rankExtra minimumWidth C)
    (hD : ∃ z, D = C.carrier.image (fun t => z + t)) :
    D.Nonempty ∧ C.carrier.Nonempty ∧ ∀ t ∈ C.carrier,
      (∑ y, |realUniformMass B.carrier (y - t) - realUniformMass B.carrier y|) ≤
        400 * (max B.rank 1 : ℕ) * (scale : ℝ) := by
  refine ⟨?_, C.carrier_nonempty, ?_⟩
  · obtain ⟨z, rfl⟩ := hD
    obtain ⟨x, hx⟩ := C.carrier_nonempty
    exact ⟨z + x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  · intro t ht
    apply CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hB hscale
    simpa only [CyclicBohr.Set.mem_iff, CyclicBohr.Set.mem_carrier] using hC.2.1 ht

end Erdos3.Peeling

end

section

namespace Erdos3.CellRefinement

open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem bohr_peeling_parent_bound
    (B : CyclicBohr.Set N) (hB : B.IsRankRegular) {scale : ℝ≥0}
    (hscale : scale ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (rankExtra : ℕ) (minimumWidth : ℝ) {K kappa T rho error W : ℝ}
    (hK : 0 < K) (hkappa : 0 < kappa) (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hT : 0 ≤ T) (hrho : 1 / 2 ≤ rho) (hW : 0 ≤ W)
    (a f g : ZMod N → ℝ) (origin : ZMod N) (ha : ∀ x, |a x| ≤ W)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B.carrier → f x = 0) (hgsupport : ∀ x, x ∉ B.carrier → g x = 0)
    {f' g' : ZMod N → ℝ} {cs ds : List (Finset (ZMod N))}
    (hF : Peeling.Chain B.carrier
      (Peeling.translatedCellFamily (Peeling.admissibleBohrCarriers B scale rankExtra minimumWidth))
      K kappa f f' cs)
    (hG : Peeling.Chain B.carrier
      (Peeling.translatedCellFamily (Peeling.admissibleBohrCarriers B scale rankExtra minimumWidth))
      K kappa g g' ds)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B scale rankExtra minimumWidth C →
      CellBilinearBound C.carrier a T)
    (hremainder : bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f' g' ≤
      T * rho * ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) + error) :
    bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f g ≤
      T * rho * ((𝔼 x ∈ B.carrier, f x) * (𝔼 x ∈ B.carrier, g x)) ^ (1 / 4 : ℝ) + error +
        (W * (400 * (max B.rank 1 : ℕ) * (scale : ℝ))) *
          (((𝔼 x ∈ B.carrier, f x) + 𝔼 x ∈ B.carrier, g x) / (K * kappa)) := by
  obtain ⟨shape, hshape⟩ := Peeling.exists_admissible_shape_selection B scale rankExtra minimumWidth
  apply peeling_parent_bound_of_remainder B.carrier_nonempty hF hG hK hkappa hKfactor hT hrho
    hW (by positivity) (fun D => (shape D).carrier) a origin ha hf hg hfsupport hgsupport _ hremainder
  intro D hD
  obtain ⟨hC, htranslate⟩ := hshape D hD
  obtain ⟨hDn, hCn, hTV⟩ := Peeling.admissible_shape_translation_control B hB hscale D (shape D) hC htranslate
  exact ⟨hDn, hCn, htranslate, hchildren (shape D) hC, hTV⟩

theorem bohr_parent_bound_from_capped
    (B : CyclicBohr.Set N) (hB : B.IsRankRegular) {scale : ℝ≥0}
    (hscale : scale ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (rankExtra : ℕ) (minimumWidth : ℝ) {K kappa T rho epsilon eta W : ℝ}
    (hK : 0 < K) (hkappa : 0 < kappa) (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hT : 0 ≤ T) (hrho : 1 / 2 ≤ rho) (hepsilon : 0 ≤ epsilon) (heta : 0 ≤ eta) (hW : 0 ≤ W)
    (htiny : W * kappa ^ (3 / 4 : ℝ) ≤ epsilon)
    (a f g : ZMod N → ℝ) (origin : ZMod N) (ha : ∀ x, |a x| ≤ W)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ B.carrier → f x = 0) (hgsupport : ∀ x, x ∉ B.carrier → g x = 0)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B scale rankExtra minimumWidth C →
      CellBilinearBound C.carrier a T)
    (hcapped : ∀ f' g' : ZMod N → ℝ,
      (∀ x, 0 ≤ f' x ∧ f' x ≤ 1) → (∀ x, 0 ≤ g' x ∧ g' x ≤ 1) →
      (∀ x, x ∉ B.carrier → f' x = 0) → (∀ x, x ∉ B.carrier → g' x = 0) →
      kappa ≤ (𝔼 x ∈ B.carrier, f' x) → kappa ≤ (𝔼 x ∈ B.carrier, g' x) →
      (∀ C, Peeling.admissibleBohrShape B scale rankExtra minimumWidth C → ∀ z,
        cellAverage C.carrier f' z ≤ K * (𝔼 x ∈ B.carrier, f' x)) →
      (∀ C, Peeling.admissibleBohrShape B scale rankExtra minimumWidth C → ∀ z,
        cellAverage C.carrier g' z ≤ K * (𝔼 x ∈ B.carrier, g' x)) →
      bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f' g' ≤
        (T * rho + epsilon) * ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) + eta) :
    bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f g ≤
      (T * rho + epsilon) * ((𝔼 x ∈ B.carrier, f x) * (𝔼 x ∈ B.carrier, g x)) ^ (1 / 4 : ℝ) + eta +
        (W * (400 * (max B.rank 1 : ℕ) * (scale : ℝ))) *
          (((𝔼 x ∈ B.carrier, f x) + 𝔼 x ∈ B.carrier, g x) / (K * kappa)) := by
  obtain ⟨f', g', cs, ds, hF, hG, _, hfb, hgb, hfs, hgs, _, _, hterminal⟩ :=
    Peeling.exists_budgeted_bohr_peeling B scale rankExtra minimumWidth hK hkappa f g
      (fun x => (hf x).1) (fun x => (hg x).1) hfsupport hgsupport
  have hf' : ∀ x, 0 ≤ f' x ∧ f' x ≤ 1 := fun x => ⟨(hfb x).1, (hfb x).2.trans (hf x).2⟩
  have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ 1 := fun x => ⟨(hgb x).1, (hgb x).2.trans (hg x).2⟩
  have hPhi := quarter_cell_potential_mono B.carrier f f' g g' (fun x => (hfb x).1)
    (fun x => (hgb x).1) (fun x => (hfb x).2) (fun x => (hgb x).2)
  have hPhi0 : 0 ≤ ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (Finset.expect_nonneg (fun x _ => (hf' x).1))
      (Finset.expect_nonneg (fun x _ => (hg' x).1))) _
  have hrem : bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f' g' ≤
      (T * rho + epsilon) * ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) + eta := by
    by_cases hsmall : min (𝔼 x ∈ B.carrier, f' x) (𝔼 x ∈ B.carrier, g' x) < kappa
    · have h := tiny_cell_integral_le B.carrier B.carrier_nonempty a f' g' origin hW
        (fun x => (le_abs_self (a x)).trans (ha x)) hf' hg' hsmall
      have hcoef := mul_nonneg hT (show 0 ≤ rho by linarith)
      have ht := mul_le_mul_of_nonneg_right htiny hPhi0
      nlinarith only [h, ht, mul_nonneg hcoef hPhi0, heta]
    · have hlower := le_min_iff.mp (le_of_not_gt hsmall)
      rcases hterminal with hsmallF | hsmallG | ⟨hcapF, hcapG⟩
      · exact False.elim (hsmall (min_lt_iff.mpr (Or.inl hsmallF)))
      · exact False.elim (hsmall (min_lt_iff.mpr (Or.inr hsmallG)))
      · exact hcapped f' g' hf' hg' hfs hgs hlower.1 hlower.2 hcapF hcapG
  have hrem' : bilinearIntegral B.carrier B.carrier (fun r => a (origin + r)) f' g' ≤
      T * rho * ((𝔼 x ∈ B.carrier, f' x) * (𝔼 x ∈ B.carrier, g' x)) ^ (1 / 4 : ℝ) +
        (epsilon * ((𝔼 x ∈ B.carrier, f x) * (𝔼 x ∈ B.carrier, g x)) ^ (1 / 4 : ℝ) + eta) := by
    have h := mul_le_mul_of_nonneg_left hPhi hepsilon
    nlinarith only [hrem, h]
  have h := bohr_peeling_parent_bound B hB hscale rankExtra minimumWidth hK hkappa hKfactor
    hT hrho hW a f g origin ha hf hg hfsupport hgsupport hF hG hchildren hrem'
  nlinarith only [h]

end Erdos3.CellRefinement

end

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal
open CyclicCrootSisask

variable {N : ℕ} [NeZero N]

noncomputable def unbalancedRankExtra (c p H : ℝ) : ℕ :=
  ⌈almostPeriodicityWidthConstant (c / 64) * (1 + (3 * H + 1) * p ^ 2) ^ 4⌉₊

noncomputable def unbalancedMinimumWidth (S : CyclicBohr.Set N) (M c p H : ℝ) (q : ℕ) : ℝ :=
  (localizedAverageScale S.rank (M ^ (2 * q)) ((1 + c) ^ q - (1 + c / 2) ^ q) : ℝ) *
    (localizedAverageScale (S.rank + unbalancedRankExtra c p H) (M ^ 2) (c / 64) : ℝ) *
    S.radius / 8 * Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
      (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + S.rank))))

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

open CyclicCrootSisask

theorem unbalanced_power_gap {c : ℝ} (hc : 0 < c) {q : ℕ} (hq : 0 < q) :
    c / 2 ≤ (1 + c) ^ q - (1 + c / 2) ^ q := by
  have h : ∀ n : ℕ, c / 2 ≤ (1 + c) ^ (n + 1) - (1 + c / 2) ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num; linarith
    | succ n ih =>
      have hd : 0 ≤ (1 + c) ^ (n + 1) - (1 + c / 2) ^ (n + 1) := by linarith
      have hb : 0 ≤ (1 + c / 2) ^ (n + 1) := pow_nonneg (by linarith) _
      have hmul := mul_nonneg hc.le hd
      have hmul' := mul_nonneg hc.le hb
      change c / 2 ≤ (1 + c) ^ ((n + 1) + 1) - (1 + c / 2) ^ ((n + 1) + 1)
      rw [pow_succ (1 + c) (n + 1), pow_succ (1 + c / 2) (n + 1)]
      nlinarith
  cases q with
  | zero => omega
  | succ n => exact h n

noncomputable def unbalancedErrorBudget (c : ℝ) : ℝ := -Real.log (c / 32)

theorem unbalancedErrorBudget_spec {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ unbalancedErrorBudget c ∧ Real.exp (-unbalancedErrorBudget c) / 2 = c / 64 := by
  constructor
  · unfold unbalancedErrorBudget
    apply neg_nonneg.mpr
    exact Real.log_nonpos (by positivity) (by linarith)
  · unfold unbalancedErrorBudget
    rw [neg_neg, Real.exp_log (by positivity)]
    ring

noncomputable def unbalancedWidthLoss (rank : ℕ) (c p H : ℝ) : ℝ :=
  ((rank : ℝ) + 2 * H * p ^ 2 + unbalancedErrorBudget c + 1600) +
    (((rank + unbalancedRankExtra c p H : ℕ) : ℝ) + 2 * p + unbalancedErrorBudget c + 1600) +
    8 + almostPeriodicityWidthConstant (c / 64) *
      (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + rank))

theorem unbalancedMinimumWidth_exp_lower {N : ℕ} [NeZero N]
    (S : CyclicBohr.Set N) {M c p H : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hcap : M ≤ Real.exp p) {q : ℕ} (hq : 0 < q) (hqp : (q : ℝ) ≤ H * p) :
    S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H) ≤
      unbalancedMinimumWidth S M c p H q := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨hE, hEeq⟩ := unbalancedErrorBudget_spec hc hc1
  have hMpow : M ^ (2 * q) ≤ Real.exp (2 * H * p ^ 2) := by
    calc
      _ ≤ (Real.exp p) ^ (2 * q) := pow_le_pow_left₀ hM hcap _
      _ = Real.exp (((2 * q : ℕ) : ℝ) * p) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hqp hp0]
  have hMtwo : M ^ 2 ≤ Real.exp (2 * p) := by
    calc
      _ ≤ (Real.exp p) ^ 2 := pow_le_pow_left₀ hM hcap _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have heps : Real.exp (-unbalancedErrorBudget c) / 2 ≤
      (1 + c) ^ q - (1 + c / 2) ^ q := by
    rw [hEeq]
    exact (show c / 64 ≤ c / 2 by linarith).trans (unbalanced_power_gap hc hq)
  have hκ := localizedAverageScale_exp_lower_of_error S.rank (pow_nonneg hM (2 * q))
    hMpow (by positivity : 0 ≤ 2 * H * p ^ 2) hE heps
  have hσ := localizedAverageScale_exp_lower_of_error (S.rank + unbalancedRankExtra c p H)
    (sq_nonneg M) hMtwo (by positivity : 0 ≤ 2 * p) hE hEeq.le
  have h8 : Real.exp (-8 : ℝ) ≤ 1 / 8 := by
    have h : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp 8]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  let a := (S.rank : ℝ) + 2 * H * p ^ 2 + unbalancedErrorBudget c + 1600
  let b := ((S.rank + unbalancedRankExtra c p H : ℕ) : ℝ) + 2 * p + unbalancedErrorBudget c + 1600
  let t := almostPeriodicityWidthConstant (c / 64) *
    (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + S.rank))
  have hSnonneg := S.radius_nonneg
  have hexp : Real.exp (-(a + b + 8 + t)) =
      Real.exp (-a) * Real.exp (-b) * Real.exp (-8) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change S.radius * Real.exp (-(a + b + 8 + t)) ≤ _
  calc
    _ = Real.exp (-a) * Real.exp (-b) * S.radius * Real.exp (-8) * Real.exp (-t) := by
      rw [hexp]
      ring
    _ ≤ (localizedAverageScale S.rank (M ^ (2 * q)) ((1 + c) ^ q - (1 + c / 2) ^ q) : ℝ) *
        (localizedAverageScale (S.rank + unbalancedRankExtra c p H) (M ^ 2) (c / 64) : ℝ) *
        S.radius * (1 / 8) * Real.exp (-t) := by gcongr
    _ = _ := by unfold unbalancedMinimumWidth; dsimp only [t]; ring

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped NNReal

noncomputable def coordinatedMatchingScale (rank : ℕ) (M delta c : ℝ)
    (kappa : ℝ≥0) : ℝ≥0 :=
  min (kappa / 2) (min (controlledLocalMomentScale rank M delta)
    (localizedAverageScale rank (M ^ 2) (c / 32) / 2))

theorem coordinatedMatchingScale_spec (rank : ℕ) {M delta c : ℝ} {kappa : ℝ≥0}
    (hM : 0 ≤ M) (hdelta : 0 < delta) (hc : 0 < c) (hkappa : 0 < kappa) :
    0 < coordinatedMatchingScale rank M delta c kappa ∧
      coordinatedMatchingScale rank M delta c kappa ≤ kappa / 2 ∧
      coordinatedMatchingScale rank M delta c kappa ≤ controlledLocalMomentScale rank M delta ∧
      coordinatedMatchingScale rank M delta c kappa + coordinatedMatchingScale rank M delta c kappa ≤
        1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      M ^ 2 * (400 * (max rank 1 : ℕ) *
        ((coordinatedMatchingScale rank M delta c kappa + coordinatedMatchingScale rank M delta c kappa : ℝ≥0) : ℝ)) ≤
          c / 32 := by
  obtain ⟨hmoment, _, _⟩ := controlledLocalMomentScale_spec rank hM hdelta
  obtain ⟨hboundary, hsmall, herror⟩ := localizedAverageScale_spec rank (sq_nonneg M)
    (show 0 < c / 32 by positivity)
  have hleft : coordinatedMatchingScale rank M delta c kappa ≤ kappa / 2 := min_le_left _ _
  have hmomentBound : coordinatedMatchingScale rank M delta c kappa ≤
      controlledLocalMomentScale rank M delta := (min_le_right _ _).trans (min_le_left _ _)
  have hboundaryBound : coordinatedMatchingScale rank M delta c kappa ≤
      localizedAverageScale rank (M ^ 2) (c / 32) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsum : coordinatedMatchingScale rank M delta c kappa + coordinatedMatchingScale rank M delta c kappa ≤
      localizedAverageScale rank (M ^ 2) (c / 32) := by
    simpa only [add_halves] using add_le_add hboundaryBound hboundaryBound
  refine ⟨lt_min (div_pos hkappa (by norm_num)) (lt_min hmoment (div_pos hboundary (by norm_num))),
    hleft, hmomentBound, hsum.trans hsmall, ?_⟩
  have hsumR : ((coordinatedMatchingScale rank M delta c kappa + coordinatedMatchingScale rank M delta c kappa : ℝ≥0) : ℝ) ≤
      localizedAverageScale rank (M ^ 2) (c / 32) := by exact_mod_cast hsum
  apply le_trans _ herror
  gcongr

noncomputable def coordinatedMatchingScaleLoss (rank : ℕ) (P K delta c : ℝ) : ℝ :=
  K + rank + 2 * P + localMomentErrorBudget delta + unbalancedErrorBudget c + 1604

theorem coordinatedMatchingScale_exp_lower (rank : ℕ)
    {M P K delta c : ℝ} {kappa : ℝ≥0}
    (hM : 0 ≤ M) (hcap : M ≤ Real.exp P) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hdelta : 0 < delta) (hc : 0 < c) (hc1 : c ≤ 1)
    (hkappa : Real.exp (-K) ≤ (kappa : ℝ)) :
    Real.exp (-coordinatedMatchingScaleLoss rank P K delta c) ≤
      (coordinatedMatchingScale rank M delta c kappa : ℝ) := by
  have hEd := (localMomentErrorBudget_spec hdelta).1
  obtain ⟨hEc, hEceq⟩ := unbalancedErrorBudget_spec hc hc1
  have hmoment := controlledLocalMomentScale_exp_lower rank hM hcap hP hdelta
  have hMtwo : M ^ 2 ≤ Real.exp (2 * P) := by
    calc
      _ ≤ (Real.exp P) ^ 2 := pow_le_pow_left₀ hM hcap 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hboundary := localizedAverageScale_exp_lower_of_error rank (sq_nonneg M) hMtwo
    (show 0 ≤ 2 * P by positivity) hEc
    (show Real.exp (-unbalancedErrorBudget c) / 2 ≤ c / 32 by rw [hEceq]; linarith)
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have hhalf {a : ℝ} {r : ℝ≥0} (ha : Real.exp (-a) ≤ (r : ℝ)) :
      Real.exp (-(a + 2)) ≤ ((r / 2 : ℝ≥0) : ℝ) := by
    calc
      _ = Real.exp (-a) * Real.exp (-2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (r : ℝ) * (1 / 2) := mul_le_mul ha htwo (Real.exp_nonneg _) r.coe_nonneg
      _ = _ := by change _ = (r : ℝ) / 2; ring
  have hrank : (0 : ℝ) ≤ rank := Nat.cast_nonneg rank
  have houter : Real.exp (-coordinatedMatchingScaleLoss rank P K delta c) ≤
      ((kappa / 2 : ℝ≥0) : ℝ) := by
    apply le_trans _ (hhalf hkappa)
    apply Real.exp_le_exp.mpr
    unfold coordinatedMatchingScaleLoss
    linarith
  have hmom : Real.exp (-coordinatedMatchingScaleLoss rank P K delta c) ≤
      (controlledLocalMomentScale rank M delta : ℝ) := by
    apply le_trans _ hmoment
    apply Real.exp_le_exp.mpr
    unfold coordinatedMatchingScaleLoss
    linarith
  have hbound : Real.exp (-coordinatedMatchingScaleLoss rank P K delta c) ≤
      ((localizedAverageScale rank (M ^ 2) (c / 32) / 2 : ℝ≥0) : ℝ) := by
    apply le_trans _ (hhalf hboundary)
    apply Real.exp_le_exp.mpr
    unfold coordinatedMatchingScaleLoss
    linarith
  change _ ≤ min ((kappa / 2 : ℝ≥0) : ℝ)
    (min (controlledLocalMomentScale rank M delta : ℝ)
      ((localizedAverageScale rank (M ^ 2) (c / 32) / 2 : ℝ≥0) : ℝ))
  exact le_min houter (le_min hmom hbound)

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

noncomputable def matchingWidthLoss (rank : ℕ) (P K delta c : ℝ) : ℝ :=
  K + coordinatedMatchingScaleLoss rank P K delta c + 12

theorem matchingWidthLoss_nonneg (rank : ℕ) {P K delta c : ℝ}
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hdelta : 0 < delta) (hc : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ matchingWidthLoss rank P K delta c := by
  have hEd := (localMomentErrorBudget_spec hdelta).1
  have hEc := (unbalancedErrorBudget_spec hc hc1).1
  unfold matchingWidthLoss coordinatedMatchingScaleLoss
  positivity

variable {N : ℕ} [NeZero N]

theorem exists_coordinated_bohr_matching
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    {W epsilon M P K delta c : ℝ} (hW : 0 ≤ W) (hepsilon : 0 < epsilon)
    (hM : 0 ≤ M) (hcap : M ≤ Real.exp P) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hdelta : 0 < delta) (hc : 0 < c) (hc1 : c ≤ 1)
    (kappa : ℝ≥0) (hkappa : kappa ≤ localizedAverageScale B.rank W (epsilon / 4))
    (hkappaLog : Real.exp (-K) ≤ (kappa : ℝ)) :
    let tau := coordinatedMatchingScale B.rank M delta c kappa
    ∃ L S : CyclicBohr.Set N,
      L.frequencies = B.frequencies ∧ S.frequencies = L.frequencies ∧
      L.IsRankRegular ∧ S.IsRankRegular ∧ 0 < L.radius ∧ 0 < S.radius ∧
      L.radius ≤ B.radius / 3 ∧ S.radius ≤ L.radius ∧
      B.radius * Real.exp (-(K + 6)) ≤ L.radius ∧
      B.radius * Real.exp (-matchingWidthLoss B.rank P K delta c) ≤ S.radius ∧
      L.carrier ⊆ (B.ndilate (kappa / 3)).carrier ∧
      S.carrier ⊆ (L.ndilate tau).carrier ∧
      S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M delta)).carrier ∧
      tau + tau ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) ∧
      M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((tau + tau : ℝ≥0) : ℝ)) ≤ c / 32 ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |bilinearIntegral B.carrier B.carrier a f g -
          parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤ epsilon := by
  intro tau
  have hkappa0 : 0 < kappa := by
    exact_mod_cast (Real.exp_pos (-K)).trans_le hkappaLog
  obtain ⟨htau0, htau, hmoment, hsmall, herror⟩ :=
    coordinatedMatchingScale_spec B.rank hM hdelta hc hkappa0
  obtain ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos,
      hLlo, hLhi, hSlo, hShi, hLB, hSL, hcompare⟩ :=
    exists_bohr_matching_scales_with_scales B hBpos hB hW hepsilon kappa tau
      hkappa0 hkappa htau0 htau
  have hLrank : L.rank = B.rank := congrArg Finset.card hLfreq
  have hkappa1 : kappa ≤ 1 := hkappa.trans
    (localizedAverageScale_le_one B.rank hW (show 0 < epsilon / 4 by positivity))
  have htau1 : tau ≤ 1 := htau.trans
    ((div_le_self (by positivity) (by norm_num)).trans hkappa1)
  have hkappa1R : (kappa : ℝ) ≤ 1 := by exact_mod_cast hkappa1
  have htau1R : (tau : ℝ) ≤ 1 := by exact_mod_cast htau1
  have hLwidth : L.radius ≤ B.radius / 3 := by
    have h := mul_le_mul_of_nonneg_right hkappa1R B.radius_nonneg
    linarith
  have hSwidth : S.radius ≤ L.radius :=
    hShi.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right htau1R L.radius_nonneg)
  have h6 : Real.exp (-6 : ℝ) ≤ 1 / 6 := by
    have h : (6 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp 6]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have h12 : Real.exp (-12 : ℝ) ≤ 1 / 12 := by
    have h : (12 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp 12]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have htauLog := coordinatedMatchingScale_exp_lower B.rank hM hcap hP hK hdelta hc hc1 hkappaLog
  have hBnonneg := B.radius_nonneg
  have hLlower : B.radius * Real.exp (-(K + 6)) ≤ L.radius := by
    calc
      _ = Real.exp (-K) * B.radius * Real.exp (-6) := by
        rw [neg_add, Real.exp_add]
        ring
      _ ≤ (kappa : ℝ) * B.radius * (1 / 6) := by gcongr
      _ = (kappa : ℝ) * B.radius / 6 := by ring
      _ ≤ _ := hLlo
  have hSlower : B.radius * Real.exp (-matchingWidthLoss B.rank P K delta c) ≤ S.radius := by
    calc
      _ = Real.exp (-K) * Real.exp (-coordinatedMatchingScaleLoss B.rank P K delta c) *
          B.radius * Real.exp (-12) := by
        unfold matchingWidthLoss
        rw [neg_add, Real.exp_add, neg_add, Real.exp_add]
        ring
      _ ≤ (kappa : ℝ) * (tau : ℝ) * B.radius * (1 / 12) := by gcongr
      _ = (kappa : ℝ) * (tau : ℝ) * B.radius / 12 := by ring
      _ ≤ _ := hSlo
  refine ⟨L, S, hLfreq, hSfreq.trans hLfreq.symm, hLreg, hSreg, hLpos, hSpos,
    hLwidth, hSwidth, hLlower, hSlower, hLB, hSL, ?_, ?_, ?_, hcompare⟩
  · apply hSL.trans
    apply CyclicBohr.Set.carrier_ndilate_mono
    simpa only [hLrank] using hmoment
  · simpa only [hLrank] using hsmall
  · simpa only [hLrank] using herror

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

theorem matchingWidthLoss_outer (rank : ℕ) (P A E T delta c : ℝ) :
    matchingWidthLoss rank P (outerMatchingScaleLoss rank A E T) delta c =
      2 * T + 3 * rank + 2 * A + 2 * E + 2 * P +
        localMomentErrorBudget delta + unbalancedErrorBudget c + 4820 := by
  unfold matchingWidthLoss coordinatedMatchingScaleLoss outerMatchingScaleLoss
  ring

variable {N : ℕ} [NeZero N]

theorem exists_parent_controlled_matching
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    {W A E M P T delta c : ℝ} {scale : ℝ≥0}
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hM : 0 ≤ M) (hMcap : M ≤ Real.exp P) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hdelta : 0 < delta) (hc : 0 < c) (hc1 : c ≤ 1)
    (hscale : Real.exp (-T) ≤ (scale : ℝ)) :
    let kappa := outerMatchingScale B.rank W (Real.exp (-E)) scale
    let tau := coordinatedMatchingScale B.rank M delta c kappa
    let K := outerMatchingScaleLoss B.rank A E T
    ∃ L S : CyclicBohr.Set N,
      L.frequencies = B.frequencies ∧ S.frequencies = L.frequencies ∧
      L.IsRankRegular ∧ S.IsRankRegular ∧ 0 < L.radius ∧ 0 < S.radius ∧
      L.radius ≤ B.radius / 3 ∧ S.radius ≤ L.radius ∧
      B.radius * Real.exp (-(K + 6)) ≤ L.radius ∧
      B.radius * Real.exp (-matchingWidthLoss B.rank P K delta c) ≤ S.radius ∧
      L.carrier ⊆ (B.ndilate scale).carrier ∧
      S.carrier ⊆ (L.ndilate tau).carrier ∧
      S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M delta)).carrier ∧
      tau + tau ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) ∧
      M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((tau + tau : ℝ≥0) : ℝ)) ≤ c / 32 ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |bilinearIntegral B.carrier B.carrier a f g -
          parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  intro kappa tau K
  have hscale0 : 0 < scale := by exact_mod_cast (Real.exp_pos (-T)).trans_le hscale
  obtain ⟨_, hkappaScale, hkappa⟩ := outerMatchingScale_spec B.rank hW (Real.exp_pos (-E)) hscale0
  have hkappaLog := outerMatchingScale_exp_lower B.rank hW hWcap hA hE hT hscale
  have hK : 0 ≤ K := outerMatchingScaleLoss_nonneg B.rank hA hE hT
  obtain ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos, hLwidth, hSwidth,
      hLlower, hSlower, hLB, hSL, hmoment, hsmall, herror, hcompare⟩ :=
    exists_coordinated_bohr_matching B hBpos hB hW (Real.exp_pos (-E)) hM hMcap hP hK
      hdelta hc hc1 kappa hkappa hkappaLog
  refine ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos, hLwidth, hSwidth,
    hLlower, hSlower, ?_, hSL, hmoment, hsmall, herror, hcompare⟩
  apply hLB.trans
  apply CyclicBohr.Set.carrier_ndilate_mono
  exact (div_le_self (show 0 ≤ kappa by positivity) (by norm_num : (1 : ℝ≥0) ≤ 3)).trans hkappaScale

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem matched_potential_contraction
    (L S C : Finset G) (hL : L.Nonempty) (hLsymm : -L = L)
    (hS : S.Nonempty) (hC : C.Nonempty) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hgsupport : ∀ x, x ∉ L → g x = 0)
    {u v M K c eta : ℝ} (hu : 0 < u) (hv : 0 < v) (heta : 0 ≤ eta)
    (hmeanf : (𝔼 x ∈ L, f x) ≤ u) (hmeang : (𝔼 x ∈ L, g x) ≤ v)
    (hcapg : ∀ x, g x / v ≤ M)
    (hcellf : ∀ x, cellAverage C f x / u ≤ K)
    (hcellg : ∀ x, cellAverage C g x / v ≤ K)
    (hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L (x - (s + t)) - realUniformMass L x|) ≤ eta)
    (hsecond :
      (1 + c + M ^ 2 * eta ≤ 𝔼 x ∈ L, cellAverage C (fun y => f y / u) x ^ 2) ∨
      (1 + c + M ^ 2 * eta ≤ 𝔼 x ∈ L, cellAverage C (fun y => g y / v) x ^ 2)) :
    (𝔼 z ∈ matchedCellSpace L S,
      (matchedFirstCell C f z * matchedSecondCell C g z) ^ (1 / 4 : ℝ)) ≤
      (1 - c / (4 * (1 + Real.sqrt K) ^ 2)) * (u * v) ^ (1 / 4 : ℝ) := by
  apply normalized_quarter_potential_contraction_either (matchedCellSpace L S)
    (matchedCellSpace_nonempty hL hS) (matchedFirstCell C f) (matchedSecondCell C g) hu hv
    (fun z => cellAverage_nonneg C f hf z.1)
    (fun z => cellAverage_nonneg C g hg (-z.1 + z.2.1 + z.2.2))
    ((mean_matchedFirstCell_le L S C hS hC f hf hfsupport).trans hmeanf)
    ((mean_matchedSecondCell_le L S C hS hC g hg hgsupport).trans hmeang)
    (fun z => hcellf z.1) (fun z => hcellg (-z.1 + z.2.1 + z.2.2))
  rcases hsecond with hsecond | hsecond
  · left
    have heq :
        (𝔼 z ∈ matchedCellSpace L S, (matchedFirstCell C f z / u) ^ 2) =
          𝔼 x ∈ L, cellAverage C (fun y => f y / u) x ^ 2 := by
      simp only [matchedCellSpace, Finset.expect_product, matchedFirstCell,
        cellAverage_div, Finset.expect_const hS]
    rw [heq]
    linarith [mul_nonneg (sq_nonneg M) heta]
  · right
    have hnormg : ∀ x, 0 ≤ g x / v ∧ g x / v ≤ M :=
      fun x => ⟨div_nonneg (hg x) hv.le, hcapg x⟩
    have hshift := matchedSecondCell_second_moment_ge L S C hLsymm hS hC
      (fun y => g y / v) hnormg hTV
    have heq :
        (𝔼 z ∈ matchedCellSpace L S, matchedSecondCell C (fun y => g y / v) z ^ 2) =
          𝔼 z ∈ matchedCellSpace L S, (matchedSecondCell C g z / v) ^ 2 := by
      simp only [matchedSecondCell, cellAverage_div]
    rw [heq] at hshift
    linarith

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Pointwise NNReal

variable {N : ℕ} [NeZero N]

theorem bohr_matched_potential_contraction
    (L : CyclicBohr.Set N) (hL : L.IsRankRegular) (S C : Finset (ZMod N))
    (hS : S.Nonempty) (hC : C.Nonempty) {kappa : ℝ≥0}
    (hSL : S ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M K c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (hc1 : c ≤ 1)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) ≤ u) (hmeang : (𝔼 x ∈ L.carrier, g x) ≤ v)
    (hcapg : ∀ x, g x / v ≤ M)
    (hcellf : ∀ x, cellAverage C f x / u ≤ K)
    (hcellg : ∀ x, cellAverage C g x / v ≤ K)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 2)
    (hsecond : (1 + c ≤ 𝔼 x ∈ L.carrier, cellAverage C (fun y => f y / u) x ^ 2) ∨
      (1 + c ≤ 𝔼 x ∈ L.carrier, cellAverage C (fun y => g y / v) x ^ 2)) :
    let rho := 1 - c / (8 * (1 + Real.sqrt K) ^ 2)
    3 / 4 ≤ rho ∧ rho < 1 ∧
      (𝔼 z ∈ matchedCellSpace L.carrier S,
        (matchedFirstCell C f z * matchedSecondCell C g z) ^ (1 / 4 : ℝ)) ≤
        rho * (u * v) ^ (1 / 4 : ℝ) := by
  intro rho
  let eta : ℝ := 400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)
  have heta : 0 ≤ eta := by dsimp [eta]; positivity
  have hsymm : -L.carrier = L.carrier := by
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp h
      exact (L.neg_mem_iff y).2 hy
    · intro h
      exact Finset.mem_neg.mpr ⟨-x, (L.neg_mem_iff x).2 h, neg_neg x⟩
  have hTV : ∀ s ∈ S, ∀ t ∈ S,
      (∑ x, |realUniformMass L.carrier (x - (s + t)) - realUniformMass L.carrier x|) ≤ eta := by
    intro s hs t ht
    exact CyclicBohr.Set.uniformMass_translation_le_of_rankRegular hL hkappa
      (CyclicBohr.Set.add_mem_ndilate (hSL hs) (hSL ht))
  have hsecond' :
      (1 + c / 2 + M ^ 2 * eta ≤ 𝔼 x ∈ L.carrier, cellAverage C (fun y => f y / u) x ^ 2) ∨
      (1 + c / 2 + M ^ 2 * eta ≤ 𝔼 x ∈ L.carrier, cellAverage C (fun y => g y / v) x ^ 2) := by
    change M ^ 2 * eta ≤ c / 2 at herror
    rcases hsecond with hsecond | hsecond
    · left; linarith
    · right; linarith
  have h := matched_potential_contraction L.carrier S C L.carrier_nonempty hsymm hS hC f g hf hg
    hfsupport hgsupport hu hv heta hmeanf hmeang hcapg hcellf hcellg hTV hsecond'
  have heq : c / 2 / (4 * (1 + Real.sqrt K) ^ 2) = c / (8 * (1 + Real.sqrt K) ^ 2) := by
    rw [div_div]
    congr 1
    ring
  rw [heq] at h
  have hbounds := quarter_contraction_factor_bounds (M := K) (c := c / 2)
    (by linarith) (by linarith)
  rw [heq] at hbounds
  exact ⟨hbounds.1, hbounds.2, h⟩

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

open CyclicCrootSisask

theorem unbalancedRankExtra_le {c p H : ℝ} (hc : 0 < c) :
    (unbalancedRankExtra c p H : ℝ) ≤
      almostPeriodicityWidthConstant (c / 64) * (1 + (3 * H + 1) * p ^ 2) ^ 4 + 1 := by
  have hK := (almostPeriodicityWidthConstant_pos (show 0 < c / 64 by positivity)).le
  unfold unbalancedRankExtra
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem unbalancedWidthLoss_nonneg (rank : ℕ) {c p H : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H) :
    0 ≤ unbalancedWidthLoss rank c p H := by
  have hK := (almostPeriodicityWidthConstant_pos (show 0 < c / 64 by positivity)).le
  have hE := (unbalancedErrorBudget_spec hc hc1).1
  have hlog : 0 ≤ Real.log (2 + (rank : ℝ)) :=
    Real.log_nonneg (by have hr : (0 : ℝ) ≤ (rank : ℝ) := Nat.cast_nonneg rank; linarith)
  unfold unbalancedWidthLoss
  positivity

theorem unbalancedWidthLoss_le_polynomial (rank : ℕ) {c p H : ℝ} (hc : 0 < c) :
    unbalancedWidthLoss rank c p H ≤
      2 * (rank : ℝ) +
        almostPeriodicityWidthConstant (c / 64) * (1 + (3 * H + 1) * p ^ 2) ^ 4 +
        2 * H * p ^ 2 + 2 * p + 2 * unbalancedErrorBudget c + 3209 +
        almostPeriodicityWidthConstant (c / 64) * (3 + (3 * H + 1) * p ^ 2 + rank) := by
  have hK := (almostPeriodicityWidthConstant_pos (show 0 < c / 64 by positivity)).le
  have hR := unbalancedRankExtra_le (p := p) (H := H) hc
  have hlog : Real.log (2 + (rank : ℝ)) ≤ (rank : ℝ) + 2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + (rank : ℝ))
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog hK
  unfold unbalancedWidthLoss
  push_cast
  nlinarith

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

open scoped BigOperators NNReal

noncomputable def unbalancedReturnWidthLoss (rank : ℕ) (c p H A E : ℝ) : ℝ :=
  (rank : ℝ) + A + E + 1602 + unbalancedWidthLoss rank c p H

theorem unbalanced_return_width_lower {N : ℕ} [NeZero N]
    (S : CyclicBohr.Set N) (c p H : ℝ) {W A E : ℝ}
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E) ≤
      (CellRefinement.independentReturnScale S.rank W (Real.exp (-E)) : ℝ) * S.radius *
        Real.exp (-unbalancedWidthLoss S.rank c p H) := by
  have h := CellRefinement.independentReturnScale_exp_lower S.rank hW hWcap hA hE
  calc
    _ = Real.exp (-((S.rank : ℝ) + A + E + 1602)) * S.radius *
        Real.exp (-unbalancedWidthLoss S.rank c p H) := by
      unfold unbalancedReturnWidthLoss
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h S.radius_nonneg) (Real.exp_nonneg _)

variable {N : ℕ} [NeZero N]

end Erdos3.LocalConvolution

end

section

namespace Erdos3.Peeling

open scoped NNReal

variable {N : ℕ} [NeZero N]

theorem admissibleBohrShape_transfer
    {B S C : CyclicBohr.Set N} {scaleB scaleS : ℝ≥0}
    {extraB extraS : ℕ} {widthB widthS : ℝ}
    (hsub : (S.ndilate scaleS).carrier ⊆ (B.ndilate scaleB).carrier)
    (hrank : S.rank + extraS ≤ B.rank + extraB) (hwidth : widthB ≤ widthS)
    (hC : admissibleBohrShape S scaleS extraS widthS C) :
    admissibleBohrShape B scaleB extraB widthB C :=
  ⟨hC.1, hC.2.1.trans hsub, hC.2.2.1.trans hrank, hwidth.trans hC.2.2.2⟩

end Erdos3.Peeling

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

noncomputable def refinementMatchingWidthLoss (rank : ℕ) (p H Q E J T delta : ℝ) : ℝ :=
  matchingWidthLoss rank p (outerMatchingScaleLoss rank Q E T) delta (localMomentGain delta) +
    unbalancedReturnWidthLoss rank (localMomentGain delta) p H Q J

variable {N : ℕ} [NeZero N]

theorem exists_refinement_matching_geometry
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hB : B.IsRankRegular)
    (hBwidth : B.radius ≤ 2) (hBrank : 1 ≤ B.rank)
    {W Q E M p H J T R delta : ℝ} {scale : ℝ≥0}
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hM : 0 ≤ M) (hMcap : M ≤ Real.exp p) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hJ : 0 ≤ J) (hT : 0 ≤ T) (hR : 0 ≤ R) (hdelta : 0 < delta)
    (hBwide : Real.exp (-R) ≤ B.radius) (hscale : Real.exp (-T) ≤ (scale : ℝ)) :
    let c := localMomentGain delta
    let kappa := outerMatchingScale B.rank W (Real.exp (-E)) scale
    let tau := coordinatedMatchingScale B.rank M delta c kappa
    let D := matchingWidthLoss B.rank p (outerMatchingScaleLoss B.rank Q E T) delta c
    let w := B.radius * Real.exp (-refinementMatchingWidthLoss B.rank p H Q E J T delta)
    0 ≤ R + D ∧ ∃ L S : CyclicBohr.Set N,
      L.frequencies = B.frequencies ∧ S.frequencies = L.frequencies ∧
      L.IsRankRegular ∧ S.IsRankRegular ∧ 0 < L.radius ∧ 0 < S.radius ∧
      S.radius ≤ L.radius ∧ S.radius ≤ 1 ∧ 1 ≤ S.rank ∧
      Peeling.admissibleBohrShape B scale (unbalancedRankExtra c p H) w L ∧
      S.carrier ⊆ (B.ndilate scale).carrier ∧
      S.rank + unbalancedRankExtra c p H ≤ B.rank + unbalancedRankExtra c p H ∧
      w ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H Q J) ∧
      Real.exp (-(R + D)) ≤ S.radius ∧
      S.carrier ⊆ (L.ndilate tau).carrier ∧
      S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M delta)).carrier ∧
      tau + tau ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) ∧
      M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((tau + tau : ℝ≥0) : ℝ)) ≤ c / 32 ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |bilinearIntegral B.carrier B.carrier a f g -
          parentTruncatedIntegral B.carrier B.carrier L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  intro c kappa tau D w
  have hc : 0 < c := localMomentGain_pos delta
  have hc1 : c ≤ 1 := (localMomentGain_le_half delta).trans (by norm_num)
  have hp0 : 0 ≤ p := by linarith
  have hK := outerMatchingScaleLoss_nonneg B.rank hQ hE hT
  have hD : 0 ≤ D := matchingWidthLoss_nonneg B.rank hp0 hK hdelta hc hc1
  refine ⟨add_nonneg hR hD, ?_⟩
  obtain ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos,
      hLwidth, hSwidth, hLlower, hSlower, hLB, hSL, hmoment, hsmall, herror, hcompare⟩ :=
    exists_parent_controlled_matching B hBpos hB hW hWcap hQ hE hM hMcap hp0 hT
      hdelta hc hc1 hscale
  have hLrank : L.rank = B.rank := congrArg Finset.card hLfreq
  have hSrank : S.rank = B.rank := congrArg Finset.card (hSfreq.trans hLfreq)
  have hSLbase : S.carrier ⊆ L.carrier := by
    apply CyclicBohr.Set.carrier_mono
    · rw [hSfreq]
    · exact hSwidth
  have hU : 0 ≤ unbalancedReturnWidthLoss B.rank c p H Q J := by
    have h := unbalancedWidthLoss_nonneg B.rank hc hc1 hp0 hH
    unfold unbalancedReturnWidthLoss
    positivity
  have hDlarge : outerMatchingScaleLoss B.rank Q E T + 6 ≤ D := by
    have hEd := (localMomentErrorBudget_spec hdelta).1
    have hEc := (unbalancedErrorBudget_spec hc hc1).1
    have hrank : (0 : ℝ) ≤ B.rank := Nat.cast_nonneg B.rank
    change _ ≤ matchingWidthLoss B.rank p (outerMatchingScaleLoss B.rank Q E T) delta c
    unfold matchingWidthLoss coordinatedMatchingScaleLoss
    linarith
  have hLminimum : w ≤ L.radius := by
    apply le_trans _ hLlower
    apply mul_le_mul_of_nonneg_left _ B.radius_nonneg
    apply Real.exp_le_exp.mpr
    change -(D + unbalancedReturnWidthLoss B.rank c p H Q J) ≤
      -(outerMatchingScaleLoss B.rank Q E T + 6)
    linarith
  have hsuccessorWidth : w ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H Q J) := by
    rw [hSrank]
    calc
      _ = (B.radius * Real.exp (-D)) * Real.exp (-unbalancedReturnWidthLoss B.rank c p H Q J) := by
        change B.radius * Real.exp (-(D + unbalancedReturnWidthLoss B.rank c p H Q J)) = _
        rw [neg_add, Real.exp_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hSlower (Real.exp_nonneg _)
  have hSwide : Real.exp (-(R + D)) ≤ S.radius := by
    calc
      _ = Real.exp (-R) * Real.exp (-D) := by rw [neg_add, Real.exp_add]
      _ ≤ B.radius * Real.exp (-D) := mul_le_mul_of_nonneg_right hBwide (Real.exp_nonneg _)
      _ ≤ _ := hSlower
  refine ⟨L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos, hSwidth,
    hSwidth.trans (by linarith), ?_, ⟨hLreg, hLB, ?_, hLminimum⟩,
    hSLbase.trans hLB, ?_, hsuccessorWidth, hSwide, hSL, hmoment, hsmall, herror, hcompare⟩
  · simpa only [hSrank] using hBrank
  · rw [hLrank]
    omega
  · rw [hSrank]

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.LocalConvolution

open CyclicCrootSisask

theorem two_le_unbalancedWidthLoss (rank : ℕ) {c p H : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H) :
    2 ≤ unbalancedWidthLoss rank c p H := by
  have hE := (unbalancedErrorBudget_spec hc hc1).1
  have hK := (almostPeriodicityWidthConstant_pos (show 0 < c / 64 by positivity)).le
  have hlog : 0 ≤ Real.log (2 + (rank : ℝ)) :=
    Real.log_nonneg (by have hrank : (0 : ℝ) ≤ rank := Nat.cast_nonneg rank; linarith)
  have hrest : 0 ≤ (rank : ℝ) + 2 * H * p ^ 2 + unbalancedErrorBudget c +
      (((rank + unbalancedRankExtra c p H : ℕ) : ℝ) + 2 * p + unbalancedErrorBudget c) +
      almostPeriodicityWidthConstant (c / 64) *
        (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + rank)) := by positivity
  unfold unbalancedWidthLoss
  linarith

theorem unbalanced_return_width_le_regular_return {N : ℕ} [NeZero N]
    (S : CyclicBohr.Set N) {c p H W Q E : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E) :
    S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H Q E) ≤
      (CellRefinement.independentReturnScale S.rank W (Real.exp (-E)) : ℝ) * S.radius / 2 := by
  have hscale := CellRefinement.independentReturnScale_exp_lower S.rank hW hWcap hQ hE
  have htwo : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num) h
  have hloss : Real.exp (-unbalancedWidthLoss S.rank c p H) ≤ 1 / 2 :=
    (Real.exp_le_exp.mpr (neg_le_neg (two_le_unbalancedWidthLoss S.rank hc hc1 hp hH))).trans htwo
  have hS := S.radius_nonneg
  calc
    _ = Real.exp (-((S.rank : ℝ) + Q + E + 1602)) * S.radius *
        Real.exp (-unbalancedWidthLoss S.rank c p H) := by
      unfold unbalancedReturnWidthLoss
      rw [neg_add, Real.exp_add]
      ring
    _ ≤ (CellRefinement.independentReturnScale S.rank W (Real.exp (-E)) : ℝ) * S.radius * (1 / 2) := by
      gcongr
    _ = _ := by ring

end Erdos3.LocalConvolution

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem small_ratio_quarter_potential_le_either {a b u v c₀ K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hau : a ≤ K * u) (hbv : b ≤ K * v)
    (hsmall : a ≤ c₀ * u ∨ b ≤ c₀ * v)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2) :
    (a * b) ^ (1 / 4 : ℝ) ≤ (u * v) ^ (1 / 4 : ℝ) / 2 := by
  rcases hsmall with hsmall | hsmall
  · exact small_ratio_quarter_potential_le ha hb hu hv hc₀ hK hsmall hbv hfactor
  · simpa only [mul_comm] using
      small_ratio_quarter_potential_le hb ha hv hu hc₀ hK hsmall hau hfactor

variable {G : Type*} [AddCommGroup G]

noncomputable def smallRatioCenterPotential (L : Finset G) (f g : G → ℝ)
    (u v c₀ : ℝ) (x y : G) : ℝ := by
  classical
  exact if cellAverage L f x < c₀ * u ∨ cellAverage L g y < c₀ * v then
    (cellAverage L f x * cellAverage L g y) ^ (1 / 4 : ℝ) else 0

theorem smallRatioCenterPotential_le (L : Finset G) (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {u v c₀ K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K)
    (hcapf : ∀ x, cellAverage L f x ≤ K * u)
    (hcapg : ∀ y, cellAverage L g y ≤ K * v)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2) (x y : G) :
    smallRatioCenterPotential L f g u v c₀ x y ≤ (u * v) ^ (1 / 4 : ℝ) / 2 := by
  classical
  unfold smallRatioCenterPotential
  split_ifs with hsmall
  · apply small_ratio_quarter_potential_le_either
      (cellAverage_nonneg L f hf x) (cellAverage_nonneg L g hg y)
      hu hv hc₀ hK (hcapf x) (hcapg y) _ hfactor
    exact hsmall.imp le_of_lt le_of_lt
  · positivity

theorem expect_smallRatioCenterPotential_le (B L : Finset G) (hB : B.Nonempty)
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {u v c₀ K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K)
    (hcapf : ∀ x, cellAverage L f x ≤ K * u)
    (hcapg : ∀ y, cellAverage L g y ≤ K * v)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2) :
    (𝔼 x ∈ B, 𝔼 y ∈ B, smallRatioCenterPotential L f g u v c₀ x y) ≤
      (u * v) ^ (1 / 4 : ℝ) / 2 := by
  calc
    _ ≤ 𝔼 _x ∈ B, 𝔼 _y ∈ B, (u * v) ^ (1 / 4 : ℝ) / 2 := by
      apply Finset.expect_le_expect
      intro x _
      apply Finset.expect_le_expect
      intro y _
      exact smallRatioCenterPotential_le L f g hf hg hu hv hc₀ hK hcapf hcapg hfactor x y
    _ = _ := by rw [Finset.expect_const hB, Finset.expect_const hB]

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem active_center_integral_le
    (Z : Finset (G × G)) (L S : Finset G) (a f g : G → ℝ) (origin : G)
    (shape : G × G → Finset G) (active : G × G → Bool) {T : ℝ}
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (hchild : ∀ z ∈ Z, active z = true → CellBilinearBound (shape z) a T) :
    (𝔼 z ∈ Z, if active z = true then
      centerChildIntegral L S (fun r => a (origin + r)) f g z (shape z) else 0) ≤
      T * (𝔼 z ∈ Z, if active z = true then centerChildPotential L S f g z (shape z) else 0) := by
  calc
    _ ≤ 𝔼 z ∈ Z, T * (if active z = true then centerChildPotential L S f g z (shape z) else 0) := by
      apply Finset.expect_le_expect
      intro z hz
      by_cases ha : active z = true
      · simpa only [if_pos ha] using
          centerChildIntegral_le_of_cellBilinearBound L S (shape z) a f g origin z (hchild z hz ha) hf hg
      · simp only [if_neg ha, mul_zero, le_refl]
    _ = _ := (Finset.mul_expect _ _ T).symm

theorem parent_bound_of_selected_children
    (Z : Finset (G × G)) (L S : Finset G) (a f g : G → ℝ) (origin : G)
    (shape : G × G → Finset G) (active : G × G → Bool)
    {parent T rho Phi error : ℝ} (hT : 0 ≤ T)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (hchild : ∀ z ∈ Z, active z = true → CellBilinearBound (shape z) a T)
    (hpotential : (𝔼 z ∈ Z, if active z = true then centerChildPotential L S f g z (shape z) else 0) ≤
      rho * Phi)
    (hparent : parent ≤ (𝔼 z ∈ Z, if active z = true then
      centerChildIntegral L S (fun r => a (origin + r)) f g z (shape z) else 0) + error) :
    parent ≤ T * rho * Phi + error := by
  have hsum := active_center_integral_le Z L S a f g origin shape active hf hg hchild
  calc
    _ ≤ T * (𝔼 z ∈ Z, if active z = true then centerChildPotential L S f g z (shape z) else 0) + error :=
      hparent.trans (add_le_add hsum le_rfl)
    _ ≤ T * (rho * Phi) + error := add_le_add (mul_le_mul_of_nonneg_left hpotential hT) le_rfl
    _ = _ := by rw [mul_assoc]

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem mixed_center_contraction {ι : Type*} (Z : Finset ι)
    (small : ι → Prop) [DecidablePred small] (P C : ι → ℝ) {Phi rho : ℝ}
    (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hsmall : (𝔼 z ∈ Z, if small z then P z else 0) ≤ Phi / 2)
    (htotal : (𝔼 z ∈ Z, P z) ≤ Phi)
    (hCsmall : ∀ z ∈ Z, small z → C z ≤ P z)
    (hClarge : ∀ z ∈ Z, ¬ small z → C z ≤ rho * P z) :
    (𝔼 z ∈ Z, C z) ≤ ((1 + rho) / 2) * Phi := by
  let A := 𝔼 z ∈ Z, if small z then P z else 0
  let B := 𝔼 z ∈ Z, if small z then 0 else P z
  have hsplit : A + B = 𝔼 z ∈ Z, P z := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro z _
    split_ifs <;> simp
  have hbound : (𝔼 z ∈ Z, C z) ≤ A + rho * B := by
    calc
      _ ≤ 𝔼 z ∈ Z, ((if small z then P z else 0) + rho * (if small z then 0 else P z)) := by
        apply Finset.expect_le_expect
        intro z hz
        by_cases hs : small z
        · simpa only [if_pos hs, mul_zero, add_zero] using hCsmall z hz hs
        · simpa only [if_neg hs, zero_add] using hClarge z hz hs
      _ = _ := by rw [Finset.expect_add_distrib, ← Finset.mul_expect]
  exact hbound.trans (combine_matched_potential_contractions hrho hrho1 hsmall
    (by simpa only [hsplit] using htotal))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem center_refinement_integral_bound {ι : Type*} (Z : Finset ι) (hZ : Z.Nonempty)
    (active : ι → Prop) [DecidablePred active] (I J P : ι → ℝ)
    {epsilon eta Phi : ℝ} (hepsilon : 0 ≤ epsilon) (heta : 0 ≤ eta)
    (hP : ∀ z ∈ Z, 0 ≤ P z) (hmean : (𝔼 z ∈ Z, P z) ≤ Phi)
    (hterminal : ∀ z ∈ Z, ¬ active z → I z ≤ epsilon * P z)
    (hsurviving : ∀ z ∈ Z, active z → |J z - I z| ≤ eta) :
    (𝔼 z ∈ Z, I z) ≤ (𝔼 z ∈ Z, if active z then J z else 0) + epsilon * Phi + eta := by
  have hpoint : ∀ z ∈ Z, I z ≤ (if active z then J z else 0) + epsilon * P z + eta := by
    intro z hz
    by_cases ha : active z
    · rw [if_pos ha]
      have h := (abs_le.mp (hsurviving z hz ha)).1
      have hn := mul_nonneg hepsilon (hP z hz)
      linarith
    · rw [if_neg ha, zero_add]
      exact (hterminal z hz ha).trans (le_add_of_nonneg_right heta)
  calc
    _ ≤ 𝔼 z ∈ Z, ((if active z then J z else 0) + epsilon * P z + eta) :=
      Finset.expect_le_expect hpoint
    _ = (𝔼 z ∈ Z, if active z then J z else 0) + epsilon * (𝔼 z ∈ Z, P z) + eta := by
      rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
        Finset.expect_const hZ]
    _ ≤ _ := by gcongr

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_center_refinement {ι κ : Type*}
    (Z : Finset ι) (hZ : Z.Nonempty) (small : ι → Prop) [DecidablePred small]
    (Allowed : κ → Prop) (defaultShape : κ) (hdefault : Allowed defaultShape)
    (I P : ι → ℝ) (childIntegral childPotential : ι → κ → ℝ)
    {epsilon eta Phi rho : ℝ} (hepsilon : 0 ≤ epsilon) (heta : 0 ≤ eta)
    (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hP : ∀ z ∈ Z, 0 ≤ P z) (hmean : (𝔼 z ∈ Z, P z) ≤ Phi)
    (hsmallMean : (𝔼 z ∈ Z, if small z then P z else 0) ≤ Phi / 2)
    (hsmall : ∀ z ∈ Z, small z →
      |childIntegral z defaultShape - I z| ≤ eta ∧ childPotential z defaultShape ≤ P z)
    (hlarge : ∀ z ∈ Z, ¬ small z →
      I z ≤ epsilon * P z ∨ ∃ c, Allowed c ∧
        |childIntegral z c - I z| ≤ eta ∧ childPotential z c ≤ rho * P z) :
    ∃ shape : ι → κ, ∃ active : ι → Bool,
      (∀ z ∈ Z, Allowed (shape z)) ∧
      (∀ z ∈ Z, ¬ active z = true → I z ≤ epsilon * P z) ∧
      (∀ z ∈ Z, active z = true → |childIntegral z (shape z) - I z| ≤ eta) ∧
      (𝔼 z ∈ Z, if active z = true then childPotential z (shape z) else 0) ≤
        ((1 + rho) / 2) * Phi ∧
      (𝔼 z ∈ Z, I z) ≤
        (𝔼 z ∈ Z, if active z = true then childIntegral z (shape z) else 0) + epsilon * Phi + eta := by
  classical
  let Good (z : ι) (d : Bool × κ) : Prop :=
    Allowed d.2 ∧
      (d.1 = true → |childIntegral z d.2 - I z| ≤ eta) ∧
      (¬ d.1 = true → I z ≤ epsilon * P z) ∧
      (small z → (if d.1 = true then childPotential z d.2 else 0) ≤ P z) ∧
      (¬ small z → (if d.1 = true then childPotential z d.2 else 0) ≤ rho * P z)
  have hexists : ∀ z ∈ Z, ∃ d : Bool × κ, Good z d := by
    intro z hz
    by_cases hs : small z
    · obtain ⟨herr, hpot⟩ := hsmall z hz hs
      refine ⟨(true, defaultShape), hdefault, ?_, ?_, ?_, ?_⟩
      · intro _; exact herr
      · simp
      · intro _; simpa only [ite_true] using hpot
      · intro hn; exact False.elim (hn hs)
    · rcases hlarge z hz hs with hflat | ⟨c, hc, herr, hpot⟩
      · refine ⟨(false, defaultShape), hdefault, ?_, ?_, ?_, ?_⟩
        · simp
        · intro _; exact hflat
        · intro ht; exact False.elim (hs ht)
        · intro _
          simpa only [Bool.false_eq_true, ite_false] using mul_nonneg hrho (hP z hz)
      · refine ⟨(true, c), hc, ?_, ?_, ?_, ?_⟩
        · intro _; exact herr
        · simp
        · intro ht; exact False.elim (hs ht)
        · intro _; simpa only [ite_true] using hpot
  let selected (z : ι) : Bool × κ :=
    if hz : z ∈ Z then Classical.choose (hexists z hz) else (false, defaultShape)
  have hselected (z : ι) (hz : z ∈ Z) : Good z (selected z) := by
    dsimp only [selected]
    rw [dif_pos hz]
    exact Classical.choose_spec (hexists z hz)
  let shape := fun z => (selected z).2
  let active := fun z => (selected z).1
  refine ⟨shape, active, (fun z hz => (hselected z hz).1),
    (fun z hz => (hselected z hz).2.2.1), (fun z hz => (hselected z hz).2.1), ?_, ?_⟩
  · exact mixed_center_contraction Z small P
      (fun z => if active z = true then childPotential z (shape z) else 0)
      hrho hrho1 hsmallMean hmean
      (fun z hz => (hselected z hz).2.2.2.1)
      (fun z hz => (hselected z hz).2.2.2.2)
  · exact center_refinement_integral_bound Z hZ (fun z => active z = true) I
      (fun z => childIntegral z (shape z)) P hepsilon heta hP hmean
      (fun z hz => (hselected z hz).2.2.1)
      (fun z hz => (hselected z hz).2.1)

end Erdos3

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_admissible_independent_return_shape
    (B L S : CyclicBohr.Set N) (hL : L.IsRankRegular) (hS : S.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hfreq : S.frequencies = L.frequencies) (hwidth : S.radius ≤ L.radius)
    {scale : ℝ≥0} {extra : ℕ} {minimumWidth c p H W Q E : ℝ}
    (hSB : S.carrier ⊆ (B.ndilate scale).carrier) (hrank : S.rank ≤ B.rank + extra)
    (hminimum : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H Q E))
    (hc : 0 < c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape B scale extra minimumWidth C ∧
      C.frequencies = S.frequencies ∧ 0 < C.radius ∧ C.radius ≤ 1 ∧
      C.carrier ⊆ (S.ndilate (independentReturnScale S.rank W (Real.exp (-E)))).carrier ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
            bilinearIntegral (C.carrier.image (fun t => z.1 + t))
              (C.carrier.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
          matchedIntegral L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  let zeta := independentReturnScale S.rank W (Real.exp (-E))
  obtain ⟨hzeta, hzeta1, _, _⟩ := independentReturnScale_spec S.rank hW (Real.exp_pos (-E))
  obtain ⟨C, hCfreq, hCreg, hClo, hChi, hCS, _⟩ :=
    S.exists_controlled_regular_subdilate hSpos zeta hzeta hzeta1
  have hzetaR : (0 : ℝ) < zeta := by exact_mod_cast hzeta
  have hzeta1R : (zeta : ℝ) ≤ 1 := by exact_mod_cast hzeta1
  have hCpos : 0 < C.radius := (show 0 < (zeta : ℝ) * S.radius / 2 by positivity).trans_le hClo
  have hCwidth : C.radius ≤ 1 := hChi.trans (by nlinarith [S.radius_nonneg])
  have hCSbase : C.carrier ⊆ S.carrier := by
    have h := hCS.trans (CyclicBohr.Set.carrier_ndilate_mono (B := S) hzeta1)
    simpa only [CyclicBohr.Set.ndilate_one] using h
  have hCrank : C.rank = S.rank := congrArg Finset.card hCfreq
  have hCminimum : minimumWidth ≤ C.radius :=
    hminimum.trans ((unbalanced_return_width_le_regular_return S hc hc1 hp hH hW hWcap hQ hE).trans hClo)
  refine ⟨C, ⟨hCreg, hCSbase.trans hSB, by simpa only [hCrank] using hrank, hCminimum⟩,
    hCfreq, hCpos, hCwidth, hCS, ?_⟩
  intro a f g ha hf hg
  exact bohr_matched_independent_at_return_scale L S hL hS hfreq hwidth C.carrier
    C.carrier_nonempty a f g hW (Real.exp_pos (-E)) hCS ha hf hg

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

theorem exists_refinement_moment_orders {D : ℝ} (hD : 0 ≤ D) :
    ∃ C H : ℝ, 1 ≤ C ∧ 0 ≤ H ∧ ∀ p : ℝ, 1 ≤ p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ C * p ∧
        (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2 ∧
        ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor (flatComparisonDelta epsilon) * m →
          ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
          (1 + (localMomentGain (flatComparisonDelta epsilon)) / 4) ^ (2 * m') ≤ ((localMomentGain (flatComparisonDelta epsilon)) / 64) / 2 * (1 + (localMomentGain (flatComparisonDelta epsilon)) / 2) ^ (2 * m') := by
  exact exists_joint_moment_orders (by norm_num) (by norm_num) (by linarith)
    (localMomentGain_pos (flatComparisonDelta epsilon)) (localMomentExponentFactor (flatComparisonDelta epsilon)) (localMomentExponentFactor_pos (flatComparisonDelta epsilon))

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

theorem unbalanced_factor_bounds {c M : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    3 / 4 ≤ 1 - c / (128 * (1 + Real.sqrt M) ^ 2) ∧
      1 - c / (128 * (1 + Real.sqrt M) ^ 2) < 1 := by
  have h := quarter_contraction_factor_bounds (M := M)
    (show 0 < c / 32 by positivity) (show c / 32 ≤ 1 by linarith)
  have heq : c / 32 / (4 * (1 + Real.sqrt M) ^ 2) = c / (128 * (1 + Real.sqrt M) ^ 2) := by
    rw [div_div]
    congr 1
    ring
  simpa only [heq] using h

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

theorem admissible_child_bound_of_bounded_shapes
    (B₀ : CyclicBohr.Set N) {scale : ℝ≥0} {extra : ℕ} {minimumWidth T : ℝ}
    {a : ZMod N → ℝ} (hminimumWidth : 0 < minimumWidth)
    (hminimumWidth1 : minimumWidth ≤ 1) (hrank : 1 ≤ B₀.rank + extra)
    (hbounded : ∀ C : CyclicBohr.Set N, C.IsRankRegular → 0 < C.radius →
      1 ≤ C.rank → C.rank ≤ B₀.rank + extra → minimumWidth ≤ C.radius → C.radius ≤ 2 →
      CellBilinearBound C.carrier a T) :
    ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      CellBilinearBound C.carrier a T := by
  intro C hC
  obtain ⟨hCreg, _, hCrank, hCwidth⟩ := hC
  obtain ⟨C', hcarrier, hreg, hpos, hrank1, hrankMax, hwidthMin, hwidthMax⟩ :=
    CyclicBohr.Set.exists_bounded_presentation C hCreg (hminimumWidth.trans_le hCwidth)
      hrank hCrank hminimumWidth1 hCwidth
  rw [← hcarrier]
  exact hbounded C' hreg hpos hrank1 hrankMax hwidthMin hwidthMax

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution

theorem fixed_refinement_thresholds :
    2 ≤ (1 / 4 : ℝ) * (16 : ℝ) ^ (3 / 4 : ℝ) ∧
      ((1 / 256 : ℝ) * 16) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
  have hK := Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 4 (3 / 4 : ℝ)
  have hc := Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) 4 (1 / 4 : ℝ)
  norm_num at hK hc ⊢

noncomputable def refinementContraction (epsilon : ℝ) : ℝ :=
  1 - localMomentGain (flatComparisonDelta epsilon) / 1081600

theorem refinementContraction_eq (epsilon : ℝ) :
    refinementContraction epsilon =
      (1 + (1 - localMomentGain (flatComparisonDelta epsilon) /
        (128 * (1 + Real.sqrt ((16 : ℝ) / (1 / 256))) ^ 2))) / 2 := by
  norm_num [refinementContraction]
  ring

theorem refinementContraction_bounds (epsilon : ℝ) :
    0 ≤ refinementContraction epsilon ∧ refinementContraction epsilon < 1 := by
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hc1 := localMomentGain_le_half (flatComparisonDelta epsilon)
  unfold refinementContraction
  constructor <;> linarith

theorem refinement_cap_cutoff {p : ℝ} (hp : 512 ≤ p) :
    1 ≤ Real.exp p * ((1 / 256 : ℝ) * Real.exp (-p / 2)) := by
  have h : 256 ≤ Real.exp (p / 2) := by
    linarith [Real.add_one_le_exp (p / 2)]
  calc
    1 ≤ Real.exp (p / 2) / 256 := by linarith
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf

theorem refinement_tiny_cutoff {p W : ℝ} (hW : W ≤ Real.exp (p / 8)) :
    W * (Real.exp (-p / 2)) ^ (3 / 4 : ℝ) ≤ Real.exp (-((1 / 4 : ℝ) * p)) := by
  calc
    _ ≤ Real.exp (p / 8) * (Real.exp (-p / 2)) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg (Real.exp_nonneg _) _)
    _ = _ := by
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring

theorem refinement_return_error {p : ℝ} (hp : 0 ≤ p) :
    (Real.exp (-(2 * p)) + Real.exp (-(2 * p))) / (Real.exp (-p / 2)) ^ 2 ≤
      2 * Real.exp (-p / 4) := by
  have heq : (Real.exp (-(2 * p)) + Real.exp (-(2 * p))) / (Real.exp (-p / 2)) ^ 2 =
      2 * Real.exp (-p) := by
    rw [← Real.exp_nat_mul]
    rw [show Real.exp (-(2 * p)) + Real.exp (-(2 * p)) = 2 * Real.exp (-(2 * p)) by ring]
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    norm_num
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem refinement_peeling_error {p loss : ℝ} (hp : 0 ≤ p)
    (hloss : loss ≤ Real.exp (-(3 * p))) :
    2 * loss / (16 * (Real.exp (-p / 2)) ^ 3) ≤ Real.exp (-p / 4) := by
  calc
    _ ≤ 2 * Real.exp (-(3 * p)) / (16 * (Real.exp (-p / 2)) ^ 3) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hloss (by norm_num))
        (by positivity)
    _ = Real.exp (-(3 * p / 2)) / 8 := by
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show 2 * Real.exp (-(3 * p)) / (16 * Real.exp (3 * (-p / 2))) =
        (Real.exp (-(3 * p)) / Real.exp (3 * (-p / 2))) / 8 by ring]
      rw [← Real.exp_sub]
      congr 2
      ring
    _ ≤ Real.exp (-(3 * p / 2)) := by nlinarith [Real.exp_pos (-(3 * p / 2))]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem refinement_total_error {p loss : ℝ} (hp : 0 ≤ p)
    (hloss : loss ≤ Real.exp (-(3 * p))) :
    Real.exp (-((1 / 4 : ℝ) * p)) +
      (Real.exp (-(2 * p)) + Real.exp (-(2 * p))) / (Real.exp (-p / 2)) ^ 2 +
      2 * loss / (16 * (Real.exp (-p / 2)) ^ 3) ≤ 4 * Real.exp (-p / 4) := by
  have hreturn := refinement_return_error hp
  have hpeeling := refinement_peeling_error hp hloss
  rw [show -((1 / 4 : ℝ) * p) = -p / 4 by ring]
  linarith

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

theorem refinement_enlargement_bounds {p : ℝ} (hp : 0 ≤ p) {A : ℕ} (hA : 512 ≤ A) :
    512 ≤ (A : ℝ) * (p + 1) ∧ p ≤ (A : ℝ) * (p + 1) ∧
      (A : ℝ) ≤ (A : ℝ) * (p + 1) := by
  have hAR : (512 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAR (by linarith : 0 ≤ p + 1)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem refinement_enlargement_amplitude {p : ℝ} (hp : 0 ≤ p) {A : ℕ} (hA : 40 ≤ A) :
    2 * Real.exp p ≤ Real.exp (((A : ℝ) * (p + 1)) / 8) := by
  have hAR : (40 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAR (by linarith : 0 ≤ p + 1)
  calc
    _ ≤ Real.exp 1 * Real.exp p := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (1 + p) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem refinement_enlargement_error {p : ℝ} (hp : 0 ≤ p) {A : ℕ} (hA : 40 ≤ A) :
    2 * Real.exp (-((A : ℝ) * (p + 1)) / 8) ≤ Real.exp (-4 * p) := by
  have hAR : (40 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAR (by linarith : 0 ≤ p + 1)
  calc
    _ ≤ Real.exp 1 * Real.exp (-((A : ℝ) * (p + 1)) / 8) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (1 + -((A : ℝ) * (p + 1)) / 8) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem signed_comparison_amplitude {a b p epsilon : ℝ}
    (ha : 0 ≤ a ∧ a ≤ Real.exp p) (hb : 0 ≤ b ∧ b ≤ Real.exp p)
    (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) :
    |a - (1 + epsilon) * b| ≤ 2 * Real.exp p := by
  have hlo := mul_nonneg (show 0 ≤ 1 + epsilon by linarith) hb.1
  have hhi := mul_le_mul_of_nonneg_right (show 1 + epsilon ≤ 2 by linarith) hb.1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith [Real.exp_pos p]⟩

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped NNReal

noncomputable def refinementScaleLoss (rank : ℕ) (p : ℝ) : ℝ :=
  (rank : ℝ) + p / 8 + 3 * p + 1600

noncomputable def refinementMatchingLoss (rank : ℕ) (p epsilon : ℝ) : ℝ :=
  5 * rank + (25 / 2 : ℝ) * p + localMomentErrorBudget (flatComparisonDelta epsilon) +
    unbalancedErrorBudget (localMomentGain (flatComparisonDelta epsilon)) + 8020

noncomputable def refinementRoundLoss (rank : ℕ) (p H epsilon : ℝ) : ℝ :=
  refinementMatchingLoss rank p epsilon +
    unbalancedReturnWidthLoss rank (localMomentGain (flatComparisonDelta epsilon)) p H (p / 8) (2 * p)

noncomputable def refinementComparisonBudget (rank : ℕ) (p R epsilon : ℝ) : ℝ :=
  max (2 * rank + p + ((1 / 4 : ℝ) + 2) * p +
      (R + refinementMatchingLoss rank p epsilon) + 1612)
    (((1 / 4 : ℝ) + 2) * p + 2 +
      rank * (R + refinementMatchingLoss rank p epsilon + 10))

theorem refinementMatchingLoss_eq (rank : ℕ) (p epsilon : ℝ) :
    matchingWidthLoss rank p (outerMatchingScaleLoss rank (p / 8) (2 * p)
      (refinementScaleLoss rank p)) (flatComparisonDelta epsilon)
        (localMomentGain (flatComparisonDelta epsilon)) = refinementMatchingLoss rank p epsilon := by
  rw [matchingWidthLoss_outer]
  unfold refinementScaleLoss refinementMatchingLoss
  ring

theorem refinementRoundLoss_eq (rank : ℕ) (p H epsilon : ℝ) :
    refinementMatchingWidthLoss rank p H (p / 8) (2 * p) (2 * p)
      (refinementScaleLoss rank p) (flatComparisonDelta epsilon) =
        refinementRoundLoss rank p H epsilon := by
  unfold refinementMatchingWidthLoss refinementRoundLoss
  rw [refinementMatchingLoss_eq]

theorem refinementMatchingLoss_nonneg (rank : ℕ) {p epsilon : ℝ}
    (hp : 0 ≤ p) (hepsilon : 0 < epsilon) : 0 ≤ refinementMatchingLoss rank p epsilon := by
  have hdelta := (flatComparisonDelta_spec hepsilon).1
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hc1 := (localMomentGain_le_half (flatComparisonDelta epsilon)).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hEd := (localMomentErrorBudget_spec hdelta).1
  have hEc := (unbalancedErrorBudget_spec hc hc1).1
  unfold refinementMatchingLoss
  positivity

theorem two_le_refinementRoundLoss (rank : ℕ) {p H epsilon : ℝ}
    (hp : 0 ≤ p) (hH : 0 ≤ H) (hepsilon : 0 < epsilon) :
    2 ≤ refinementRoundLoss rank p H epsilon := by
  have hm := refinementMatchingLoss_nonneg rank hp hepsilon
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hc1 := (localMomentGain_le_half (flatComparisonDelta epsilon)).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hu := unbalancedWidthLoss_nonneg rank hc hc1 hp hH
  have hrank : (0 : ℝ) ≤ rank := Nat.cast_nonneg rank
  unfold refinementRoundLoss unbalancedReturnWidthLoss
  linarith

theorem refinementMatchingLoss_mono_rank {r d : ℕ} (hrd : r ≤ d) (p epsilon : ℝ) :
    refinementMatchingLoss r p epsilon ≤ refinementMatchingLoss d p epsilon := by
  have hrdR : (r : ℝ) ≤ d := by exact_mod_cast hrd
  unfold refinementMatchingLoss
  linarith

theorem refinementRoundLoss_mono_rank {r d : ℕ} (hrd : r ≤ d) (p H epsilon : ℝ) :
    refinementRoundLoss r p H epsilon ≤ refinementRoundLoss d p H epsilon := by
  have hrdR : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hm := refinementMatchingLoss_mono_rank hrd p epsilon
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hK := CyclicCrootSisask.almostPeriodicityWidthConstant_pos (show 0 <
    localMomentGain (flatComparisonDelta epsilon) / 64 by positivity)
  have hlog : Real.log (2 + (r : ℝ)) ≤ Real.log (2 + (d : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog hK.le
  unfold refinementRoundLoss unbalancedReturnWidthLoss unbalancedWidthLoss
  push_cast
  nlinarith

theorem fixed_refinement_scale_spec (rank : ℕ) {p W : ℝ} (hp : 0 ≤ p)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp (p / 8)) :
    let scale := localizedAverageScale rank W (Real.exp (-(3 * p)))
    0 < scale ∧ scale ≤ 1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      W * (400 * (max rank 1 : ℕ) * (scale : ℝ)) ≤ Real.exp (-(3 * p)) ∧
      Real.exp (-refinementScaleLoss rank p) ≤ (scale : ℝ) := by
  intro scale
  obtain ⟨hs, hlim, herr⟩ := localizedAverageScale_spec rank hW (Real.exp_pos (-(3 * p)))
  refine ⟨hs, hlim, herr, ?_⟩
  exact localizedAverageScale_exp_lower_of_error rank hW hWcap (by positivity) (by positivity)
    (by nlinarith [Real.exp_pos (-(3 * p))])

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution

theorem refinementComparisonBudget_mono {r d : ℕ} {p R R' epsilon : ℝ}
    (hrd : r ≤ d) (hp : 0 ≤ p) (hR : 0 ≤ R) (hRR' : R ≤ R')
    (hepsilon : 0 < epsilon) :
    refinementComparisonBudget r p R epsilon ≤ refinementComparisonBudget d p R' epsilon := by
  have hr : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hm := refinementMatchingLoss_mono_rank hrd p epsilon
  have hm0 := refinementMatchingLoss_nonneg r hp hepsilon
  have hi : R + refinementMatchingLoss r p epsilon + 10 ≤
      R' + refinementMatchingLoss d p epsilon + 10 := by linarith
  have hprod := mul_le_mul hr hi (by positivity : 0 ≤ R + refinementMatchingLoss r p epsilon + 10)
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  unfold refinementComparisonBudget
  apply max_le_max <;> linarith

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution

theorem refinement_error_small {p gap : ℝ} (hgap : 0 < gap) (hp : 32 / gap ≤ p) :
    4 * Real.exp (-p / 4) ≤ gap * Real.exp (-p / 8) := by
  have hp' : 32 ≤ p * gap := (div_le_iff₀ hgap).mp hp
  have hscaled := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p / 8)) hgap.le
  have hfour : 4 ≤ gap * Real.exp (p / 8) := by nlinarith
  calc
    _ ≤ (gap * Real.exp (p / 8)) * Real.exp (-p / 4) :=
      mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution Polynomial

noncomputable def refinementRankPolynomial (C : ℕ) : Polynomial ℕ :=
  Polynomial.C C * (1 + (3 * Polynomial.C C + 1) * X ^ 2) ^ 4 + 1

noncomputable def refinementDepthPolynomial (C : ℕ) : Polynomial ℕ := Polynomial.C C * X + 1

noncomputable def refinementFinalRankPolynomial (C : ℕ) : Polynomial ℕ :=
  1 + refinementDepthPolynomial C * refinementRankPolynomial C

noncomputable def refinementMatchPolynomial (C : ℕ) : Polynomial ℕ :=
  5 * refinementFinalRankPolynomial C + 13 * X + 2 * Polynomial.C C + 8020

noncomputable def refinementUnbalancedPolynomial (C : ℕ) : Polynomial ℕ :=
  2 * refinementFinalRankPolynomial C +
    Polynomial.C C * (1 + (3 * Polynomial.C C + 1) * X ^ 2) ^ 4 +
    2 * Polynomial.C C * X ^ 2 + 2 * X + 2 * Polynomial.C C + 3209 +
    Polynomial.C C * (3 + (3 * Polynomial.C C + 1) * X ^ 2 + refinementFinalRankPolynomial C)

noncomputable def refinementRoundPolynomial (C : ℕ) : Polynomial ℕ :=
  refinementMatchPolynomial C + refinementFinalRankPolynomial C + 3 * X + 1602 +
    refinementUnbalancedPolynomial C

noncomputable def refinementWidthPolynomial (C : ℕ) : Polynomial ℕ :=
  refinementDepthPolynomial C * refinementRoundPolynomial C

noncomputable def refinementCostPolynomial (C : ℕ) : Polynomial ℕ :=
  (2 * refinementFinalRankPolynomial C + 4 * X + refinementWidthPolynomial C +
    refinementMatchPolynomial C + 1612) +
  (3 * X + 2 + refinementFinalRankPolynomial C *
    (refinementWidthPolynomial C + refinementMatchPolynomial C + 10))

theorem refinementRankPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      (C : ℝ) * (1 + (3 * (C : ℝ) + 1) * p ^ 2) ^ 4 + 1 := by
  simp [refinementRankPolynomial, Polynomial.eval₂_pow]

theorem refinementDepthPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementDepthPolynomial C).eval₂ (Nat.castRingHom ℝ) p = (C : ℝ) * p + 1 := by
  simp [refinementDepthPolynomial]

theorem refinementFinalRankPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      1 + (refinementDepthPolynomial C).eval₂ (Nat.castRingHom ℝ) p *
        (refinementRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p := by
  simp [refinementFinalRankPolynomial]

theorem refinementMatchPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementMatchPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      5 * (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
        13 * p + 2 * (C : ℝ) + 8020 := by
  simp [refinementMatchPolynomial]

theorem refinementUnbalancedPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementUnbalancedPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      2 * (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
        (C : ℝ) * (1 + (3 * (C : ℝ) + 1) * p ^ 2) ^ 4 +
        2 * (C : ℝ) * p ^ 2 + 2 * p + 2 * (C : ℝ) + 3209 +
        (C : ℝ) * (3 + (3 * (C : ℝ) + 1) * p ^ 2 +
          (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p) := by
  simp [refinementUnbalancedPolynomial, Polynomial.eval₂_pow]

theorem refinementRoundPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementRoundPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      (refinementMatchPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
        (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p + 3 * p + 1602 +
          (refinementUnbalancedPolynomial C).eval₂ (Nat.castRingHom ℝ) p := by
  simp [refinementRoundPolynomial]

theorem refinementWidthPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementWidthPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      (refinementDepthPolynomial C).eval₂ (Nat.castRingHom ℝ) p *
        (refinementRoundPolynomial C).eval₂ (Nat.castRingHom ℝ) p := by
  simp [refinementWidthPolynomial]

theorem refinementCostPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementCostPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      (2 * (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p + 4 * p +
        (refinementWidthPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
          (refinementMatchPolynomial C).eval₂ (Nat.castRingHom ℝ) p + 1612) +
      (3 * p + 2 + (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p *
        ((refinementWidthPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
          (refinementMatchPolynomial C).eval₂ (Nat.castRingHom ℝ) p + 10)) := by
  simp [refinementCostPolynomial]

theorem refinement_cost_le_polynomial {epsilon H p : ℝ} (hepsilon : 0 < epsilon)
    (hH : 0 ≤ H) (hp : 0 ≤ p) (C : ℕ)
    (hHC : H ≤ C)
    (hKC : CyclicCrootSisask.almostPeriodicityWidthConstant
      (localMomentGain (flatComparisonDelta epsilon) / 64) ≤ C)
    (hDC : localMomentErrorBudget (flatComparisonDelta epsilon) ≤ C)
    (hEC : unbalancedErrorBudget (localMomentGain (flatComparisonDelta epsilon)) ≤ C)
    (hgapC : 1 / (1 - refinementContraction epsilon) ≤ C) :
    let n := ⌈(p / 4) / (1 - refinementContraction epsilon)⌉₊
    let d := 1 + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H
    refinementComparisonBudget d p (n * refinementRoundLoss d p H epsilon) epsilon ≤
      (refinementCostPolynomial C).eval₂ (Nat.castRingHom ℝ) p := by
  intro n d
  let ev := fun Q : Polynomial ℕ => Q.eval₂ (Nat.castRingHom ℝ) p
  have hev (Q : Polynomial ℕ) : 0 ≤ ev Q := natPolynomial_eval_nonneg Q hp
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hgap : 0 < 1 - refinementContraction epsilon := by
    linarith [(refinementContraction_bounds epsilon).2]
  have hK : 0 ≤ CyclicCrootSisask.almostPeriodicityWidthConstant
      (localMomentGain (flatComparisonDelta epsilon) / 64) :=
    (CyclicCrootSisask.almostPeriodicityWidthConstant_pos (by positivity)).le
  have haeq : ev (refinementRankPolynomial C) =
      (C : ℝ) * (1 + (3 * (C : ℝ) + 1) * p ^ 2) ^ 4 + 1 := by
    exact refinementRankPolynomial_eval C p
  have hneq : ev (refinementDepthPolynomial C) = (C : ℝ) * p + 1 := by
    exact refinementDepthPolynomial_eval C p
  have hdeq : ev (refinementFinalRankPolynomial C) =
      1 + ev (refinementDepthPolynomial C) * ev (refinementRankPolynomial C) := by
    exact refinementFinalRankPolynomial_eval C p
  have hmeq : ev (refinementMatchPolynomial C) =
      5 * ev (refinementFinalRankPolynomial C) + 13 * p + 2 * (C : ℝ) + 8020 := by
    exact refinementMatchPolynomial_eval C p
  have hueq : ev (refinementUnbalancedPolynomial C) =
      2 * ev (refinementFinalRankPolynomial C) +
        (C : ℝ) * (1 + (3 * (C : ℝ) + 1) * p ^ 2) ^ 4 +
        2 * (C : ℝ) * p ^ 2 + 2 * p + 2 * (C : ℝ) + 3209 +
        (C : ℝ) * (3 + (3 * (C : ℝ) + 1) * p ^ 2 + ev (refinementFinalRankPolynomial C)) := by
    exact refinementUnbalancedPolynomial_eval C p
  have hleq : ev (refinementRoundPolynomial C) =
      ev (refinementMatchPolynomial C) + ev (refinementFinalRankPolynomial C) +
        3 * p + 1602 + ev (refinementUnbalancedPolynomial C) := by
    exact refinementRoundPolynomial_eval C p
  have hreq : ev (refinementWidthPolynomial C) =
      ev (refinementDepthPolynomial C) * ev (refinementRoundPolynomial C) := by
    exact refinementWidthPolynomial_eval C p
  have hqeq : ev (refinementCostPolynomial C) =
      (2 * ev (refinementFinalRankPolynomial C) + 4 * p + ev (refinementWidthPolynomial C) +
        ev (refinementMatchPolynomial C) + 1612) +
      (3 * p + 2 + ev (refinementFinalRankPolynomial C) *
        (ev (refinementWidthPolynomial C) + ev (refinementMatchPolynomial C) + 10)) := by
    exact refinementCostPolynomial_eval C p
  have ha : (unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H : ℝ) ≤
      ev (refinementRankPolynomial C) := by
    apply (unbalancedRankExtra_le (p := p) (H := H) hc).trans
    rw [haeq]
    gcongr
  have hn : (n : ℝ) ≤ ev (refinementDepthPolynomial C) := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ (p / 4) / (1 - refinementContraction epsilon)
      by positivity)).le
    have hmul := mul_le_mul_of_nonneg_right hgapC hp
    have hscale : (p / 4) / (1 - refinementContraction epsilon) ≤ (C : ℝ) * p := by
      rw [show (p / 4) / (1 - refinementContraction epsilon) =
        (1 / (1 - refinementContraction epsilon) * p) / 4 by ring]
      have hprod : 0 ≤ 1 / (1 - refinementContraction epsilon) * p := by positivity
      linarith
    rw [hneq]
    exact hceil.trans (add_le_add hscale le_rfl)
  have hd : (d : ℝ) ≤ ev (refinementFinalRankPolynomial C) := by
    rw [hdeq]
    change ((1 + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H : ℕ) : ℝ) ≤ _
    push_cast
    exact add_le_add le_rfl (mul_le_mul hn ha (Nat.cast_nonneg _) (hev _))
  have hm : refinementMatchingLoss d p epsilon ≤ ev (refinementMatchPolynomial C) := by
    rw [hmeq]
    unfold refinementMatchingLoss
    linarith only [hd, hDC, hEC, hp]
  have hu : unbalancedWidthLoss d (localMomentGain (flatComparisonDelta epsilon)) p H ≤
      ev (refinementUnbalancedPolynomial C) := by
    apply (unbalancedWidthLoss_le_polynomial d (p := p) (H := H) hc).trans
    rw [hueq]
    gcongr
  have hl : refinementRoundLoss d p H epsilon ≤ ev (refinementRoundPolynomial C) := by
    rw [hleq]
    unfold refinementRoundLoss unbalancedReturnWidthLoss
    linarith only [hm, hd, hu, hp]
  have hl0 : 0 ≤ refinementRoundLoss d p H epsilon :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_refinementRoundLoss d hp hH hepsilon)
  have hr : (n : ℝ) * refinementRoundLoss d p H epsilon ≤ ev (refinementWidthPolynomial C) := by
    rw [hreq]
    exact mul_le_mul hn hl hl0 (hev _)
  have hm0 := refinementMatchingLoss_nonneg d hp hepsilon
  have hD0 := hev (refinementFinalRankPolynomial C)
  have hR0 := hev (refinementWidthPolynomial C)
  have hM0 := hev (refinementMatchPolynomial C)
  have hprod : (d : ℝ) * ((n : ℝ) * refinementRoundLoss d p H epsilon +
      refinementMatchingLoss d p epsilon + 10) ≤ ev (refinementFinalRankPolynomial C) *
        (ev (refinementWidthPolynomial C) + ev (refinementMatchPolynomial C) + 10) := by
    gcongr
  change refinementComparisonBudget d p (n * refinementRoundLoss d p H epsilon) epsilon ≤
    ev (refinementCostPolynomial C)
  rw [hqeq]
  unfold refinementComparisonBudget
  have hprod0 : 0 ≤ ev (refinementFinalRankPolynomial C) *
      (ev (refinementWidthPolynomial C) + ev (refinementMatchPolynomial C) + 10) := by positivity
  apply max_le <;> nlinarith only [hd, hm, hr, hprod, hp, hD0, hR0, hM0, hprod0]

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution

theorem exists_refinement_cost_polynomial {epsilon H : ℝ}
    (hepsilon : 0 < epsilon) (hH : 0 ≤ H) :
    ∃ Q : Polynomial ℕ, ∀ p : ℝ, 0 ≤ p →
      let n := ⌈(p / 4) / (1 - refinementContraction epsilon)⌉₊
      let d := 1 + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H
      refinementComparisonBudget d p (n * refinementRoundLoss d p H epsilon) epsilon ≤
        Q.eval₂ (Nat.castRingHom ℝ) p := by
  let c := localMomentGain (flatComparisonDelta epsilon)
  let K := CyclicCrootSisask.almostPeriodicityWidthConstant (c / 64)
  let D := localMomentErrorBudget (flatComparisonDelta epsilon)
  let E := unbalancedErrorBudget c
  let r := 1 / (1 - refinementContraction epsilon)
  have hc : 0 < c := localMomentGain_pos _
  have hc1 : c ≤ 1 := (localMomentGain_le_half _).trans (by norm_num)
  have hK : 0 ≤ K := (CyclicCrootSisask.almostPeriodicityWidthConstant_pos (by positivity)).le
  have hD : 0 ≤ D := (localMomentErrorBudget_spec (flatComparisonDelta_spec hepsilon).1).1
  have hE : 0 ≤ E := (unbalancedErrorBudget_spec hc hc1).1
  have hr : 0 ≤ r := by
    have hgap : 0 < 1 - refinementContraction epsilon := by
      linarith [(refinementContraction_bounds epsilon).2]
    exact (one_div_pos.mpr hgap).le
  obtain ⟨C, hC⟩ := exists_nat_ge (H + K + D + E + r)
  refine ⟨refinementCostPolynomial C, ?_⟩
  intro p hp
  exact refinement_cost_le_polynomial hepsilon hH hp C
    (by linarith) (by change K ≤ C; linarith) (by change D ≤ C; linarith)
    (by change E ≤ C; linarith) (by change r ≤ C; linarith)

theorem exists_rescaled_refinement_budget {epsilon H : ℝ}
    (hepsilon : 0 < epsilon) (hH : 0 ≤ H) (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let q := (A : ℝ) * (p + 1)
      let n := ⌈(q / 4) / (1 - refinementContraction epsilon)⌉₊
      let d := 1 + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) q H
      refinementComparisonBudget d q (n * refinementRoundLoss d q H epsilon) epsilon ≤
        (p + 2) ^ C := by
  obtain ⟨Q, hQ⟩ := exists_refinement_cost_polynomial hepsilon hH
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_affine_budget Q A
  refine ⟨C, hC, ?_⟩
  intro p hp
  exact (hQ ((A : ℝ) * (p + 1)) (by positivity)).trans (hbound p hp)

end Erdos3.CellRefinement

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators

theorem realBilinearAverage_le_of_cellBilinearBound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a : G → ℝ} {T : ℝ} (hT : 0 ≤ T) (hbound : CellBilinearBound Finset.univ a T)
    (f g : G → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    realBilinearAverage a f g ≤ T := by
  have h := hbound 0 f g hf hg (by simp) (by simp)
  have hu : 0 ≤ 𝔼 r, f r := Finset.expect_nonneg (fun r _ => (hf r).1)
  have hv : 0 ≤ 𝔼 r, g r := Finset.expect_nonneg (fun r _ => (hg r).1)
  have hu1 : (𝔼 r, f r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ Finset.univ) => (hf r).2)).trans_eq
      (Finset.expect_const Finset.univ_nonempty 1)
  have hv1 : (𝔼 r, g r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ Finset.univ) => (hg r).2)).trans_eq
      (Finset.expect_const Finset.univ_nonempty 1)
  have hPhi : ((𝔼 r, f r) * (𝔼 r, g r)) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (mul_nonneg hu hv) (by nlinarith) (by norm_num)
  have h' := h.trans (mul_le_mul_of_nonneg_left hPhi hT)
  simpa only [zero_add, mul_one, realBilinearAverage, bilinearIntegral] using h'

end Erdos3.CellRefinement

end

end OAI
end

section
/-! OpenAI’s local Croot–Sisask almost-period theorem as used in the degree-one
shift proof. Thomas Fredrickson with Codex supplied the registry extraction. -/
namespace Erdos142Almost
open OAI.Erdos3 OAI.Erdos3.CyclicCrootSisask OAI.Erdos3.RelativeChangSanders
open scoped BigOperators NNReal Pointwise
def Statement : Prop := ∀ {N : ℕ} [NeZero N], ∀ (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    {A S L : Finset (ZMod N)} (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (hSB : S ⊆ B.carrier) (M : Finset (ZMod N))
    (q : ℕ) (hq : 0 < q) {delta : ℝ} (hdelta : 0 < delta)
    (sigma r : ℝ≥0) (hsigma0 : 0 < sigma) (hr0 : 0 < r)
    (hsigma : sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)),
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m ((delta / q) / Real.exp 1)
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ (T : Finset (ZMod N)) (R : CyclicBohr.Set N),
      T.Nonempty ∧ T ⊆ S ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      R.IsRankRegular ∧ (R.rank : ℝ) ≤ B.rank + localChangDimension B T (1 / 2) ∧
      min ((sigma : ℝ) * ((localChangBaseScale B T (1 / 2) : ℝ) * B.radius / 2)) r / 2 ≤
        R.radius ∧
      R.radius ≤ r ∧
      R.carrier ⊆ B.carrier ∧
      ∀ t ∈ R.carrier, ∀ x,
        |u (x + t) - u x| ≤ 2 * delta +
          (localChangDimension B T (1 / 2) * r +
            800 * ((max B.rank 1 : ℕ) : ℝ) * sigma + 2 * (1 / 2 : ℝ) ^ q) *
              Real.sqrt ((M.card : ℝ) / L.card)

end Erdos142Almost
end

section
/-! OpenAI's degree-one Bohr refinement with the analytic comparison exposed as
localized means. Thomas Fredrickson with Codex specialized this source to the
shared rectangular-grid and manuscript-box shift induction. -/
namespace OAI.Erdos3.CellRefinement
open Real Polynomial
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]

def LocalMeans (N : ℕ) [NeZero N] (P : ℝ) (f g : ZMod N → ℝ) : Prop :=
  ∀ (S : CyclicBohr.Set N), S.IsRankRegular → S.radius ≤ 1 →
  ∀ (A E R : ℝ), 0 ≤ A → 0 ≤ E → 0 ≤ R →
  (∀ x, g x ≤ Real.exp A) → Real.exp (-R) ≤ S.radius →
  2 * (S.rank:ℝ) + A + E + R + 1612 ≤ P →
  E + 2 + (S.rank:ℝ)*(R+10) ≤ P → ∀ z : ZMod N,
  (𝔼 x ∈ S.carrier, 𝔼 y ∈ S.carrier, (f (z+x+y)-g (z+x+y))) ≤ Real.exp (-E)

open LocalConvolution
theorem matched_flat_integral_of_niltest_comparison_from_means
    (L : Finset (ZMod N)) (S : CyclicBohr.Set N)
    (hS : S.IsRankRegular) (hS1 : S.radius ≤ 1)
    (A B f g : ZMod N → ℝ) (z : ZMod N)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hu1 : u ≤ 1) (hv1 : v ≤ 1)
    {epsilon p C D R P M : ℝ} (hepsilon : 0 < epsilon) (hp : 1 ≤ p)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hMcap : M ≤ Real.exp (C * p)) (hwidth : Real.exp (-R) ≤ S.radius)
    {q : ℕ} (hq : 0 < q)
    (horder : (1 + C + (D + 1) + Real.log 3) * p ≤ (q : ℝ) * Real.log 2)
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ Real.exp p)
    (hB : ∀ x, 0 ≤ B x ∧ B x ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hgcap : ∀ x, g x / v ≤ M)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hfmean : (𝔼 x ∈ L, f x) = u)
    (hflat : LocalConvolution.sumLp S.carrier
      (fun x => LocalConvolution.convolution L (fun y => f y / u) (fun y => g y / v) x - 1) q ≤
        flatComparisonDelta epsilon)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : LocalMeans N P A B) :
    matchedIntegral L S.carrier (fun x => A (z + x) - (1 + epsilon) * B (z + x)) f g ≤
      Real.exp (-(D * p)) * (u * v) ^ (1 / 4 : ℝ) := by
  have hp0 : 0 ≤ p := by linarith
  have hE : 0 ≤ (D + 2) * p := by positivity
  have hmean := hcompare S hS hS1 p ((D+2)*p) R hp0 hE hR
    (fun x => (hB x).2) hwidth hcomplexity hprecision z
  obtain ⟨hdelta, hdelta4, hcoeff⟩ := flatComparisonDelta_spec hepsilon
  have heta : Real.exp (-((D + 2) * p)) ≤ Real.exp (-(D * p)) / 4 := by
    have hfirst := exp_extra_decay_le_half (D := D + 1) hp
    have hsecond := exp_extra_decay_le_half (D := D) hp
    have heq : D + 1 + 1 = D + 2 := by ring
    rw [heq] at hfirst
    linarith
  apply matched_flat_integral_decay L S.carrier
    (fun x => A (z + x)) (fun x => B (z + x)) f g hu hv hu1 hv1 hq
    (Real.exp_nonneg p) hM hepsilon.le hdelta (hdelta4.trans (by norm_num)) hcoeff
    hp hC (by simp only [one_mul, le_refl]) hMcap heta horder
    (fun x => hA (z + x)) (fun x => hB (z + x)) hf hg hgcap hfsupport hfmean hflat
  simpa only [add_assoc] using hmean

end OAI.Erdos3.CellRefinement
end

section
/-! The regular-Bohr-set bilinear theorem of OpenAI, with the cyclic characters and the averaged hypotheses written in registry and Mathlib notation. Thomas Fredrickson with Codex supplied the extraction. -/
namespace Erdos142Bohr
open Real Set OAI.Erdos3
open scoped BigOperators NNReal

def Statement : Prop :=
 ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] p, 2 ≤ p →
 ∀ f g : ZMod N → ℝ, (∀ x, f x ∈ Icc 0 (exp p)) → (∀ x, g x ∈ Icc 0 (exp p)) →
 let P := (p+2)^C
 (∀ (U : Finset (ZMod N)) (r : ℝ), 0 ≤ r → r ≤ 1 → let D := fun (r : ℝ) => Finset.univ.filter (fun x : ZMod N => ∀ i ∈ U, ‖1-(AddChar.zmodAddEquiv i x : ℂ)‖ ≤ r)
 let m : ℕ := 2*max U.card 1
 (∀ h : ℝ≥0, h ≤ 1/(100*(m:ℝ≥0)) →
 (1-100*(m:ℝ)*h)*(D r).card ≤ ((D (((1-h:ℝ≥0):ℝ)*r)).card:ℝ) ∧
 ((D (((1+h:ℝ≥0):ℝ)*r)).card:ℝ) ≤ (1+100*(m:ℝ)*h)*(D r).card) →
 ∀ A E R : ℝ, 0 ≤ A → 0 ≤ E → 0 ≤ R → (∀ x, g x ≤ exp A) → exp (-R) ≤ r →
 2*(U.card:ℝ)+A+E+R+1612 ≤ P → E+2+(U.card:ℝ)*(R+10) ≤ P →
 ∀ z : ZMod N, (𝔼 x ∈ D r, 𝔼 y ∈ D r, (f (z+x+y)-g (z+x+y))) ≤ exp (-E)) → ∀ v w : ZMod N → ℝ, (∀ x, v x ∈ Icc 0 1) → (∀ x, w x ∈ Icc 0 1) →
 (𝔼 x, 𝔼 y, v x*w y*(f (x+y)-(1+ε)*g (x+y))) ≤ exp (-4*p)

end Erdos142Bohr
end

section
/-! OpenAI’s bilinear refinement, with the local almost-period theorem supplied
explicitly. Thomas Fredrickson with Codex specialized the proof to this branch. -/
open OAI.Erdos3 OAI.Erdos3.CyclicCrootSisask OAI.Erdos3.RelativeChangSanders OAI.Erdos3.LocalConvolution
open Real Set Polynomial
open scoped BigOperators NNReal Pointwise

namespace OAI.Erdos3.CyclicCrootSisask
variable {N : ℕ} [NeZero N]
theorem exists_quartic_local_almostPeriods_from_almost (supply : Erdos142Almost.Statement)
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    {A L : Finset (ZMod N)} (hA : A.Nonempty) (hL : L.Nonempty) (M : Finset (ZMod N))
    {epsilon p : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p)
    (hratio : (M.card : ℝ) / L.card ≤ Real.exp (2 * p))
    (hdoubling : ((A + B.carrier).card : ℝ) ≤ (2 * Real.exp p) * A.card) :
    let D := rankQuarticFactor epsilon * (p + 1) ^ 4
    let d := max B.rank 1
    let a : ℝ≥0 := (100 * ((2 * d : ℕ) : ℝ≥0) * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹
    let sigma := epsilon * Real.exp (-p) / (6400 * (d : ℝ))
    let r := epsilon * Real.exp (-p) / (8 * (D + 1))
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ (R.rank : ℝ) ≤ B.rank + D ∧
      min (sigma * ((a : ℝ) * B.radius / 2)) r / 2 ≤ R.radius ∧
      R.radius ≤ r ∧
      R.carrier ⊆ B.carrier ∧ ∀ t ∈ R.carrier, ∀ x, |u (x + t) - u x| ≤ epsilon := by
  intro D d a sigma r u
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (rankQuarticFactor_pos epsilon).le (pow_nonneg (by positivity) _)
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by simp [d])
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  let sigmaN : ℝ≥0 := ⟨sigma, hsigma.le⟩
  let rN : ℝ≥0 := ⟨r, hr.le⟩
  have hsigreg : sigmaN ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0) := by
    have h := old_frequency_scale_le_regularity hepsilon.le hepsilon1 hp hd
    change sigma ≤ ((1 : ℝ) / (100 * ((2 * max B.rank 1 : ℕ) : ℝ)))
    dsimp [sigma, d] at h ⊢
    push_cast at h ⊢
    convert h using 1
    ring
  let q := spectralIterations epsilon p
  let k := crootSisaskSampleSize (convolutionMomentOrder M L) (((epsilon / 8) / q) / Real.exp 1)
  obtain ⟨T, R, hT, hTB, hcount, hRreg, hRrank, hRwidth, hRupper, hRB, hshift⟩ :=
    supply B hBpos hBreg hA B.carrier_nonempty hL
      (fun _ h => h) M q (spectralIterations_pos epsilon p)
      (by positivity : 0 < epsilon / 8) sigmaN rN hsigma hr hsigreg
  have hcount' : (B.carrier.card : ℝ) / (2 * (2 * Real.exp p) ^ k) ≤ T.card :=
    samplingDensity_le_of_smallDoubling hA B.carrier_nonempty k (by positivity) hdoubling hcount
  have hk : (k : ℝ) ≤ samplingCubicFactor epsilon * (p + 1) ^ 3 :=
    local_sample_size_le_cubic M L hepsilon hepsilon1 hp hratio
  have hdim : localChangDimension B T (1 / 2) ≤ D :=
    local_dimension_le_quartic_of_cubic_sampling B hT hp (samplingCubicFactor_pos epsilon).le k hk hcount'
  have hdim0 : 0 ≤ localChangDimension B T (1 / 2) := by
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    have hcard : (T.card : ℝ) ≤ B.carrier.card := by exact_mod_cast Finset.card_le_card hTB
    have hratio1 : 1 ≤ 2 * (B.carrier.card : ℝ) / T.card := by
      rw [le_div_iff₀ hTpos]
      linarith
    have hlog := Real.log_nonneg hratio1
    unfold localChangDimension
    positivity
  have ha : a ≤ localChangBaseScale B T (1 / 2) :=
    localChangBaseScale_ge_of_dimension_le B T (1 / 2) D hdim
  refine ⟨R, hRreg, hRrank.trans (add_le_add le_rfl hdim), ?_, hRupper, hRB, ?_⟩
  · apply le_trans _ hRwidth
    change min (sigma * ((a : ℝ) * B.radius / 2)) r / 2 ≤
      min (sigma * ((localChangBaseScale B T (1 / 2) : ℝ) * B.radius / 2)) r / 2
    gcongr
  · intro t ht x
    apply (hshift t ht x).trans
    exact chosen_scales_error_le hepsilon hd hD hdim0 hdim hratio
end OAI.Erdos3.CyclicCrootSisask

namespace OAI.Erdos3.CyclicCrootSisask
variable {N : ℕ} [NeZero N]
theorem exists_difference_event_almostPeriods_with_width_from_almost (supply : Erdos142Almost.Statement)
    (S B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBwidth : B.radius ≤ 1)
    (hBreg : B.IsRankRegular) (hBrank : 1 ≤ B.rank)
    (A₁ A₂ K : Finset (ZMod N)) (z : ZMod N)
    {epsilon p : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) (hp : 1 ≤ p)
    (hA₂B : ∀ a ∈ A₂, a - z ∈ B.carrier)
    (hdensity₁ : Real.exp (-p) * S.carrier.card ≤ A₁.card)
    (hdensity₂ : Real.exp (-p) * B.carrier.card ≤ A₂.card)
    (hK : K.card ≤ 2 * S.carrier.card) :
    ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
      R.carrier ⊆ B.carrier ∧
      (R.rank : ℝ) ≤ B.rank + almostPeriodicityWidthConstant epsilon * (1 + p) ^ 4 ∧
      B.radius * Real.exp (-(almostPeriodicityWidthConstant epsilon *
        (1 + p + Real.log (2 + B.rank)))) ≤ R.radius ∧
      |smoothedDifferenceEventProbability A₁ A₂ K R.carrier - differenceEventProbability A₁ A₂ K 0| ≤
        epsilon := by
  have hp0 : 0 ≤ p := by linarith
  have hA₁pos : (0 : ℝ) < A₁.card :=
    (mul_pos (Real.exp_pos _) (by exact_mod_cast S.card_pos)).trans_le hdensity₁
  have hA₂pos : (0 : ℝ) < A₂.card :=
    (mul_pos (Real.exp_pos _) (by exact_mod_cast B.card_pos)).trans_le hdensity₂
  have hA₁ : A₁.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA₁pos)
  have hA₂ : A₂.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA₂pos)
  have hSsize : (S.carrier.card : ℝ) ≤ Real.exp p * A₁.card := by
    calc
      (S.carrier.card : ℝ) = Real.exp p * (Real.exp (-p) * S.carrier.card) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp p * A₁.card :=
        mul_le_mul_of_nonneg_left hdensity₁ (Real.exp_pos p).le
  have htwo : 2 ≤ Real.exp p := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hp)
  have hratio : (K.card : ℝ) / (-A₁).card ≤ Real.exp (2 * p) := by
    rw [Finset.card_neg, div_le_iff₀ hA₁pos]
    calc
      (K.card : ℝ) ≤ 2 * S.carrier.card := by exact_mod_cast hK
      _ ≤ 2 * (Real.exp p * A₁.card) := mul_le_mul_of_nonneg_left hSsize (by norm_num)
      _ ≤ Real.exp p * (Real.exp p * A₁.card) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = Real.exp (2 * p) * A₁.card := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 1
        ring_nf
  obtain ⟨B₀, hfreq, hB₀reg, hB₀lo, hB₀hi, hB₀B, hsumset⟩ :=
    B.exists_initial_regular_sampling_bohr hBpos hBreg
  have hB₀rank : B₀.rank = B.rank := congrArg Finset.card hfreq
  have hd : (0 : ℝ) < B.rank := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hBrank)
  have hd1 : (1 : ℝ) ≤ B.rank := by exact_mod_cast hBrank
  have hscale : (B.initialSamplingScale : ℝ) = 1 / (200 * (B.rank : ℝ)) := by
    norm_num [CyclicBohr.Set.initialSamplingScale, max_eq_left hBrank]
    ring
  have hB₀lower : B.radius / (400 * (B.rank : ℝ)) ≤ B₀.radius := by
    rw [hscale] at hB₀lo
    convert hB₀lo using 1
    ring
  have hB₀pos : 0 < B₀.radius := lt_of_lt_of_le (by positivity) hB₀lower
  have hdoubling : ((A₂ + B₀.carrier).card : ℝ) ≤ (2 * Real.exp p) * A₂.card :=
    B.sumset_le_exp_of_relative_density (hsumset A₂ z hA₂B) hdensity₂
  obtain ⟨R, hRreg, hRrank, hRwidth, hRupper, hRB₀, hshift⟩ :=
    (OAI.Erdos3.CyclicCrootSisask.exists_quartic_local_almostPeriods_from_almost supply) B₀ hB₀pos hB₀reg hA₂ hA₁.neg K
      hepsilon hepsilon1 hp0 hratio hdoubling
  let C := rankQuarticFactor epsilon
  let D := C * (p + 1) ^ 4
  have hC : 0 < C := rankQuarticFactor_pos epsilon
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdmax : max B₀.rank 1 = B.rank := by rw [hB₀rank, max_eq_left hBrank]
  let a : ℝ≥0 :=
    (100 * ((2 * max B₀.rank 1 : ℕ) : ℝ≥0) * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ≥0))⁻¹
  have ha : 1 / (1000 * (B.rank : ℝ) * (D + 1)) ≤ (a : ℝ) := by
    simpa [a, hdmax] using BohrWidthBudget.selector_scale_lower_bound hd hD
  have hRrational : epsilon * Real.exp (-p) * B.radius /
      (10240000000 * (B.rank : ℝ) ^ 3 * (D + 1)) ≤ R.radius := by
    have h := BohrWidthBudget.rational_width_lower_bound
      (u := epsilon * Real.exp (-p)) (by positivity) hd1 hD hBpos hBwidth hB₀lower ha
    apply h.trans
    simpa only [a, D, C, hdmax] using hRwidth
  have hRexp : B.radius * Real.exp (-(almostPeriodicityWidthConstant epsilon *
      (1 + p + Real.log (2 + B.rank)))) ≤ R.radius := by
    have h := BohrWidthBudget.rational_width_ge_exponential hepsilon hC.le hp0 hd1 B.radius_nonneg
    apply le_trans _ hRrational
    simpa only [almostPeriodicityWidthConstant, C, D] using h
  have hRpos : 0 < R.radius :=
    (mul_pos hBpos (Real.exp_pos _)).trans_le hRexp
  have hRone : R.radius ≤ 1 := by
    apply hRupper.trans
    have he : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnum : epsilon * Real.exp (-p) ≤ 1 :=
      (mul_le_mul_of_nonneg_left he hepsilon.le).trans (by simpa using hepsilon1)
    apply (div_le_one (by positivity : 0 < 8 * (D + 1))).mpr
    nlinarith
  have hRrank' : (R.rank : ℝ) ≤ B.rank + almostPeriodicityWidthConstant epsilon * (1 + p) ^ 4 := by
    have hconst := rankQuarticFactor_le_widthConstant hepsilon hepsilon1
    rw [hB₀rank] at hRrank
    apply hRrank.trans
    rw [add_comm 1 p]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst (by positivity))
  refine ⟨R, hRreg, hRpos, hRone, hRB₀.trans hB₀B, hRrank', hRexp, ?_⟩
  exact differenceEventProbability_smoothing_of_triple_shifts A₁ A₂ K R.carrier_nonempty hshift
end OAI.Erdos3.CyclicCrootSisask

namespace OAI.Erdos3.LocalConvolution
variable {N : ℕ} [NeZero N]
theorem exists_sifted_almostPeriods_from_almost (supply : Erdos142Almost.Statement)
    (L S B₀ : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hBpos : 0 < B₀.radius) (hBwidth : B₀.radius ≤ 1)
    (hBreg : B₀.IsRankRegular) (hBrank : 1 ≤ B₀.rank)
    (T K : Finset (ZMod N)) (hT : T.Nonempty) (z : ZMod N)
    (hTcard : T.card = B₀.carrier.card) (hTB : ∀ b ∈ T, b - z ∈ B₀.carrier)
    {kappa : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M alpha threshold epsilon eta p C : ℝ}
    (hM : 0 < M) (halpha : 1 ≤ alpha) (hthreshold : 0 ≤ threshold)
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (heta1 : eta ≤ 1)
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hcap : M ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (q : ℕ) (hq : (q : ℝ) ≤ C * p)
    (hmoment : alpha ^ q ≤ 𝔼 a ∈ S.carrier, 𝔼 b ∈ T, correlation L.carrier f f (a - b) ^ q)
    (hbad : ∀ a ∈ S.carrier, ∀ b ∈ T, a - b ∉ K → correlation L.carrier f f (a - b) ≤ threshold)
    (hseparation : threshold ^ q ≤ epsilon / 2 * alpha ^ q)
    (hK : K.card ≤ 2 * S.carrier.card) :
    let D := (3 * C + 1) * p ^ 2
    ∃ A ⊆ S.carrier, ∃ B ⊆ T, A.Nonempty ∧ B.Nonempty ∧
      Real.exp (-D) * S.carrier.card ≤ A.card ∧
      Real.exp (-D) * B₀.carrier.card ≤ B.card ∧
      ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
        R.carrier ⊆ B₀.carrier ∧
        (R.rank : ℝ) ≤ B₀.rank + almostPeriodicityWidthConstant eta * (1 + D) ^ 4 ∧
        B₀.radius * Real.exp (-(almostPeriodicityWidthConstant eta *
          (1 + D + Real.log (2 + B₀.rank)))) ≤ R.radius ∧
        1 - epsilon - eta ≤ smoothedDifferenceEventProbability A B K R.carrier := by
  intro D
  obtain ⟨A, hAS, B, hBT, hA, hB, hAdensity, hBdensity, hprob⟩ :=
    exists_dense_sets_of_bohr_correlation_moment L hL S.carrier T K S.carrier_nonempty hT
      hSL hkappa f hfsupport hM (by linarith) hthreshold hepsilon hf q hmoment hbad hseparation
  have hdensity := sifting_density_ge_exp_quadratic hM halpha hp hcap q hq
  have hAd : Real.exp (-D) * S.carrier.card ≤ A.card :=
    (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg S.carrier.card)).trans hAdensity
  have hBd : Real.exp (-D) * B₀.carrier.card ≤ B.card := by
    rw [← hTcard]
    exact (mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg T.card)).trans hBdensity
  have hD : 1 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg hC (sq_nonneg p)]
  obtain ⟨R, hRreg, hRpos, hRwidth, hRB, hRrank, hRlower, hRprob⟩ :=
    (OAI.Erdos3.CyclicCrootSisask.exists_difference_event_almostPeriods_with_width_from_almost supply) S B₀ hBpos hBwidth hBreg hBrank
      A B K z heta heta1 hD (fun b hb => hTB b (hBT hb)) hAd hBd hK
  refine ⟨A, hAS, B, hBT, hA, hB, hAd, hBd, R, hRreg, hRpos, hRwidth,
    hRB, hRrank, hRlower, ?_⟩
  have hprob₀ : 1 - epsilon ≤ differenceEventProbability A B K 0 := by
    simpa only [differenceEventProbability, realSetIndicator, add_zero] using hprob
  have hshift := (abs_le.mp hRprob).1
  linarith
end OAI.Erdos3.LocalConvolution

namespace OAI.Erdos3.LocalConvolution
variable {N : ℕ} [NeZero N]
theorem exists_smoothing_of_large_correlation_at_scale_from_almost (supply : Erdos142Almost.Statement)
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa₀ : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa₀).carrier)
    (hkappa₀ : kappa₀ ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M c epsilon eta p H : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hepsilon : 0 < epsilon)
    (heta : 0 < eta) (heta1 : eta ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hcap : M ≤ Real.exp p) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier f f) q)
    (hseparation : (1 + c / 4) ^ q ≤ epsilon / 2 * (1 + c / 2) ^ q)
    (kappa : ℝ≥0) (hkappa0 : 0 < kappa)
    (hscale : kappa ≤ localizedAverageScale S.rank (M ^ (2 * q))
      ((1 + c) ^ q - (1 + c / 2) ^ q)) :
    let D := (3 * H + 1) * p ^ 2
    ∃ C : CyclicBohr.Set N, C.frequencies = S.frequencies ∧ C.IsRankRegular ∧ 0 < C.radius ∧
      (kappa : ℝ) * S.radius / 2 ≤ C.radius ∧ C.radius ≤ kappa * S.radius ∧
      C.carrier ⊆ S.carrier ∧ C.carrier ⊆ (S.ndilate kappa).carrier ∧
      ∃ z ∈ S.carrier, ∃ A ⊆ S.carrier, ∃ B ⊆ C.carrier.image (fun t => z + t),
        A.Nonempty ∧ B.Nonempty ∧
        Real.exp (-D) * S.carrier.card ≤ A.card ∧ Real.exp (-D) * C.carrier.card ≤ B.card ∧
        ∃ R : CyclicBohr.Set N, R.IsRankRegular ∧ 0 < R.radius ∧ R.radius ≤ 1 ∧
          R.carrier ⊆ C.carrier ∧
          (R.rank : ℝ) ≤ C.rank + almostPeriodicityWidthConstant eta * (1 + D) ^ 4 ∧
          C.radius * Real.exp (-(almostPeriodicityWidthConstant eta *
            (1 + D + Real.log (2 + C.rank)))) ≤ R.radius ∧
          (1 + c / 4) * (1 - epsilon - eta) ≤
            𝔼 a ∈ A, 𝔼 b ∈ B, 𝔼 t ∈ R.carrier, correlation L.carrier f f (a - b + t) := by
  intro D
  obtain ⟨C, hfreq, hCreg, hCpos, hlo, hhi, hsub, z, hz, hmoment, hdiff⟩ :=
    exists_localized_correlation_moment_at_scale L.carrier L.carrier_nonempty S hSpos hSreg
      f hsupport hf hc q hq heven hlarge kappa hkappa0 hscale
  let T := C.carrier.image (fun t => z + t)
  let K := goodDifferenceSet S.carrier T (correlation L.carrier f f) (1 + c / 4)
  have hT : T.Nonempty := C.carrier_nonempty.image _
  have hTcard : T.card = C.carrier.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ h => add_left_cancel h)
  have hTB : ∀ b ∈ T, b - z ∈ C.carrier := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    simpa only [add_sub_cancel_left] using ht
  have hKcard : K.card ≤ 2 * S.carrier.card :=
    (Finset.card_le_card (goodDifferenceSet_subset _ _ _ _)).trans hdiff
  have hKbad : ∀ a ∈ S.carrier, ∀ b ∈ T, a - b ∉ K →
      correlation L.carrier f f (a - b) ≤ 1 + c / 4 := by
    intro a ha b hb hnot
    exact le_threshold_of_not_mem_goodDifferenceSet ha hb hnot
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q := by
    have h := pow_lt_pow_left₀ (show 1 + c / 2 < 1 + c by linarith)
      (show 0 ≤ 1 + c / 2 by linarith) hq.ne'
    linarith
  have hkappa := hscale.trans (localizedAverageScale_spec S.rank (pow_nonneg hM.le (2 * q)) hgap).2.1
  have hkappa1 : kappa ≤ 1 := by
    apply hkappa.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max S.rank 1) by omega)
  have hkappa1R : (kappa : ℝ) ≤ 1 := by exact_mod_cast hkappa1
  have hCwidth : C.radius ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hkappa1R S.radius_nonneg
    change C.radius ≤ kappa * S.radius at hhi
    nlinarith
  have hCS : C.carrier ⊆ S.carrier := by
    apply hsub.trans
    simpa only [CyclicBohr.Set.ndilate_one] using
      CyclicBohr.Set.carrier_ndilate_mono (B := S) hkappa1
  have hCrank : C.rank = S.rank := congrArg Finset.card hfreq
  obtain ⟨A, hAS, B, hBT, hA, hB, hAd, hBd, R, hRreg, hRpos, hRwidth, hRC,
      hRrank, hRlower, hRprob⟩ :=
    (OAI.Erdos3.LocalConvolution.exists_sifted_almostPeriods_from_almost supply) L S C hL hCpos hCwidth hCreg (by omega)
      T K hT z hTcard hTB hSL hkappa₀ f hsupport hM (by linarith) (by linarith)
      hepsilon heta heta1 hp hH hcap hf q hqp hmoment hKbad hseparation hKcard
  refine ⟨C, hfreq, hCreg, hCpos, hlo, hhi, hCS, hsub, z, hz, A, hAS, B, hBT, hA, hB, hAd, hBd,
    R, hRreg, hRpos, hRwidth, hRC, hRrank, hRlower, ?_⟩
  have hmean := smoothed_correlation_ge_of_good_probability L.carrier A B K R.carrier f
    (fun x => (hf x).1) (fun _ hx => le_of_mem_goodDifferenceSet hx)
  exact (mul_le_mul_of_nonneg_left hRprob (by linarith : 0 ≤ 1 + c / 4)).trans hmean
end OAI.Erdos3.LocalConvolution

namespace OAI.Erdos3.LocalConvolution
variable {N : ℕ} [NeZero N]
theorem exists_unbalanced_bohr_second_moment_at_scale_from_almost (supply : Erdos142Almost.Statement)
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa₀ : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa₀).carrier)
    (hkappa₀ : kappa₀ ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M c p H : ℝ} (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 1 ≤ p) (hH : 0 ≤ H) (hcap : M ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hboundary : 200 * (max L.rank 1 : ℕ) * (kappa₀ : ℝ) * M ^ 2 ≤ c / 64)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier f f) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (kappa : ℝ≥0) (hkappa0 : 0 < kappa)
    (hscale : kappa ≤ localizedAverageScale S.rank (M ^ (2 * q))
      ((1 + c) ^ q - (1 + c / 2) ^ q)) :
    let D := (3 * H + 1) * p ^ 2
    ∃ C : CyclicBohr.Set N, C.IsRankRegular ∧ 0 < C.radius ∧ C.radius ≤ 1 ∧
      C.carrier ⊆ S.carrier ∧ C.carrier ⊆ (S.ndilate kappa).carrier ∧
      (C.rank : ℝ) ≤ S.rank + almostPeriodicityWidthConstant (c / 64) * (1 + D) ^ 4 ∧
      ((kappa : ℝ) * (localizedAverageScale C.rank (M ^ 2) (c / 64) : ℝ) * S.radius / 8) *
        Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
          (1 + D + Real.log (2 + S.rank)))) ≤ C.radius ∧
      1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier f x ^ 2 := by
  intro D
  have htol : 0 < c / 64 := by positivity
  have hcontrol := unbalanced_error_control hc hc1
  obtain ⟨C₀, hfreq₀, _, _, hlow₀, _, hC₀S, hC₀small, _, _, A, _, B, _, hA, hB, _, _,
      R, hRreg, hRpos, hRwidth, hRC₀, hRrank, hRlow, hlargeR⟩ :=
    (OAI.Erdos3.LocalConvolution.exists_smoothing_of_large_correlation_at_scale_from_almost supply) L S hL hSpos hSwidth hSreg hSrank hSL hkappa₀
      f hsupport hM hc htol htol hcontrol.2.1 hp hH hcap hf q hq heven hqp hlarge hseparation kappa hkappa0 hscale
  have hRSL : R.carrier ⊆ (L.ndilate kappa₀).carrier := (hRC₀.trans hC₀S).trans hSL
  obtain ⟨C, hfreq, hCreg, hCpos, hClow, hChi, hCR, hsecond⟩ :=
    exists_bohr_average_local_second_moment L hL A B hA hB R hRpos hRreg hRSL hkappa₀
      f hsupport hf htol hlargeR
  have hCrank : C.rank = R.rank := congrArg Finset.card hfreq
  have hC₀rank : C₀.rank = S.rank := congrArg Finset.card hfreq₀
  have hsigma1 : (localizedAverageScale R.rank (M ^ 2) (c / 64) : ℝ) ≤ 1 := by
    exact_mod_cast localizedAverageScale_le_one R.rank (sq_nonneg M) htol
  have hCwidth : C.radius ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hsigma1 R.radius_nonneg
    have hnonneg := (localizedAverageScale R.rank (M ^ 2) (c / 64)).coe_nonneg
    have hRnonneg := R.radius_nonneg
    linarith
  refine ⟨C, hCreg, hCpos, hCwidth, hCR.trans (hRC₀.trans hC₀S),
    hCR.trans (hRC₀.trans hC₀small), ?_, ?_, ?_⟩
  · rw [hCrank]
    simpa only [hC₀rank] using hRrank
  · rw [hCrank]
    have hRlow' : ((kappa : ℝ) * S.radius / 2) *
        Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
          (1 + D + Real.log (2 + S.rank)))) ≤ R.radius := by
      have h := mul_le_mul_of_nonneg_right hlow₀
        (Real.exp_nonneg (-(almostPeriodicityWidthConstant (c / 64) *
          (1 + D + Real.log (2 + S.rank)))))
      exact h.trans (by simpa only [hC₀rank] using hRlow)
    calc
      _ = ((localizedAverageScale R.rank (M ^ 2) (c / 64) : ℝ) / 4) *
          (((kappa : ℝ) * S.radius / 2) *
            Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
              (1 + D + Real.log (2 + S.rank))))) := by ring
      _ ≤ ((localizedAverageScale R.rank (M ^ 2) (c / 64) : ℝ) / 4) * R.radius :=
        mul_le_mul_of_nonneg_left hRlow' (by positivity)
      _ = (localizedAverageScale R.rank (M ^ 2) (c / 64) : ℝ) * R.radius / 4 := by ring
      _ ≤ C.radius := hClow
  · change (1 + c / 4) * (1 - c / 64 - c / 64) - c / 64 -
      200 * (max L.rank 1 : ℕ) * (kappa₀ : ℝ) * M ^ 2 ≤
        𝔼 x ∈ L.carrier, cellAverage C.carrier f x ^ 2 at hsecond
    have hgain := hcontrol.2.2.2
    linarith
end OAI.Erdos3.LocalConvolution

namespace OAI.Erdos3.LocalConvolution
variable {N : ℕ} [NeZero N]
theorem exists_small_scale_unbalanced_shape_from_almost (supply : Erdos142Almost.Statement)
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa₀ : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa₀).carrier)
    (hkappa₀ : kappa₀ ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f : ZMod N → ℝ) (hsupport : ∀ x, x ∉ L.carrier → f x = 0)
    {M c p H : ℝ} (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 1 ≤ p) (hH : 0 ≤ H) (hcap : M ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hboundary : 200 * (max L.rank 1 : ℕ) * (kappa₀ : ℝ) * M ^ 2 ≤ c / 64)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier f f) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (zeta : ℝ≥0) (hzeta : 0 < zeta) (hzeta1 : zeta ≤ 1) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        ((zeta : ℝ) * S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier f x ^ 2 := by
  let kappa := localizedAverageScale S.rank (M ^ (2 * q))
    ((1 + c) ^ q - (1 + c / 2) ^ q)
  have hgap : 0 < (1 + c) ^ q - (1 + c / 2) ^ q :=
    lt_of_lt_of_le (by positivity : 0 < c / 2) (unbalanced_power_gap hc hq)
  have hkappa : 0 < kappa := (localizedAverageScale_spec S.rank
    (pow_nonneg hM.le _) hgap).1
  have hkappa1 : kappa ≤ 1 := localizedAverageScale_le_one S.rank
    (pow_nonneg hM.le _) hgap
  have hscale : zeta * kappa ≤ kappa := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hzeta1 (show 0 ≤ kappa by positivity)
  have hsmall : zeta * kappa ≤ zeta := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkappa1 (show 0 ≤ zeta by positivity)
  obtain ⟨C, hCreg, hCpos, hCwidth, _, hCS, hrank, hwidth, hsecond⟩ :=
    (OAI.Erdos3.LocalConvolution.exists_unbalanced_bohr_second_moment_at_scale_from_almost supply) L S hL hSpos hSwidth hSreg hSrank
      hSL hkappa₀ f hsupport hM hc hc1 hp hH hcap hf hboundary q hq heven hqp
      hlarge hseparation (zeta * kappa) (mul_pos hzeta hkappa) hscale
  have hbound : C.rank ≤ S.rank + unbalancedRankExtra c p H := by
    have hceil := Nat.le_ceil
      (almostPeriodicityWidthConstant (c / 64) * (1 + (3 * H + 1) * p ^ 2) ^ 4)
    have hreal : (C.rank : ℝ) ≤ (S.rank : ℝ) + (unbalancedRankExtra c p H : ℝ) :=
      hrank.trans (add_le_add le_rfl hceil)
    exact_mod_cast hreal
  have hσ := localizedAverageScale_antitone_rank (sq_nonneg M)
    (show 0 ≤ c / 64 by positivity) hbound
  have hσR : (localizedAverageScale (S.rank + unbalancedRankExtra c p H) (M ^ 2) (c / 64) : ℝ) ≤
      (localizedAverageScale C.rank (M ^ 2) (c / 64) : ℝ) := by exact_mod_cast hσ
  have hminimum : (zeta : ℝ) * unbalancedMinimumWidth S M c p H q ≤ C.radius := by
    apply le_trans _ hwidth
    rw [NNReal.coe_mul]
    unfold unbalancedMinimumWidth
    dsimp only [kappa]
    calc
      _ = ((zeta : ℝ) * (localizedAverageScale S.rank (M ^ (2 * q))
          ((1 + c) ^ q - (1 + c / 2) ^ q) : ℝ)) *
          (localizedAverageScale (S.rank + unbalancedRankExtra c p H) (M ^ 2) (c / 64) : ℝ) *
          S.radius / 8 * Real.exp (-(almostPeriodicityWidthConstant (c / 64) *
            (1 + (3 * H + 1) * p ^ 2 + Real.log (2 + S.rank)))) := by ring
      _ ≤ _ := by gcongr
  refine ⟨C, ⟨hCreg, hCS.trans (CyclicBohr.Set.carrier_ndilate_mono hsmall),
    hbound, ?_⟩, hCpos, hCwidth, hsecond⟩
  have h := mul_le_mul_of_nonneg_left
    (unbalancedMinimumWidth_exp_lower S hM.le hc hc1 hp hH hcap hq hqp) zeta.coe_nonneg
  simpa only [← mul_assoc] using h.trans hminimum
end OAI.Erdos3.LocalConvolution

namespace OAI.Erdos3.LocalConvolution
variable {N : ℕ} [NeZero N]
theorem exists_small_scale_unbalanced_contraction_from_almost (supply : Erdos142Almost.Statement)
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M K c p H : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) ≤ u) (hmeang : (𝔼 x ∈ L.carrier, g x) ≤ v)
    (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hMcap : M ≤ Real.exp p) (hcapf : ∀ x, f x / u ≤ M) (hcapg : ∀ x, g x / v ≤ M)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 32)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (h : ZMod N → ℝ) (hchoice : h = (fun x => f x / u) ∨ h = (fun x => g x / v))
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier h h) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (zeta : ℝ≥0) (hzeta : 0 < zeta) (hzeta1 : zeta ≤ 1)
    (hcells : ∀ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        ((zeta : ℝ) * S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C →
      (∀ x, cellAverage C.carrier f x / u ≤ K) ∧
        (∀ x, cellAverage C.carrier g x / v ≤ K)) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        ((zeta : ℝ) * S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      let rho := 1 - c / (128 * (1 + Real.sqrt K) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ) := by
  have hkappa₀ : kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0) :=
    le_trans le_self_add hkappa
  have hboundary : 200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2 ≤ c / 64 := by
    have heq : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) =
        4 * (200 * (max L.rank 1 : ℕ) * (kappa : ℝ) * M ^ 2) := by
      rw [NNReal.coe_add]
      ring
    rw [heq] at herror
    linarith
  have hdata : (∀ x, x ∉ L.carrier → h x = 0) ∧ (∀ x, 0 ≤ h x ∧ h x ≤ M) := by
    rcases hchoice with rfl | rfl
    · exact ⟨fun x hx => by dsimp only; rw [hfsupport x hx, zero_div],
        fun x => ⟨div_nonneg (hf x) hu.le, hcapf x⟩⟩
    · exact ⟨fun x hx => by dsimp only; rw [hgsupport x hx, zero_div],
        fun x => ⟨div_nonneg (hg x) hv.le, hcapg x⟩⟩
  obtain ⟨C, hshape, hCpos, hCwidth, hsecond⟩ :=
    (OAI.Erdos3.LocalConvolution.exists_small_scale_unbalanced_shape_from_almost supply) L S hL hSpos hSwidth hSreg hSrank hSL hkappa₀
      h hdata.1 hM hc hc1 hp hH hMcap hdata.2 hboundary q hq heven hqp hlarge hseparation
      zeta hzeta hzeta1
  have hsecond' :
      (1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier (fun y => f y / u) x ^ 2) ∨
      (1 + c / 16 ≤ 𝔼 x ∈ L.carrier, cellAverage C.carrier (fun y => g y / v) x ^ 2) := by
    rcases hchoice with hchoice | hchoice
    · exact Or.inl (by simpa only [hchoice] using hsecond)
    · exact Or.inr (by simpa only [hchoice] using hsecond)
  have hcontraction := bohr_matched_potential_contraction L hL S.carrier C.carrier
    S.carrier_nonempty C.carrier_nonempty hSL hkappa f g hf hg hfsupport hgsupport
    hu hv (show 0 < c / 16 by positivity) (show c / 16 ≤ 1 by linarith)
    hmeanf hmeang hcapg (hcells C hshape).1 (hcells C hshape).2
    (by convert herror using 1; ring) hsecond'
  refine ⟨C, hshape, hCpos, hCwidth, ?_⟩
  have heq : c / 16 / (8 * (1 + Real.sqrt K) ^ 2) =
      c / (128 * (1 + Real.sqrt K) ^ 2) := by
    rw [div_div]
    congr 1
    ring
  simpa only [heq] using hcontraction
end OAI.Erdos3.LocalConvolution

namespace OAI.Erdos3.LocalConvolution
variable {N : ℕ} [NeZero N]
theorem exists_unbalanced_independent_refinement_from_almost (supply : Erdos142Almost.Statement)
    (L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hwidth : S.radius ≤ L.radius)
    {kappa : ℝ≥0} (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (f g : ZMod N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfsupport : ∀ x, x ∉ L.carrier → f x = 0)
    (hgsupport : ∀ x, x ∉ L.carrier → g x = 0)
    {u v M K c p H : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hmeanf : (𝔼 x ∈ L.carrier, f x) ≤ u) (hmeang : (𝔼 x ∈ L.carrier, g x) ≤ v)
    (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hMcap : M ≤ Real.exp p) (hcapf : ∀ x, f x / u ≤ M) (hcapg : ∀ x, g x / v ≤ M)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 32)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (h : ZMod N → ℝ) (hchoice : h = (fun x => f x / u) ∨ h = (fun x => g x / v))
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier h h) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    {W A E : ℝ} (hW : 0 ≤ W) (hWcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hcells : ∀ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S (CellRefinement.independentReturnScale S.rank W (Real.exp (-E))) (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C →
      (∀ x, cellAverage C.carrier f x / u ≤ K) ∧
        (∀ x, cellAverage C.carrier g x / v ≤ K)) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape S (CellRefinement.independentReturnScale S.rank W (Real.exp (-E))) (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      (let rho := 1 - c / (128 * (1 + Real.sqrt K) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ)) ∧
      ∀ a : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
            CellRefinement.bilinearIntegral (C.carrier.image (fun t => z.1 + t))
              (C.carrier.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
          CellRefinement.matchedIntegral L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  let zeta := CellRefinement.independentReturnScale S.rank W (Real.exp (-E))
  obtain ⟨hzeta, hzeta1, _, _⟩ := CellRefinement.independentReturnScale_spec S.rank hW
    (Real.exp_pos (-E))
  have hconvert (C : CyclicBohr.Set N)
      (hshape : Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        ((zeta : ℝ) * S.radius * Real.exp (-unbalancedWidthLoss S.rank c p H)) C) :
      Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C :=
    ⟨hshape.1, hshape.2.1, hshape.2.2.1,
      (unbalanced_return_width_lower S c p H hW hWcap hA hE).trans hshape.2.2.2⟩
  obtain ⟨C, hshape, hCpos, hCwidth, hcontraction⟩ :=
    (OAI.Erdos3.LocalConvolution.exists_small_scale_unbalanced_contraction_from_almost supply) L S hL hSpos hSwidth hSreg hSrank hSL hkappa
      f g (fun x => (hf x).1) (fun x => (hg x).1) hfsupport hgsupport hu hv hmeanf hmeang
      hM hc hc1 hp hH hMcap hcapf hcapg herror q hq heven hqp h hchoice hlarge hseparation
      zeta hzeta hzeta1 (fun C hC => hcells C (hconvert C hC))
  refine ⟨C, hconvert C hshape, hCpos, hCwidth, hcontraction, ?_⟩
  intro a ha
  exact CellRefinement.bohr_matched_independent_at_return_scale L S hL hSreg hfreq hwidth
    C.carrier C.carrier_nonempty a f g hW (Real.exp_pos (-E)) hshape.2.1 ha hf hg
end OAI.Erdos3.LocalConvolution

namespace OAI.Erdos3.LocalConvolution
variable {N : ℕ} [NeZero N]
theorem exists_parent_unbalanced_independent_refinement_from_almost (supply : Erdos142Almost.Statement)
    (B L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth c p H W A E : ℝ}
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra c p H ≤ B.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E))
    (F G f g : ZMod N → ℝ) (x y : ZMod N)
    (hdomf : ∀ r, f r ≤ F (x + r)) (hdomg : ∀ r, g r ≤ G (y + r))
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (hfsupport : ∀ r, r ∉ L.carrier → f r = 0)
    (hgsupport : ∀ r, r ∉ L.carrier → g r = 0)
    {U V u v M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hlowerf : c₀ * U ≤ u) (hlowerg : c₀ * V ≤ v)
    (hmeanf : (𝔼 r ∈ L.carrier, f r) ≤ u) (hmeang : (𝔼 r ∈ L.carrier, g r) ≤ v)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 1 ≤ p) (hH : 0 ≤ H)
    (hMcap : M ≤ Real.exp p) (hcapf : ∀ r, f r / u ≤ M) (hcapg : ∀ r, g r / v ≤ M)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ c / 32)
    (q : ℕ) (hq : 0 < q) (heven : Even q) (hqp : (q : ℝ) ≤ H * p)
    (h : ZMod N → ℝ) (hchoice : h = (fun r => f r / u) ∨ h = (fun r => g r / v))
    (hlarge : 1 + c ≤ differenceLp S.carrier (correlation L.carrier h h) q)
    (hseparation : (1 + c / 4) ^ q ≤ (c / 64) / 2 * (1 + c / 2) ^ q)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp A) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape B scale extra minimumWidth C ∧
      Peeling.admissibleBohrShape S
        (CellRefinement.independentReturnScale S.rank W (Real.exp (-E))) (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      (let rho := 1 - c / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ)) ∧
      ∀ a : ZMod N → ℝ, (∀ r, |a r| ≤ W) →
        |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
            CellRefinement.bilinearIntegral (C.carrier.image (fun t => z.1 + t))
              (C.carrier.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
          CellRefinement.matchedIntegral L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  have hu : 0 < u := (mul_pos hc₀ hU).trans_le hlowerf
  have hv : 0 < v := (mul_pos hc₀ hV).trans_le hlowerg
  let zeta := CellRefinement.independentReturnScale S.rank W (Real.exp (-E))
  have hzeta1 : zeta ≤ 1 :=
    (CellRefinement.independentReturnScale_spec S.rank hW (Real.exp_pos (-E))).2.1
  have hsub : (S.ndilate zeta).carrier ⊆ (B.ndilate scale).carrier := by
    have h := CyclicBohr.Set.carrier_ndilate_mono (B := S) hzeta1
    rw [CyclicBohr.Set.ndilate_one] at h
    exact h.trans hSB
  have hconvert (C : CyclicBohr.Set N)
      (hC : Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C) :
      Peeling.admissibleBohrShape B scale extra minimumWidth C :=
    Peeling.admissibleBohrShape_transfer hsub hrank hwidth hC
  have hcells (C : CyclicBohr.Set N)
      (hC : Peeling.admissibleBohrShape S zeta (unbalancedRankExtra c p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H A E)) C) :
      (∀ r, cellAverage C.carrier f r / u ≤ K / c₀) ∧
        (∀ r, cellAverage C.carrier g r / v ≤ K / c₀) := by
    exact ⟨fun r => normalized_local_cell_cap C.carrier F f x hdomf hU hc₀ hK hlowerf
        (hparentF C (hconvert C hC)) r,
      fun r => normalized_local_cell_cap C.carrier G g y hdomg hV hc₀ hK hlowerg
        (hparentG C (hconvert C hC)) r⟩
  obtain ⟨C, hshape, hCpos, hCwidth, hcontraction, hintegral⟩ :=
    (OAI.Erdos3.LocalConvolution.exists_unbalanced_independent_refinement_from_almost supply) L S hL hSpos hSwidth hSreg hSrank hfreq hlocalWidth
      hSL hkappa f g hf hg hfsupport hgsupport hu hv hmeanf hmeang hM hc hc1 hp hH
      hMcap hcapf hcapg herror q hq heven hqp h hchoice hlarge hseparation hW hWcap hA hE hcells
  exact ⟨C, hconvert C hshape, hshape, hCpos, hCwidth, hcontraction, hintegral⟩
end OAI.Erdos3.LocalConvolution

namespace OAI.Erdos3.CellRefinement
variable {N : ℕ} [NeZero N]
theorem capped_center_alternatives_from_means_from_almost (supply : Erdos142Almost.Statement)
    (B₀ L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank (localMomentGain (flatComparisonDelta epsilon)) p H Q E))
    (A B F G : ZMod N → ℝ) (origin x y : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) (hG : ∀ r, 0 ≤ G r ∧ G r ≤ 1)
    {U V M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hlowerF : c₀ * U ≤ cellAverage L.carrier F x)
    (hlowerG : c₀ * V ≤ cellAverage L.carrier G y)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMU : 1 ≤ M * (c₀ * U)) (hMV : 1 ≤ M * (c₀ * V))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M (flatComparisonDelta epsilon))).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ (localMomentGain (flatComparisonDelta epsilon)) / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : LocalMeans N P A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor (flatComparisonDelta epsilon) * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + (localMomentGain (flatComparisonDelta epsilon)) / 4) ^ (2 * m') ≤ ((localMomentGain (flatComparisonDelta epsilon)) / 64) / 2 * (1 + (localMomentGain (flatComparisonDelta epsilon)) / 2) ^ (2 * m')) :
    let a := fun r => A (origin + r) - (1 + epsilon) * B (origin + r)
    centerMatchedIntegral L.carrier S.carrier a F G (x, y) ≤
      Real.exp (-(D * p)) * centerPotential L.carrier F G (x, y) ∨
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape B₀ scale extra minimumWidth C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      |centerChildIntegral L.carrier S.carrier a F G (x, y) C.carrier -
        centerMatchedIntegral L.carrier S.carrier a F G (x, y)| ≤ Real.exp (-E) ∧
      centerChildPotential L.carrier S.carrier F G (x, y) C.carrier ≤
        (1 - (localMomentGain (flatComparisonDelta epsilon)) / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)) * centerPotential L.carrier F G (x, y) := by
  intro a
  have hF0 : ∀ r, 0 ≤ F r := fun r => (hF r).1
  have hG0 : ∀ r, 0 ≤ G r := fun r => (hG r).1
  have hu : 0 < cellAverage L.carrier F x := (mul_pos hc₀ hU).trans_le hlowerF
  have hv : 0 < cellAverage L.carrier G y := (mul_pos hc₀ hV).trans_le hlowerG
  have hf := centerSlice_bounds L.carrier F hF x
  have hg := centerSlice_bounds L.carrier G hG y
  have hfs := centerSlice_supported L.carrier F x
  have hgs := centerSlice_supported L.carrier G y
  have hmf := centerSlice_mean L.carrier F x
  have hmg := centerSlice_mean L.carrier G y
  have hcf := centerSlice_normalized_cap L.carrier F hF x hU hc₀ hM.le hMU hlowerF
  have hcg := centerSlice_normalized_cap L.carrier G hG y hV hc₀ hM.le hMV hlowerG
  rcases normalized_local_alternatives_at_scale L hL S.carrier S.carrier_nonempty
      (centerSlice L.carrier F x) (centerSlice L.carrier G y)
      (fun r => (hf r).1) (fun r => (hg r).1) hfs hgs hu hv hM.le
      (flatComparisonDelta_spec hepsilon).1 hmf hmg hcf hcg hSLmoment m hm with
    hflat | ⟨h, hchoice, m', hm', hmm', hm'upper, hlarge⟩
  · left
    have hflatI := matched_flat_integral_of_niltest_comparison_from_means L.carrier S hSreg hSwidth
      A B (centerSlice L.carrier F x) (centerSlice L.carrier G y) (origin + (x + y))
      hu hv (cellAverage_le L.carrier_nonempty F (fun r => (hF r).2) x)
      (cellAverage_le L.carrier_nonempty G (fun r => (hG r).2) y)
      hepsilon hp (by norm_num) hD hR hM.le
      (by simpa only [one_mul] using hMcap) hSlog (by omega) horder hA hB
      (fun r => (hf r).1) (fun r => (hg r).1) hcg hfs hmf hflat hcomplexity hprecision hcompare
    simpa only [centerMatchedIntegral, centerPotential, a, add_assoc] using hflatI
  · right
    obtain ⟨hqp, hsep⟩ := horders m' hmm' hm'upper
    obtain ⟨C, hparent, _, hCpos, hCwidth, hcontract, hintegral⟩ :=
      (OAI.Erdos3.LocalConvolution.exists_parent_unbalanced_independent_refinement_from_almost supply) B₀ L S hL hSpos hSwidth hSreg hSrank
        hfreq hlocalWidth hSL hkappa hSB hrank hwidth
        F G (centerSlice L.carrier F x) (centerSlice L.carrier G y) x y
        (translated_slice_le L.carrier F hF0 x) (translated_slice_le L.carrier G hG0 y)
        hf hg hfs hgs hU hV hc₀ hK hlowerF hlowerG hmf.le hmg.le hparentF hparentG
        hM (localMomentGain_pos (flatComparisonDelta epsilon)) ((localMomentGain_le_half (flatComparisonDelta epsilon)).trans (by norm_num)) hp hH
        hMcap hcf hcg herror (2 * m') (by omega) ⟨m', by omega⟩ hqp h hchoice hlarge hsep
        hW hWcap hQ hE
    obtain ⟨_, _, hpotential⟩ := hcontract
    exact ⟨C, hparent, hCpos, hCwidth,
      hintegral (fun r => a (x + y + r)) (fun r => ha (origin + (x + y + r))), hpotential⟩
end OAI.Erdos3.CellRefinement

namespace OAI.Erdos3.CellRefinement
variable {N : ℕ} [NeZero N]
theorem exists_capped_parent_refinement_from_means_from_almost (supply : Erdos142Almost.Statement)
    (B₀ L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank (localMomentGain (flatComparisonDelta epsilon)) p H Q E))
    (hLshape : Peeling.admissibleBohrShape B₀ scale extra minimumWidth L)
    (A B F G : ZMod N → ℝ) (origin : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) (hG : ∀ r, 0 ≤ G r ∧ G r ≤ 1)
    (hFsupport : ∀ r, r ∉ B₀.carrier → F r = 0)
    (hGsupport : ∀ r, r ∉ B₀.carrier → G r = 0)
    {U V M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hmeanF : (𝔼 r ∈ B₀.carrier, F r) = U) (hmeanG : (𝔼 r ∈ B₀.carrier, G r) = V)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMU : 1 ≤ M * (c₀ * U)) (hMV : 1 ≤ M * (c₀ * V))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M (flatComparisonDelta epsilon))).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ (localMomentGain (flatComparisonDelta epsilon)) / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : LocalMeans N P A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    {matchingError : ℝ}
    (hmatching : |bilinearIntegral B₀.carrier B₀.carrier (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G -
      parentTruncatedIntegral B₀.carrier B₀.carrier L.carrier S.carrier
        (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G| ≤ matchingError)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor (flatComparisonDelta epsilon) * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + (localMomentGain (flatComparisonDelta epsilon)) / 4) ^ (2 * m') ≤ ((localMomentGain (flatComparisonDelta epsilon)) / 64) / 2 * (1 + (localMomentGain (flatComparisonDelta epsilon)) / 2) ^ (2 * m')) :
    let a := fun r => A (origin + r) - (1 + epsilon) * B (origin + r)
    let rho := 1 - (localMomentGain (flatComparisonDelta epsilon)) / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
    ∃ shape : ZMod N × ZMod N → CyclicBohr.Set N,
      ∃ active : ZMod N × ZMod N → Bool,
      (∀ z ∈ B₀.carrier ×ˢ B₀.carrier,
        Peeling.admissibleBohrShape B₀ scale extra minimumWidth (shape z) ∧
          0 < (shape z).radius ∧ (shape z).radius ≤ 1) ∧
      (∀ z ∈ B₀.carrier ×ˢ B₀.carrier, ¬ active z = true →
        centerMatchedIntegral L.carrier S.carrier a F G z ≤
          Real.exp (-(D * p)) * centerPotential L.carrier F G z) ∧
      (∀ z ∈ B₀.carrier ×ˢ B₀.carrier, active z = true →
        |centerChildIntegral L.carrier S.carrier a F G z (shape z).carrier -
          centerMatchedIntegral L.carrier S.carrier a F G z| ≤ Real.exp (-E)) ∧
      (𝔼 z ∈ B₀.carrier ×ˢ B₀.carrier,
        if active z = true then centerChildPotential L.carrier S.carrier F G z (shape z).carrier else 0) ≤
          ((1 + rho) / 2) * (U * V) ^ (1 / 4 : ℝ) ∧
      bilinearIntegral B₀.carrier B₀.carrier a F G ≤
        (𝔼 z ∈ B₀.carrier ×ˢ B₀.carrier,
          if active z = true then centerChildIntegral L.carrier S.carrier a F G z (shape z).carrier else 0) +
          Real.exp (-(D * p)) * (U * V) ^ (1 / 4 : ℝ) + Real.exp (-E) + matchingError := by
  classical
  intro a rho
  let small := fun z : ZMod N × ZMod N =>
    cellAverage L.carrier F z.1 < c₀ * U ∨ cellAverage L.carrier G z.2 < c₀ * V
  let Allowed := fun C : CyclicBohr.Set N =>
    Peeling.admissibleBohrShape B₀ scale extra minimumWidth C ∧ 0 < C.radius ∧ C.radius ≤ 1
  have hF0 : ∀ r, 0 ≤ F r := fun r => (hF r).1
  have hG0 : ∀ r, 0 ≤ G r := fun r => (hG r).1
  have hgamma : 0 < (localMomentGain (flatComparisonDelta epsilon)) := localMomentGain_pos (flatComparisonDelta epsilon)
  have hgamma1 : (localMomentGain (flatComparisonDelta epsilon)) ≤ 1 := (localMomentGain_le_half (flatComparisonDelta epsilon)).trans (by norm_num)
  obtain ⟨hrho, hrho1⟩ := unbalanced_factor_bounds (M := K / c₀) hgamma hgamma1
  have hmean : (𝔼 z ∈ B₀.carrier ×ˢ B₀.carrier, centerPotential L.carrier F G z) ≤
      (U * V) ^ (1 / 4 : ℝ) := by
    have h := centerPotential_mean_le B₀.carrier L.carrier B₀.carrier_nonempty L.carrier_nonempty
      F G hF0 hG0 hFsupport hGsupport
    simpa only [hmeanF, hmeanG] using h
  have hsmallMean :
      (𝔼 z ∈ B₀.carrier ×ˢ B₀.carrier, if small z then centerPotential L.carrier F G z else 0) ≤
        (U * V) ^ (1 / 4 : ℝ) / 2 := by
    have h := expect_smallRatioCenterPotential_le B₀.carrier L.carrier B₀.carrier_nonempty
      F G hF0 hG0 hU.le hV.le hc₀.le hK (hparentF L hLshape) (hparentG L hLshape) hfactor
    simpa only [Finset.expect_product, small, centerPotential, smallRatioCenterPotential] using h
  obtain ⟨C₀, hC₀shape, _, hC₀pos, hC₀width, _, hC₀error⟩ :=
    exists_admissible_independent_return_shape (extra := extra) B₀ L S hL hSreg hSpos hSwidth hfreq hlocalWidth
      hSB (by omega) hwidth hgamma hgamma1 (by linarith) hH hW hWcap hQ hE
  have hdefault : Allowed C₀ := ⟨hC₀shape, hC₀pos, hC₀width⟩
  have hsmallCase : ∀ z ∈ B₀.carrier ×ˢ B₀.carrier, small z →
      |centerChildIntegral L.carrier S.carrier a F G z C₀.carrier -
        centerMatchedIntegral L.carrier S.carrier a F G z| ≤ Real.exp (-E) ∧
      centerChildPotential L.carrier S.carrier F G z C₀.carrier ≤ centerPotential L.carrier F G z := by
    intro z _ _
    refine ⟨?_, centerChildPotential_le L.carrier S.carrier C₀.carrier
      L.carrier_nonempty S.carrier_nonempty C₀.carrier_nonempty F G hF hG z⟩
    exact hC₀error (fun r => a (z.1 + z.2 + r))
      (centerSlice L.carrier F z.1) (centerSlice L.carrier G z.2)
      (fun r => ha (origin + (z.1 + z.2 + r))) (centerSlice_bounds L.carrier F hF z.1)
      (centerSlice_bounds L.carrier G hG z.2)
  have hlargeCase : ∀ z ∈ B₀.carrier ×ˢ B₀.carrier, ¬ small z →
      centerMatchedIntegral L.carrier S.carrier a F G z ≤
        Real.exp (-(D * p)) * centerPotential L.carrier F G z ∨
      ∃ C, Allowed C ∧
        |centerChildIntegral L.carrier S.carrier a F G z C.carrier -
          centerMatchedIntegral L.carrier S.carrier a F G z| ≤ Real.exp (-E) ∧
        centerChildPotential L.carrier S.carrier F G z C.carrier ≤ rho * centerPotential L.carrier F G z := by
    intro z _ hz
    have hlowerF : c₀ * U ≤ cellAverage L.carrier F z.1 := le_of_not_gt (not_or.mp hz).1
    have hlowerG : c₀ * V ≤ cellAverage L.carrier G z.2 := le_of_not_gt (not_or.mp hz).2
    have h := (OAI.Erdos3.CellRefinement.capped_center_alternatives_from_means_from_almost supply) B₀ L S hL hSpos hSwidth hSreg hSrank hfreq hlocalWidth
      hepsilon hp hD hR hH hSL hkappa hSB hrank hwidth A B F G origin z.1 z.2 hA hB hF hG
      hU hV hc₀ hK hlowerF hlowerG hparentF hparentG hM hMcap hMU hMV hSLmoment herror
      hSlog hcomplexity hprecision hcompare hW hWcap hQ hE ha m hm horder horders
    rcases h with hflat | ⟨C, hC, hCpos, hCwidth, herr, hpot⟩
    · exact Or.inl hflat
    · exact Or.inr ⟨C, ⟨hC, hCpos, hCwidth⟩, herr, hpot⟩
  obtain ⟨shape, active, hallowed, hterminal, hactive, hpotential, hintegral⟩ :=
    exists_center_refinement (B₀.carrier ×ˢ B₀.carrier) (B₀.carrier_nonempty.product B₀.carrier_nonempty)
      small Allowed C₀ hdefault (centerMatchedIntegral L.carrier S.carrier a F G)
      (centerPotential L.carrier F G)
      (fun z C => centerChildIntegral L.carrier S.carrier a F G z C.carrier)
      (fun z C => centerChildPotential L.carrier S.carrier F G z C.carrier)
      (Real.exp_nonneg _) (Real.exp_nonneg _) (by linarith) hrho1.le
      (fun z _ => centerPotential_nonneg L.carrier F G hF0 hG0 z) hmean hsmallMean hsmallCase hlargeCase
  refine ⟨shape, active, hallowed, hterminal, hactive, hpotential, ?_⟩
  rw [centerMatchedIntegral_mean] at hintegral
  have hmatch := (abs_le.mp hmatching).2
  linarith only [hmatch, hintegral]
end OAI.Erdos3.CellRefinement

namespace OAI.Erdos3.CellRefinement
variable {N : ℕ} [NeZero N]
theorem capped_parent_bound_of_children_from_means_from_almost (supply : Erdos142Almost.Statement)
    (B₀ L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank (localMomentGain (flatComparisonDelta epsilon)) p H Q E))
    (hLshape : Peeling.admissibleBohrShape B₀ scale extra minimumWidth L)
    (A B F G : ZMod N → ℝ) (origin : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) (hG : ∀ r, 0 ≤ G r ∧ G r ≤ 1)
    (hFsupport : ∀ r, r ∉ B₀.carrier → F r = 0)
    (hGsupport : ∀ r, r ∉ B₀.carrier → G r = 0)
    {U V M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hmeanF : (𝔼 r ∈ B₀.carrier, F r) = U) (hmeanG : (𝔼 r ∈ B₀.carrier, G r) = V)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMU : 1 ≤ M * (c₀ * U)) (hMV : 1 ≤ M * (c₀ * V))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M (flatComparisonDelta epsilon))).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ (localMomentGain (flatComparisonDelta epsilon)) / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : LocalMeans N P A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    {matchingError : ℝ}
    (hmatching : |bilinearIntegral B₀.carrier B₀.carrier (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G -
      parentTruncatedIntegral B₀.carrier B₀.carrier L.carrier S.carrier
        (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G| ≤ matchingError)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor (flatComparisonDelta epsilon) * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + (localMomentGain (flatComparisonDelta epsilon)) / 4) ^ (2 * m') ≤ ((localMomentGain (flatComparisonDelta epsilon)) / 64) / 2 * (1 + (localMomentGain (flatComparisonDelta epsilon)) / 2) ^ (2 * m'))
    {T : ℝ} (hT : 0 ≤ T)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T) :
    let rho := 1 - (localMomentGain (flatComparisonDelta epsilon)) / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
    bilinearIntegral B₀.carrier B₀.carrier
        (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G ≤
      (T * ((1 + rho) / 2) + Real.exp (-(D * p))) * (U * V) ^ (1 / 4 : ℝ) +
        Real.exp (-E) + matchingError := by
  intro rho
  obtain ⟨shape, active, hallowed, _, _, hpotential, hintegral⟩ :=
    (OAI.Erdos3.CellRefinement.exists_capped_parent_refinement_from_means_from_almost supply) B₀ L S hL hSpos hSwidth hSreg hSrank hfreq hlocalWidth
      hepsilon hp hD hR hH hSL hkappa hSB hrank hwidth hLshape A B F G origin hA hB hF hG
      hFsupport hGsupport hU hV hc₀ hK hmeanF hmeanG hfactor hparentF hparentG hM hMcap hMU hMV
      hSLmoment herror hSlog hcomplexity hprecision hcompare hW hWcap hQ hE ha hmatching
      m hm horder horders
  have h := parent_bound_of_selected_children (B₀.carrier ×ˢ B₀.carrier) L.carrier S.carrier
    (fun r => A r - (1 + epsilon) * B r) F G origin (fun z => (shape z).carrier) active hT hF hG
    (fun z hz _ => hchildren (shape z) (hallowed z hz).1) hpotential
    (by simpa only [add_assoc] using hintegral)
  nlinarith only [h]
end OAI.Erdos3.CellRefinement

namespace OAI.Erdos3.CellRefinement
variable {N : ℕ} [NeZero N]
theorem bilinear_refinement_step_from_means_from_almost (supply : Erdos142Almost.Statement)
    (B₀ L S : CyclicBohr.Set N) (hB₀ : B₀.IsRankRegular) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hscale : scale ≤ 1 / (100 * (2 * max B₀.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank (localMomentGain (flatComparisonDelta epsilon)) p H Q E))
    (hLshape : Peeling.admissibleBohrShape B₀ scale extra minimumWidth L)
    (A B F G : ZMod N → ℝ) (origin : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) (hG : ∀ r, 0 ≤ G r ∧ G r ≤ 1)
    (hFsupport : ∀ r, r ∉ B₀.carrier → F r = 0)
    (hGsupport : ∀ r, r ∉ B₀.carrier → G r = 0)
    {M K c₀ cutoff : ℝ} (hc₀ : 0 < c₀) (hK : 0 < K) (hcutoff : 0 < cutoff)
    (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMcutoff : 1 ≤ M * (c₀ * cutoff))
    (htiny : W * cutoff ^ (3 / 4 : ℝ) ≤ Real.exp (-(D * p)))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M (flatComparisonDelta epsilon))).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ (localMomentGain (flatComparisonDelta epsilon)) / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : LocalMeans N P A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    {matchingError : ℝ}
    (hmatching : ∀ f g : ZMod N → ℝ,
      (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      |bilinearIntegral B₀.carrier B₀.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g -
        parentTruncatedIntegral B₀.carrier B₀.carrier L.carrier S.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g| ≤ matchingError)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor (flatComparisonDelta epsilon) * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + (localMomentGain (flatComparisonDelta epsilon)) / 4) ^ (2 * m') ≤ ((localMomentGain (flatComparisonDelta epsilon)) / 64) / 2 * (1 + (localMomentGain (flatComparisonDelta epsilon)) / 2) ^ (2 * m'))
    {T : ℝ} (hT : 0 ≤ T)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T) :
    let rho := 1 - (localMomentGain (flatComparisonDelta epsilon)) / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
    let Phi := ((𝔼 r ∈ B₀.carrier, F r) * (𝔼 r ∈ B₀.carrier, G r)) ^ (1 / 4 : ℝ)
    bilinearIntegral B₀.carrier B₀.carrier
        (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G ≤
      (T * ((1 + rho) / 2) + Real.exp (-(D * p))) * Phi + Real.exp (-E) + matchingError +
        (W * (400 * (max B₀.rank 1 : ℕ) * (scale : ℝ))) *
          (((𝔼 r ∈ B₀.carrier, F r) + 𝔼 r ∈ B₀.carrier, G r) / (K * cutoff)) := by
  intro rho Phi
  have hgamma : 0 < (localMomentGain (flatComparisonDelta epsilon)) := localMomentGain_pos (flatComparisonDelta epsilon)
  have hgamma1 : (localMomentGain (flatComparisonDelta epsilon)) ≤ 1 := (localMomentGain_le_half (flatComparisonDelta epsilon)).trans (by norm_num)
  have hrho := (unbalanced_factor_bounds (M := K / c₀) hgamma hgamma1).1
  have hmatching0 : 0 ≤ matchingError := (abs_nonneg _).trans (hmatching F G hF hG)
  have hcapped : ∀ f g : ZMod N → ℝ,
      (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      (∀ r, r ∉ B₀.carrier → f r = 0) → (∀ r, r ∉ B₀.carrier → g r = 0) →
      cutoff ≤ (𝔼 r ∈ B₀.carrier, f r) → cutoff ≤ (𝔼 r ∈ B₀.carrier, g r) →
      (∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C → ∀ z,
        cellAverage C.carrier f z ≤ K * (𝔼 r ∈ B₀.carrier, f r)) →
      (∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C → ∀ z,
        cellAverage C.carrier g z ≤ K * (𝔼 r ∈ B₀.carrier, g r)) →
      bilinearIntegral B₀.carrier B₀.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g ≤
        (T * ((1 + rho) / 2) + Real.exp (-(D * p))) *
          ((𝔼 r ∈ B₀.carrier, f r) * (𝔼 r ∈ B₀.carrier, g r)) ^ (1 / 4 : ℝ) +
          (Real.exp (-E) + matchingError) := by
    intro f g hf hg hfs hgs hlu hlv hfcap hgcap
    have hMu : 1 ≤ M * (c₀ * (𝔼 r ∈ B₀.carrier, f r)) := hMcutoff.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlu hc₀.le) hM.le)
    have hMv : 1 ≤ M * (c₀ * (𝔼 r ∈ B₀.carrier, g r)) := hMcutoff.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlv hc₀.le) hM.le)
    have h := (OAI.Erdos3.CellRefinement.capped_parent_bound_of_children_from_means_from_almost supply) B₀ L S hL hSpos hSwidth hSreg hSrank
      hfreq hlocalWidth hepsilon hp hD hR hH hSL hkappa hSB hrank hwidth hLshape
      A B f g origin hA hB hf hg hfs hgs (hcutoff.trans_le hlu) (hcutoff.trans_le hlv)
      hc₀ hK.le rfl rfl hfactor hfcap hgcap hM hMcap hMu hMv hSLmoment herror hSlog
      hcomplexity hprecision hcompare hW hWcap hQ hE ha (hmatching f g hf hg)
      m hm horder horders hT hchildren
    simpa only [add_assoc] using h
  have h := bohr_parent_bound_from_capped B₀ hB₀ hscale extra minimumWidth hK hcutoff hKfactor
    hT (by linarith : 1 / 2 ≤ (1 + rho) / 2) (Real.exp_nonneg _) (by positivity) hW htiny
    (fun r => A r - (1 + epsilon) * B r) F G origin ha hF hG hFsupport hGsupport hchildren hcapped
  simpa only [add_assoc] using h
end OAI.Erdos3.CellRefinement

namespace OAI.Erdos3.CellRefinement
variable {N : ℕ} [NeZero N]
theorem normalized_bilinear_refinement_step_from_means_from_almost (supply : Erdos142Almost.Statement)
    (B₀ L S : CyclicBohr.Set N) (hB₀ : B₀.IsRankRegular) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hscale : scale ≤ 1 / (100 * (2 * max B₀.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank (localMomentGain (flatComparisonDelta epsilon)) p H Q E))
    (hLshape : Peeling.admissibleBohrShape B₀ scale extra minimumWidth L)
    (A B : ZMod N → ℝ)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    {M K c₀ cutoff : ℝ} (hc₀ : 0 < c₀) (hK : 0 < K) (hcutoff : 0 < cutoff)
    (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMcutoff : 1 ≤ M * (c₀ * cutoff))
    (htiny : W * cutoff ^ (3 / 4 : ℝ) ≤ Real.exp (-(D * p)))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M (flatComparisonDelta epsilon))).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ (localMomentGain (flatComparisonDelta epsilon)) / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : LocalMeans N P A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    {matchingError : ℝ}
    (hmatching : ∀ origin : ZMod N, ∀ f g : ZMod N → ℝ,
      (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      |bilinearIntegral B₀.carrier B₀.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g -
        parentTruncatedIntegral B₀.carrier B₀.carrier L.carrier S.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g| ≤ matchingError)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor (flatComparisonDelta epsilon) * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + (localMomentGain (flatComparisonDelta epsilon)) / 4) ^ (2 * m') ≤ ((localMomentGain (flatComparisonDelta epsilon)) / 64) / 2 * (1 + (localMomentGain (flatComparisonDelta epsilon)) / 2) ^ (2 * m'))
    {T : ℝ} (hT : 0 ≤ T)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T) :
    let rho := 1 - (localMomentGain (flatComparisonDelta epsilon)) / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
    CellBilinearBound B₀.carrier (fun r => A r - (1 + epsilon) * B r)
      (T * ((1 + rho) / 2) + Real.exp (-(D * p)) +
        (Real.exp (-E) + matchingError) / cutoff ^ 2 +
        2 * (W * (400 * (max B₀.rank 1 : ℕ) * (scale : ℝ))) / (K * cutoff ^ 3)) := by
  intro rho
  have hgamma : 0 < (localMomentGain (flatComparisonDelta epsilon)) := localMomentGain_pos (flatComparisonDelta epsilon)
  have hgamma1 : (localMomentGain (flatComparisonDelta epsilon)) ≤ 1 := (localMomentGain_le_half (flatComparisonDelta epsilon)).trans (by norm_num)
  have hrho := (unbalanced_factor_bounds (M := K / c₀) hgamma hgamma1).1
  have hmatching0 : 0 ≤ matchingError := (abs_nonneg _).trans
    (hmatching 0 (fun _ => 0) (fun _ => 0) (by intro r; norm_num) (by intro r; norm_num))
  apply cellBilinearBound_of_refinement B₀.carrier B₀.carrier_nonempty
    (fun r => A r - (1 + epsilon) * B r) hW
    (fun r => (le_abs_self _).trans (ha r)) hcutoff hK
    (mul_nonneg hT (by linarith : 0 ≤ (1 + rho) / 2))
    (add_nonneg (Real.exp_nonneg _) hmatching0) (by positivity) htiny
  intro origin f g hf hg hfs hgs _ _
  have h := (OAI.Erdos3.CellRefinement.bilinear_refinement_step_from_means_from_almost supply) B₀ L S hB₀ hL hSpos hSwidth hSreg hSrank
    hfreq hlocalWidth hepsilon hp hD hR hH hSL hkappa hscale hSB hrank hwidth hLshape
    A B f g origin hA hB hf hg hfs hgs hc₀ hK hcutoff hKfactor hfactor hM hMcap hMcutoff
    htiny hSLmoment herror hSlog hcomplexity hprecision hcompare hW hWcap hQ hE ha
    (hmatching origin) m hm horder horders hT hchildren
  simpa only [add_assoc] using h
end OAI.Erdos3.CellRefinement

namespace OAI.Erdos3.CellRefinement
variable {N : ℕ} [NeZero N]
theorem fixed_bilinear_refinement_step_from_means_from_almost (supply : Erdos142Almost.Statement)
    (B₀ : CyclicBohr.Set N) (hB₀ : B₀.IsRankRegular)
    (hBpos : 0 < B₀.radius) (hBwidth : B₀.radius ≤ 2) (hBrank : 1 ≤ B₀.rank)
    {p R H P W : ℝ} (hepsilon : 0 < epsilon) (hp : 512 ≤ p) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hBwide : Real.exp (-R) ≤ B₀.radius)
    (A B : ZMod N → ℝ)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p) (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp (p / 8))
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    (hcompare : LocalMeans N P A B)
    (hbudget : refinementComparisonBudget B₀.rank p R epsilon ≤ P)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + ((1 / 4 : ℝ) + 1) + Real.log 3) * p ≤
      ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor (flatComparisonDelta epsilon) * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + (localMomentGain (flatComparisonDelta epsilon)) / 4) ^ (2 * m') ≤ ((localMomentGain (flatComparisonDelta epsilon)) / 64) / 2 * (1 + (localMomentGain (flatComparisonDelta epsilon)) / 2) ^ (2 * m'))
    {T : ℝ} (hT : 0 ≤ T)
    (hchildren : ∀ C : CyclicBohr.Set N, C.IsRankRegular → 0 < C.radius →
      1 ≤ C.rank → C.rank ≤ B₀.rank + unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H →
      Real.exp (-(R + refinementRoundLoss B₀.rank p H epsilon)) ≤ C.radius → C.radius ≤ 2 →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T) :
    CellBilinearBound B₀.carrier (fun r => A r - (1 + epsilon) * B r)
      (refinementContraction epsilon * T + 4 * Real.exp (-p / 4)) := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let scale := localizedAverageScale B₀.rank W (Real.exp (-(3 * p)))
  obtain ⟨_, hscale, hscaleError, hscaleLog⟩ := fixed_refinement_scale_spec B₀.rank hp0 hW hWcap
  have hscaleLoss : 0 ≤ refinementScaleLoss B₀.rank p := by
    unfold refinementScaleLoss
    positivity
  obtain ⟨hRD, L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos, hSLwidth, hSwidth,
      hSrank, hLshape, hSB, hrank, hwidth, hSwide, hSL, hmoment, hkappa, herror, hmatching⟩ :=
    exists_refinement_matching_geometry B₀ hBpos hB₀ hBwidth hBrank
      (E := 2 * p) (J := 2 * p) (M := Real.exp p) (p := p) (R := R)
      (T := refinementScaleLoss B₀.rank p) hW hWcap (by positivity) (by positivity)
      (Real.exp_nonneg p) le_rfl hp1 hH (by positivity) hscaleLoss hR
      (flatComparisonDelta_spec hepsilon).1 hBwide hscaleLog
  simp only [refinementMatchingLoss_eq, refinementRoundLoss_eq] at hRD hLshape hwidth hSwide
  have hSrankEq : S.rank = B₀.rank := congrArg Finset.card (hSfreq.trans hLfreq)
  let w := B₀.radius * Real.exp (-refinementRoundLoss B₀.rank p H epsilon)
  have hwpos : 0 < w := mul_pos hBpos (Real.exp_pos _)
  have hround := two_le_refinementRoundLoss B₀.rank hp0 hH hepsilon
  have hexp : Real.exp (-refinementRoundLoss B₀.rank p H epsilon) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [Real.exp_neg]
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num)
          (show (2 : ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp 2])
  have hw1 : w ≤ 1 := by
    have h := mul_le_mul hBwidth hexp (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [w]
    linarith
  have hwlower : Real.exp (-(R + refinementRoundLoss B₀.rank p H epsilon)) ≤ w := by
    rw [neg_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hBwide (Real.exp_nonneg _)
  have hchild : ∀ C, Peeling.admissibleBohrShape B₀ scale (unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H) w C →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T := by
    apply admissible_child_bound_of_bounded_shapes B₀ hwpos hw1 (by omega)
    intro C hCreg hCpos hCrank hCsize hCwidth hCwide
    exact hchildren C hCreg hCpos hCrank hCsize (hwlower.trans hCwidth) hCwide
  have hbud := max_le_iff.mp hbudget
  have hcomplexity : 2 * (S.rank : ℝ) + p + ((1 / 4 : ℝ) + 2) * p +
      (R + refinementMatchingLoss B₀.rank p epsilon) + 1612 ≤ P := by
    simpa only [hSrankEq] using hbud.1
  have hprecision : ((1 / 4 : ℝ) + 2) * p + 2 + (S.rank : ℝ) *
      (R + refinementMatchingLoss B₀.rank p epsilon + 10) ≤ P := by
    simpa only [hSrankEq] using hbud.2
  have h := (OAI.Erdos3.CellRefinement.normalized_bilinear_refinement_step_from_means_from_almost supply) B₀ L S hB₀ hLreg hSpos hSwidth hSreg hSrank
    hSfreq hSLwidth hepsilon hp1 (by norm_num : (0 : ℝ) ≤ 1 / 4) hRD hH
    hSL hkappa hscale hSB hrank hwidth hLshape A B hA hB
    (by norm_num : (0 : ℝ) < 1 / 256) (by norm_num : (0 : ℝ) < 16)
    (Real.exp_pos (-p / 2)) fixed_refinement_thresholds.1 fixed_refinement_thresholds.2
    (Real.exp_pos p) le_rfl (refinement_cap_cutoff hp) (refinement_tiny_cutoff hWcap)
    hmoment herror hSwide hcomplexity hprecision hcompare hW hWcap (by positivity) (by positivity) ha
    (fun origin f g hf hg => hmatching (fun r => A (origin + r) - (1 + epsilon) * B (origin + r))
      f g (fun r => ha (origin + r)) hf hg) m hm horder horders hT hchild
  apply h.mono
  have herr := refinement_total_error hp0 hscaleError
  rw [← refinementContraction_eq]
  nlinarith only [herr]
end OAI.Erdos3.CellRefinement

namespace OAI.Erdos3.CellRefinement
variable {N : ℕ} [NeZero N]
theorem bohr_refinement_iteration_from_means_from_almost (supply : Erdos142Almost.Statement)
    (B₀ : CyclicBohr.Set N) (hB₀ : B₀.IsRankRegular)
    (hBpos : 0 < B₀.radius) (hBwidth : B₀.radius ≤ 2) (hBrank : 1 ≤ B₀.rank)
    {p R H P W : ℝ} (hepsilon : 0 < epsilon) (hp : 512 ≤ p) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hBwide : Real.exp (-R) ≤ B₀.radius) (n : ℕ)
    (A B : ZMod N → ℝ)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p) (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp (p / 8))
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    (hcompare : LocalMeans N P A B)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + ((1 / 4 : ℝ) + 1) + Real.log 3) * p ≤
      ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor (flatComparisonDelta epsilon) * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + (localMomentGain (flatComparisonDelta epsilon)) / 4) ^ (2 * m') ≤ ((localMomentGain (flatComparisonDelta epsilon)) / 64) / 2 * (1 + (localMomentGain (flatComparisonDelta epsilon)) / 2) ^ (2 * m'))
    (hbudget : let d := B₀.rank + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H
      let loss := refinementRoundLoss d p H epsilon
      refinementComparisonBudget d p (R + n * loss) epsilon ≤ P) :
    CellBilinearBound B₀.carrier (fun r => A r - (1 + epsilon) * B r)
      ((refinementContraction epsilon) ^ n * W +
        (4 * Real.exp (-p / 4)) / (1 - refinementContraction epsilon)) := by
  let extra := unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H
  let d := B₀.rank + n * extra
  let loss := refinementRoundLoss d p H epsilon
  let family : ℕ → CyclicBohr.Set N → Prop := fun j C =>
    C.IsRankRegular ∧ 0 < C.radius ∧ C.radius ≤ 2 ∧ 1 ≤ C.rank ∧
      C.rank ≤ B₀.rank + j * extra ∧ Real.exp (-(R + (j : ℝ) * loss)) ≤ C.radius
  have hp0 : 0 ≤ p := by linarith
  have hloss : 0 ≤ loss := (by linarith : (0 : ℝ) ≤ 2).trans
    (two_le_refinementRoundLoss d hp0 hH hepsilon)
  have hroot : family 0 B₀ := by
    refine ⟨hB₀, hBpos, hBwidth, hBrank, ?_, ?_⟩
    · simp
    · simpa only [Nat.cast_zero, zero_mul, add_zero] using hBwide
  apply finite_cell_refinement CyclicBohr.Set.carrier family
    (fun r => A r - (1 + epsilon) * B r) n hW
    (refinementContraction_bounds epsilon).1 (refinementContraction_bounds epsilon).2
    (by positivity) (fun r => (le_abs_self _).trans (ha r))
    (fun _ C _ => C.carrier_nonempty) ?_ B₀ hroot
  intro j hj T hT hchildren C hC
  obtain ⟨hCreg, hCpos, hCwidth, hCrank, hCsize, hCwide⟩ := hC
  have hjn : j ≤ n := Nat.le_of_lt hj
  have hjnR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
  have hCtotal : C.rank ≤ d := hCsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right extra hjn) _)
  have hCround : refinementRoundLoss C.rank p H epsilon ≤ loss :=
    refinementRoundLoss_mono_rank hCtotal p H epsilon
  have hRj : 0 ≤ R + (j : ℝ) * loss := by positivity
  have hRjn : R + (j : ℝ) * loss ≤ R + (n : ℝ) * loss := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hjnR hloss)
  have hCbudget : refinementComparisonBudget C.rank p (R + (j : ℝ) * loss) epsilon ≤ P :=
    (refinementComparisonBudget_mono hCtotal hp0 hRj hRjn hepsilon).trans hbudget
  apply (OAI.Erdos3.CellRefinement.fixed_bilinear_refinement_step_from_means_from_almost supply) C hCreg hCpos hCwidth hCrank hepsilon hp hRj hH hCwide
    A B hA hB hW hWcap ha hcompare hCbudget m hm horder horders hT
  intro D hDreg hDpos hDrank hDsize hDwide hDwidth
  apply hchildren D
  refine ⟨hDreg, hDpos, hDwidth, hDrank, ?_, ?_⟩
  · change D.rank ≤ C.rank + extra at hDsize
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hnext : R + (j : ℝ) * loss + refinementRoundLoss C.rank p H epsilon ≤
        R + ((j + 1 : ℕ) : ℝ) * loss := by
      push_cast
      nlinarith
    exact (Real.exp_le_exp.mpr (neg_le_neg hnext)).trans hDwide
end OAI.Erdos3.CellRefinement

namespace OAI.Erdos3.CellRefinement
variable {N : ℕ} [NeZero N]
theorem exists_quantitative_bohr_bound_from_means_from_almost (supply : Erdos142Almost.Statement) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (N : ℕ) [NeZero N] (B₀ : CyclicBohr.Set N) (p R P W : ℝ),
      B₀.IsRankRegular → 0 < B₀.radius → B₀.radius ≤ 2 → 1 ≤ B₀.rank →
      512 ≤ p → 32 / (1 - refinementContraction epsilon) ≤ p → 0 ≤ R →
      Real.exp (-R) ≤ B₀.radius →
      ∀ A B : ZMod N → ℝ,
      (∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p) → (∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p) →
      0 ≤ W → W ≤ Real.exp (p / 8) → (∀ r, |A r - (1 + epsilon) * B r| ≤ W) →
      LocalMeans N P A B →
      (let n := ⌈(p / 4) / (1 - refinementContraction epsilon)⌉₊
       let d := B₀.rank + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H
       let loss := refinementRoundLoss d p H epsilon
       refinementComparisonBudget d p (R + n * loss) epsilon ≤ P) →
      CellBilinearBound B₀.carrier (fun r => A r - (1 + epsilon) * B r)
        (2 * Real.exp (-p / 8)) := by
  obtain ⟨C, H, _, hH, hmoment⟩ :=
    exists_refinement_moment_orders (epsilon := epsilon) (D := 1 / 4) (by norm_num)
  refine ⟨H, hH, ?_⟩
  intro N hN B₀ p R P W hB₀ hBpos hBwidth hBrank hp hplarge hR hBwide
    A B hA hB hW hWcap ha hcompare hbudget
  obtain ⟨m, hm, _, horder, horders⟩ := hmoment p (by linarith)
  let rho := refinementContraction epsilon
  let n := ⌈(p / 4) / (1 - rho)⌉₊
  have hrho : 0 ≤ rho := (refinementContraction_bounds epsilon).1
  have hrho1 : rho < 1 := (refinementContraction_bounds epsilon).2
  have hgap : 0 < 1 - rho := by linarith
  have hdepth : p / 8 + p / 8 ≤ (1 - rho) * (n : ℝ) := by
    have h := (div_le_iff₀ hgap).mp (Nat.le_ceil ((p / 4) / (1 - rho)))
    dsimp only [n]
    nlinarith
  have hnoise : 4 * Real.exp (-p / 4) ≤ (1 - rho) * Real.exp (-(p / 8)) := by
    simpa only [neg_div] using refinement_error_small hgap hplarge
  have h := (OAI.Erdos3.CellRefinement.bohr_refinement_iteration_from_means_from_almost supply) B₀ hB₀ hBpos hBwidth hBrank
    hepsilon hp hR hH hBwide n A B hA hB hW hWcap ha hcompare m hm horder horders hbudget
  apply h.mono
  simpa only [neg_div] using refinement_coefficient_le hrho hrho1 hW hWcap hdepth hnoise
end OAI.Erdos3.CellRefinement

namespace OAI.Erdos3.CellRefinement
variable {N : ℕ} [NeZero N]
theorem exists_degree_one_bilinear_bound_from_means_from_almost (supply : Erdos142Almost.Statement) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
      ∀ A B : ZMod N → ℝ,
      (∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p) → (∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p) →
      LocalMeans N ((p + 2) ^ C) A B →
      ∀ f g : ZMod N → ℝ, (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      realBilinearAverage (fun r => A r - (1 + epsilon) * B r) f g ≤ Real.exp (-4 * p) := by
  obtain ⟨H, hH, hquant⟩ := (OAI.Erdos3.CellRefinement.exists_quantitative_bohr_bound_from_means_from_almost supply) hepsilon
  have hgap : 0 < 1 - refinementContraction epsilon := by
    linarith [(refinementContraction_bounds epsilon).2]
  have hinv : 0 ≤ 32 / (1 - refinementContraction epsilon) := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (512 + 32 / (1 - refinementContraction epsilon))
  have hK512 : 512 ≤ K := by
    have h : (512 : ℝ) ≤ K := by linarith
    exact_mod_cast h
  have hKgap : 32 / (1 - refinementContraction epsilon) ≤ (K : ℝ) := by linarith
  obtain ⟨C, hC, hcost⟩ := exists_rescaled_refinement_budget hepsilon hH K
  refine ⟨C, hC, ?_⟩
  intro N hN p hp A B hA hB hcompare f g hf hg
  have hp0 : 0 ≤ p := by linarith
  let q := (K : ℝ) * (p + 1)
  obtain ⟨hq512, hpq, hKq⟩ := refinement_enlargement_bounds hp0 hK512
  have hqgap : 32 / (1 - refinementContraction epsilon) ≤ q := hKgap.trans hKq
  have hAq : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp q := fun r =>
    ⟨(hA r).1, (hA r).2.trans (Real.exp_le_exp.mpr hpq)⟩
  have hBq : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp q := fun r =>
    ⟨(hB r).1, (hB r).2.trans (Real.exp_le_exp.mpr hpq)⟩
  have hWcap : 2 * Real.exp p ≤ Real.exp (q / 8) :=
    refinement_enlargement_amplitude hp0 (by omega)
  have ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ 2 * Real.exp p := fun r =>
    signed_comparison_amplitude (hA r) (hB r) hepsilon.le hepsilon1.le
  have hcell := hquant N CyclicBohr.Set.whole q 0 ((p + 2) ^ C) (2 * Real.exp p)
    CyclicBohr.Set.isRankRegular_whole (by norm_num) (by norm_num) (by norm_num)
    hq512 hqgap (by norm_num) (by norm_num) A B hAq hBq (by positivity) hWcap ha hcompare
    (by simpa only [CyclicBohr.Set.rank_whole, zero_add] using hcost p hp0)
  have hwhole : CellBilinearBound Finset.univ (fun r => A r - (1 + epsilon) * B r)
      (2 * Real.exp (-q / 8)) := by
    simpa only [CyclicBohr.Set.carrier_whole] using hcell
  exact (realBilinearAverage_le_of_cellBilinearBound (by positivity) hwhole f g hf hg).trans
    (refinement_enlargement_error hp0 (by omega))
end OAI.Erdos3.CellRefinement

namespace Erdos142Bohr
variable {N : ℕ} [NeZero N]
theorem bilinear_from_almost (supply : Erdos142Almost.Statement) : Statement := by
  intro ε he
  obtain ⟨C,hC,go⟩ := (OAI.Erdos3.CellRefinement.exists_degree_one_bilinear_bound_from_means_from_almost supply) he.1 he.2
  refine ⟨C,hC,?_⟩
  intro N _ p hp f g hf hg P means
  apply go N p hp f g hf hg
  intro S hreg hr A E R hA hE hR H hw hc he z
  let D := fun (r : ℝ) => Finset.univ.filter (fun x : ZMod N => ∀ i ∈ S.frequencies, ‖1-(AddChar.zmodAddEquiv i x : ℂ)‖ ≤ r)
  have hcar : D S.radius = S.carrier := by ext x; rw [CyclicBohr.Set.mem_carrier]; simp only [D,Finset.mem_filter,Finset.mem_univ,true_and,CyclicBohr.character]
  have hscale (a : ℝ≥0) : D ((a:ℝ)*S.radius) = (S.ndilate a).carrier := by
    ext x; simp only [D,CyclicBohr.Set.carrier,Finset.mem_filter,Finset.mem_univ,true_and,CyclicBohr.Set.ndilate,CyclicBohr.Set.dilate,CyclicBohr.character, abs_of_nonneg a.coe_nonneg]
  have reg : ∀ h : ℝ≥0, h ≤ 1/(100*((2*max S.frequencies.card 1:ℕ):ℝ≥0)) → (1-100*((2*max S.frequencies.card 1:ℕ):ℝ)*h)*(D S.radius).card ≤ ((D (((1-h:ℝ≥0):ℝ)*S.radius)).card:ℝ) ∧ ((D (((1+h:ℝ≥0):ℝ)*S.radius)).card:ℝ) ≤ (1+100*((2*max S.frequencies.card 1:ℕ):ℝ)*h)*(D S.radius).card := by
    intro h hh; rw [hcar,hscale,hscale]; exact hreg h hh
  have h := means S.frequencies S.radius S.radius_nonneg hr reg A E R hA hE hR H hw hc he z
  change (𝔼 x ∈ D S.radius, 𝔼 y ∈ D S.radius, (f (z+x+y)-g (z+x+y))) ≤ _ at h
  rwa [hcar] at h
end Erdos142Bohr
end

#print axioms Erdos142Bohr.bilinear_from_almost
