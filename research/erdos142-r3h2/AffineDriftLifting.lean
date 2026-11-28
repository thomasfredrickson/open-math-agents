import Erdos142RationalRows

/-!
# Lifting on long boxes with bounded drift along a common step

Thomas Fredrickson (@thomasfredrickson) with Codex. Uses OpenAI's progression
partitions and linear interval inverse from Progressions, pinned at
3344da59991ed94f9ba711217b29c1d760badfa6, via Erdos142SparseDescent.
-/
namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

/-- A small change per step of an arithmetic progression pays for a slice of
positive relative length, uniformly in the physical box. The rank of the input
and the variation between different residues are unrestricted. -/
theorem progression_drift_lift {s d d₀ N q : ℕ} {p a Λ : ℝ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hq : 0 < q) (hqsize : (q : ℝ) ≤ Real.exp ((p+2)^2))
    (hN : Real.exp ((p+2)^3) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s d)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (hstep : ∀ n : ℕ, n+q < N →
      dist (A.value (fun _ => ((n+q : ℕ) : ℝ))) (A.value (fun _ => (n : ℝ))) ≤
        Real.exp (2*p) / N) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+2)^3) := by
  let v (n : ℕ) := A.value (fun _ => (n : ℝ))
  let t := 3*p+3
  let H := ⌊(N : ℝ) / Real.exp t⌋₊ + 1
  have hH : 0 < H := Nat.succ_pos _
  have hn : (0:ℝ) < N := (Real.exp_pos _).trans_le hN
  let P := FiniteProgressionPartition.blocks N q H hq hH
  have hHs : (N : ℝ) / Real.exp t < H := by
    simpa only [H, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((N : ℝ) / Real.exp t)
  have hquot : ((N / H : ℕ) : ℝ) ≤ Real.exp t := by
    have hmul : (N : ℝ) < (H : ℝ)*Real.exp t := (div_lt_iff₀ (Real.exp_pos _)).mp hHs
    have hdiv : ((N / H : ℕ) : ℝ) * H ≤ N := by exact_mod_cast Nat.div_mul_le_self N H
    exact (le_of_mul_le_mul_right (by nlinarith only [hmul, hdiv] :
      ((N / H : ℕ) : ℝ)*H ≤ Real.exp t * H) (Nat.cast_pos.mpr hH))
  let r := (p+2)^2+1
  have hcount : (Fintype.card P.Label : ℝ) ≤ Real.exp r := by
    have h : Fintype.card P.Label ≤ N / H + q := progressionBlock_label_count N q H
    have hh : (Fintype.card P.Label : ℝ) ≤ ((N/H : ℕ) : ℝ) + q := by exact_mod_cast h
    have ht : t ≤ (p+2)^2 := by dsimp [t]; nlinarith [sq_nonneg p]
    have he := Real.exp_le_exp.mpr ht
    have he1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos ((p+2)^2)).le
    rw [← Real.exp_add] at he1
    dsimp [r]
    linarith
  have hcost : (p+3)^2+(r+p+2) ≤ (p+2)^3 := by
    dsimp [r]
    nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg p) (show 0 ≤ p by linarith)]
  have hfar (b k : ℕ) (hk : b+q*k < N) :
      dist (v (b+q*k)) (v b) ≤ (k:ℝ) * (Real.exp (2*p) / N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc] at hk ⊢
      have h := dist_triangle (v (b+q*k+q)) (v (b+q*k)) (v b)
      have h1 := hstep (b+q*k) hk
      change dist (v _) (v _) ≤ _ at h1
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have hblock (i : P.Label) (k : Fin (P.length i)) :
      dist (v (P.point i k).val) (v (P.start i)) ≤ Real.exp (-p)/8 := by
    have hk : k.val < H := k.isLt.trans_le (truncatedProgressionLength_le _ _ _ _)
    have hk' : (k.val : ℝ) ≤ (N : ℝ) / Real.exp t := by
      exact (show (k.val : ℝ) ≤ (⌊(N : ℝ) / Real.exp t⌋₊ : ℝ) by
        exact_mod_cast (show k.val ≤ ⌊(N : ℝ) / Real.exp t⌋₊ by omega)).trans
        (Nat.floor_le (by positivity))
    rw [P.point_val]
    have he : P.step i = q := rfl
    rw [he]
    have h := (hfar (P.start i) k.val (he ▸ P.point_lt i k.isLt)).trans
      (mul_le_mul_of_nonneg_right hk' (by positivity))
    have hid : ((N : ℝ)/Real.exp t) * (Real.exp (2*p)/N) = Real.exp (-p-3) := by
      rw [show -p-3 = 2*p-t by dsimp [t]; ring, Real.exp_sub]
      field_simp
    rw [hid] at h
    have h8 : (8:ℝ) ≤ Real.exp 3 := by
      rw [show (3:ℝ) = 1+1+1 by norm_num, Real.exp_add, Real.exp_add]
      have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      calc
        (8:ℝ) = (2*2)*2 := by norm_num
        _ ≤ _ := mul_le_mul (mul_le_mul h2 h2 (by norm_num) (Real.exp_pos _).le)
          h2 (by norm_num) (by positivity)
    apply h.trans
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h8
  let : NeZero N := ⟨by exact_mod_cast hn.ne'⟩
  apply (partition_approximation_lift hp ha (show 0 ≤ r by dsimp [r]; positivity)
    habs P hcount ((Real.exp_le_exp.mpr hcost).trans hN) f hf hfree A hscore
    (fun i => v (P.start i)) (fun i => A.value_mem_Icc _) ?_).mono le_rfl hcost
  calc
    _ ≤ 𝔼 _j : Fin N, Real.exp (-p)/8 := by
      apply Finset.expect_le_expect
      intro j _
      obtain ⟨⟨i,k⟩,rfl⟩ := P.equiv.surjective j
      change dist (v (P.point i k).val) (v (P.start (P.cell (P.point i k)))) ≤ _
      rw [P.cell_point]
      exact hblock i k
    _ = _ := by simp

private theorem kernel_lip_le_exp {s d : ℕ} (A : PolynomialPatch (Fin 1) s d) {p : ℝ}
    (h : relativePatchComplexity A ≤ p) : (A.kernel.lip : ℝ) ≤ Real.exp p := by
  have hlog : Real.log (1+(A.kernel.lip:ℝ)) ≤ p := by
    unfold relativePatchComplexity at h
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity)] at he
  linarith

/-- The rational approximation is required only at scale exp(p)/N. The phase
can make many complete turns across the original box. -/
theorem rank_one_affine_detuned_lift {s d₀ N q : ℕ} {p a Λ α θ : ℝ} {m : ℤ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hq : 0 < q) (hqsize : (q : ℝ) ≤ Real.exp ((p+2)^2))
    (hN : Real.exp ((p+2)^3) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s 1) (hcomp : relativePatchComplexity A ≤ p)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (hcenter : ∀ n < N, singleSlotCenter A n = θ + n*α)
    (hdetune : |(q:ℝ)*α-m| ≤ Real.exp p / N) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+2)^3) := by
  apply progression_drift_lift hp ha habs hq hqsize hN f hf hfree A hscore
  intro n hnq
  let x := θ + n*α
  have hn0 := rank_one_value_dist A n x 0
  rw [hcenter n (by omega)] at hn0
  have hx : A.value (fun _ => (n : ℝ)) = (scalarSlots x).patchValue A.kernel := by
    apply dist_le_zero.mp
    simpa only [x, Int.cast_zero,sub_self,sub_zero,abs_zero,mul_zero] using hn0
  rw [hx]
  have hz := rank_one_value_dist A (n+q) x m
  rw [hcenter (n+q) hnq, Nat.cast_add,
    show θ + ((n:ℝ)+q)*α - x = q*α by dsimp [x]; ring] at hz
  rw [Nat.cast_add]
  apply hz.trans
  have hh := mul_le_mul (kernel_lip_le_exp A hcomp) hdetune (abs_nonneg _) (Real.exp_pos _).le
  simpa only [show 2*p = p+p by ring, Real.exp_add, mul_div_assoc] using hh

/-- An affine phase with a biased unweighted harmonic has a long slice at the
full absolute target. The score and the harmonic bias are separate inputs. -/
theorem rank_one_affine_biased_lift {s d₀ N q : ℕ} {p a Λ α θ : ℝ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hq : 0 < q) (hqsize : (q : ℝ) ≤ Real.exp ((p+2)^2))
    (hN : Real.exp ((p+2)^3) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s 1) (hcomp : relativePatchComplexity A ≤ p)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (hcenter : ∀ n < N, singleSlotCenter A n = θ + n*α)
    (hbias : Real.exp (-p)*N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      CircleFourier.character ((((x : ℝ)*(q*α)+q*θ) : ℝ) : CircleFourier.Circle)‖) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+2)^3) := by
  have hn : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
  have hinv := linear_interval_inverse 0 N (q*α) (q*θ)
    (mul_pos (Real.exp_pos _) hn) hbias
  rw [CircleFourier.integerDistance_coe] at hinv
  apply rank_one_affine_detuned_lift hp ha habs hq hqsize hN f hf hfree A hcomp hscore hcenter
    (m := round (q*α))
  apply hinv.trans
  rw [Real.exp_neg]
  have he := Real.exp_pos p
  field_simp
  nlinarith

/-- Nonlinear dependence of later slots on earlier ones is allowed. The
integer-polynomial rows have denominator q, while their real offsets may vary
with the physical point. Over one period of the rational part the offsets
may drift by exp(p)/N in each coordinate. -/
theorem moving_rational_rows_lift {s d d₀ N q : ℕ} {p a Λ : ℝ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hq : 0 < q) (hqsize : ((q^d : ℕ) : ℝ) ≤ Real.exp ((p+2)^2))
    (hN : Real.exp ((p+2)^3) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s d) (hcomp : relativePatchComplexity A ≤ p)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (R : IntegerRows d) (θ : ℕ → Fin d → ℝ)
    (hrows : ∀ n < N, ∀ (b : Fin d → ℤ) (i : Fin d),
      (A.form.slots (fun _ => (n : ℝ))).center (fun j => (b j : ℝ)) i =
        θ n i + (rowAt R i n (fun k => b (earlierSlot i k)) : ℝ)/q)
    (hθ : ∀ n : ℕ, n+q^d < N → ∀ i, dist (θ (n+q^d) i) (θ n i) ≤ Real.exp p / N) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+2)^3) := by
  let v (n : ℕ) (c : Fin d → ℝ) := (rationalRowSlots R q n c).patchValue A.kernel
  have heq (n : ℕ) (hn : n < N) : A.value (fun _ => (n:ℝ)) = v n (θ n) := by
    apply dist_le_zero.mp
    change dist ((A.form.slots (fun _ => (n:ℝ))).patchValue A.kernel)
      ((rationalRowSlots R q n (θ n)).patchValue A.kernel) ≤ 0
    simpa only [mul_zero] using (patchValue_dist_of_residual_equiv
      (A.form.slots (fun _ => (n:ℝ))) (rationalRowSlots R q n (θ n)) A.kernel
      (Equiv.refl _) (le_refl (0:ℝ)) (by
        intro b
        apply (dist_pi_le_iff (le_refl (0:ℝ))).mpr
        intro i
        simp only [TriangularSlots.residual,Equiv.refl_apply,rationalRowSlots,Int.floor_intCast,
          hrows n hn,dist_self,le_refl]))
  apply progression_drift_lift hp ha habs (pow_pos hq d) hqsize hN f hf hfree A hscore
  intro n hn
  rw [heq _ hn, heq n (by omega)]
  have hperiod : v (n+q^d) (θ (n+q^d)) = v n (θ (n+q^d)) :=
    rational_rows_periodic hq _ R A.kernel (by simp [Nat.ModEq])
  rw [hperiod]
  have hδ : 0 ≤ Real.exp p / N := by positivity
  have hd : dist (v n (θ (n+q^d))) (v n (θ n)) ≤ (A.kernel.lip:ℝ)*(Real.exp p/N) := by
    apply patchValue_dist_of_residual_equiv _ _ _ (Equiv.refl _) hδ
    intro b
    apply (dist_pi_le_iff hδ).mpr
    intro i
    simpa only [TriangularSlots.residual,Equiv.refl_apply,rationalRowSlots,dist_sub_left,
      Int.floor_intCast,dist_add_right] using hθ n hn i
  apply hd.trans
  have hh := mul_le_mul_of_nonneg_right (kernel_lip_le_exp A hcomp) hδ
  simpa only [show 2*p = p+p by ring, Real.exp_add, mul_div_assoc] using hh

end Erdos142Lifting
