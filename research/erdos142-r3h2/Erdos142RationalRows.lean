import RationalLifting

/-!
# Periodicity for triangular polynomial rows

Thomas Fredrickson (@thomasfredrickson) with Codex. The triangular slot and
patch-kernel definitions are from OpenAI's Progressions development at
3344da59991ed94f9ba711217b29c1d760badfa6 via Erdos142SparseDescent.
-/
namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

abbrev IntegerRows (d : ℕ) := (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℤ

noncomputable def rowAt {d : ℕ} (R : IntegerRows d) (i : Fin d) (n : ℕ) (b : Fin i.val → ℤ) : ℤ :=
  MvPolynomial.eval (Sum.elim (fun _ => (n : ℤ)) b) (R i)

private theorem eval_congruent {ι : Type*} {u v : ι → ℤ} {M : ℤ}
    (huv : ∀ i, u i ≡ v i [ZMOD M]) (P : MvPolynomial ι ℤ) :
    MvPolynomial.eval u P ≡ MvPolynomial.eval v P [ZMOD M] := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f i hf => simpa only [map_mul,MvPolynomial.eval_X] using hf.mul (huv i)

/-- Starting with the integer slots b at n, choose the slots at m in increasing
order so that the rational model has the same residuals. Exact divisibility
of each division is proved separately. -/
private noncomputable def transportRows {d : ℕ} (R : IntegerRows d) (q n m : ℕ)
    (b : Fin d → ℤ) (i : Fin d) : ℤ :=
  b i + (rowAt R i m (fun k => transportRows R q n m b (earlierSlot i k)) -
    rowAt R i n (fun k => b (earlierSlot i k))) / (q : ℤ)
termination_by i.val
decreasing_by exact k.isLt

private theorem transportRows_spec {d q n m : ℕ} (hq : 0 < q)
    (R : IntegerRows d) (b : Fin d → ℤ) (hnm : (q : ℤ)^d ∣ (m : ℤ)-n) (i : Fin d) :
    let c := transportRows R q n m b
    (q : ℤ)^(d-1-i.val) ∣ c i-b i ∧
    (q : ℤ)*(c i-b i) = rowAt R i m (fun k => c (earlierSlot i k)) -
      rowAt R i n (fun k => b (earlierSlot i k)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let c := transportRows R q n m b
    let M := (q : ℤ)^(d-i.val)
    have heval : M ∣ rowAt R i m (fun k => c (earlierSlot i k)) -
        rowAt R i n (fun k => b (earlierSlot i k)) := by
      apply Int.modEq_iff_dvd.mp
      apply eval_congruent (P := R i)
      intro v
      apply Int.modEq_iff_dvd.mpr
      cases v with
      | inl _ => exact (pow_dvd_pow (q : ℤ) (by omega : d-i.val ≤ d)).trans hnm
      | inr k =>
        have hk : earlierSlot i k < i := k.isLt
        exact (pow_dvd_pow (q : ℤ) (by change d-i.val ≤ d-1-k.val; have := k.isLt; omega)).trans
          (ih (earlierSlot i k) hk).1
    obtain ⟨z,hz⟩ := heval
    have heq : d-i.val = (d-1-i.val)+1 := by have := i.isLt; omega
    have he : M*z = (((q : ℤ)^(d-1-i.val))*z)*q := by
      dsimp [M]; rw [heq,pow_succ]; ring
    have hc : c i = b i + (q : ℤ)^(d-1-i.val)*z := by
      change transportRows R q n m b i = _
      rw [transportRows]
      change b i + (rowAt R i m (fun k => c (earlierSlot i k)) -
        rowAt R i n (fun k => b (earlierSlot i k))) / q = _
      rw [hz,he,Int.mul_ediv_cancel _ (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)]
    change _ ∣ c i-b i ∧ _*(c i-b i) = _
    rw [hc,hz,he]
    constructor
    · exact ⟨z,by ring⟩
    · ring

/-- The comparison model only uses centers at integer slots. Evaluating its
rows on floors gives a triangular extension to real arguments. -/
noncomputable def rationalRowSlots {d : ℕ} (R : IntegerRows d) (q n : ℕ)
    (θ : Fin d → ℝ) : TriangularSlots d where
  center x i := θ i + (rowAt R i n (fun k => ⌊x (earlierSlot i k)⌋) : ℝ)/q
  lower i x y h := by
    congr 2
    exact congrArg (fun a : Fin i.val → ℤ => (rowAt R i n a : ℝ)) (funext fun k => congrArg Int.floor (h _ k.isLt))

private theorem row_residuals_match {d q n m : ℕ} (hq : 0 < q)
    (θ : Fin d → ℝ) (R : IntegerRows d) (hnm : (q : ℤ)^d ∣ (m : ℤ)-n) (b : Fin d → ℤ) :
    (rationalRowSlots R q n θ).residual b =
      (rationalRowSlots R q m θ).residual (transportRows R q n m b) := by
  funext i
  let c := transportRows R q n m b
  have H := (transportRows_spec hq R b hnm i).2
  have H' : (q : ℝ)*((c i : ℝ)-(b i : ℝ)) =
      (rowAt R i m (fun k => c (earlierSlot i k)) : ℝ) -
      (rowAt R i n (fun k => b (earlierSlot i k)) : ℝ) := by exact_mod_cast H
  simp only [TriangularSlots.residual, rationalRowSlots,Int.floor_intCast]
  change (b i : ℝ) - (θ i + _ / q) = (c i : ℝ) - (θ i + _ / q)
  field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne']
  linarith

/-- Every triangular system of integer-polynomial rows divided by q (with
arbitrary real constant offsets) has period q^d after summing the kernel.
Earlier rows may enter later ones nonlinearly. -/
theorem rational_rows_periodic {d q n m : ℕ} (hq : 0 < q)
    (θ : Fin d → ℝ) (R : IntegerRows d) (K : PatchKernel d)
    (hnm : n ≡ m [MOD q^d]) :
    (rationalRowSlots R q n θ).patchValue K = (rationalRowSlots R q m θ).patchValue K := by
  have dir (x y : ℕ) (hxy : x ≡ y [MOD q^d]) :
      (rationalRowSlots R q x θ).patchValue K ≤ (rationalRowSlots R q y θ).patchValue K := by
    let U := rationalRowSlots R q x θ
    let V := rationalRowSlots R q y θ
    have hdiv : (q : ℤ)^d ∣ (y : ℤ)-x := by
      simpa only [Nat.cast_pow] using Int.modEq_iff_dvd.mp ((Int.natCast_modEq_iff).mpr hxy)
    by_cases hc : ∃ b, K.value (U.residual b) ≠ 0
    · obtain ⟨b,hb⟩ := hc
      have hm := row_residuals_match hq θ R hdiv b
      change U.residual b = V.residual _ at hm
      have hb' := hb
      rw [hm] at hb'
      change U.patchValue K ≤ V.patchValue K
      rw [U.patchValue_eq_of_nonzero K hb,V.patchValue_eq_of_nonzero K hb',hm]
    · change U.patchValue K ≤ V.patchValue K
      rw [U.patchValue_eq_zero K (by simpa using hc)]
      exact (V.patchValue_mem_Icc K).1
  exact le_antisymm (dir n m hnm) (dir m n hnm.symm)

/-- The input may differ from the rational triangular model. The error at
each time must bound every lattice residual, while only its mean weighted
by the kernel Lipschitz constant enters the score budget. -/
theorem rational_rows_lift {s d d₀ N q : ℕ} {p a Λ : ℝ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hq : 0 < q) (hqsize : ((q^d : ℕ) : ℝ) ≤ Real.exp ((p+2)^2))
    (hN : Real.exp ((p+2)^3) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s d)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (θ : Fin d → ℝ) (R : IntegerRows d) (δ : Fin N → ℝ) (hδ : ∀ t, 0 ≤ δ t)
    (hrows : ∀ (t : Fin N) (b : Fin d → ℤ) (i : Fin d),
      dist ((A.form.slots (fun _ => (t.val : ℝ))).center (fun j => (b j : ℝ)) i)
        (θ i + (rowAt R i t.val (fun k => b (earlierSlot i k)) : ℝ)/q) ≤ δ t)
    (herr : (𝔼 t : Fin N, (A.kernel.lip : ℝ)*δ t) ≤ Real.exp (-p)/8) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+2)^3) := by
  let v (n : ℕ) := (rationalRowSlots R q n θ).patchValue A.kernel
  apply periodic_approximation_lift hp ha habs (pow_pos hq d) hqsize hN f hf hfree A hscore v
    (fun n _ => TriangularSlots.patchValue_mem_Icc _ _)
  apply le_trans (Finset.expect_le_expect _) herr
  intro t _
  have hpmod : v (t.val % q^d) = v t.val :=
    rational_rows_periodic hq θ R A.kernel (Nat.mod_modEq _ _)
  rw [hpmod]
  apply patchValue_dist_of_residual_equiv _ _ _ (Equiv.refl _) (hδ t)
  intro b
  apply (dist_pi_le_iff (hδ t)).mpr
  intro i
  simpa only [Equiv.refl_apply,TriangularSlots.residual,rationalRowSlots,Int.floor_intCast,
    dist_sub_left] using hrows t b i

end Erdos142Lifting
