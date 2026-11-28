import Erdos142SparseDescent

/-!
# One-coordinate lifting on progression partitions

Thomas Fredrickson (@thomasfredrickson) with Codex. Uses the polynomial patches,
progression partitions and absolute rule of OpenAI's Progressions development,
commit 3344da59991ed94f9ba711217b29c1d760badfa6, as adapted in
Erdos142SparseDescent, and the one-coordinate prime-block lift from that file.
-/
namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

private theorem fin_one_expect (N : ℕ) (g : (Fin 1 → ℤ) → ℝ) :
    (𝔼 x ∈ integerBox (fun _ : Fin 1 => N), g x) =
      𝔼 j : Fin N, g (fun _ => (j.val : ℤ)) := by
  rw [fin_one_box_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => g (fun _ => (j : ℤ)))]

/-- An average absolute error of at most one eighth of the score suffices.
The label count is paid for in the length exponent. The returned patch
has the rank bound and the full target of the absolute rule. -/
theorem partition_approximation_lift {s d d₀ N : ℕ} {p a Λ r : ℝ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (P : FiniteProgressionPartition N) (hcount : (Fintype.card P.Label : ℝ) ≤ Real.exp r)
    (hN : Real.exp ((p+3)^2 + (r+p+2)) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s d)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (w : P.Label → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (herr : (𝔼 j : Fin N,
      dist (A.value (fun _ => (j.val : ℝ))) (w (P.cell j))) ≤ Real.exp (-p) / 8) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+3)^2 + (r+p+2)) := by
  let u := r+p+2
  let W := (p+3)^2
  have hn : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
  let : NeZero N := ⟨by exact_mod_cast hn.ne'⟩
  let F (j : ℕ) := f (fun _ => (j : ℤ))
  let B (j : Fin N) := A.value (fun _ => (j.val : ℝ))
  have hF (j : Fin N) : F j.val ∈ Set.Icc (0 : ℝ) 1 :=
    hf _ ((mem_integerBox _ _).mpr (fun _ => ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩))
  have hscore₁ : Real.exp (-p) ≤ 𝔼 j : Fin N, (F j.val-a)*B j := by
    unfold relativePatchBoxScore at hscore
    rw [fin_one_expect] at hscore
    simpa only [Int.cast_natCast] using hscore
  let g (j : Fin N) := (F j.val-a)*w (P.cell j)
  have hscore₂ : 7 * Real.exp (-p) / 8 ≤ 𝔼 j : Fin N, g j := by
    have he : (𝔼 j : Fin N, (F j.val-a)*B j) ≤
        𝔼 j : Fin N, (g j + dist (B j) (w (P.cell j))) :=
      Finset.expect_le_expect fun j _ => weighted_score_le_of_close (hF j) ha le_rfl
    rw [Finset.expect_add_distrib] at he
    change (𝔼 j : Fin N, dist (B j) (w (P.cell j))) ≤ _ at herr
    linarith
  have hgle (j : Fin N) : g j ≤ 1 := by
    have h₁ : F j.val-a ≤ 1 := by linarith [(hF j).2, ha.1]
    exact (mul_le_mul_of_nonneg_right h₁ (hw _).1).trans (by simpa using (hw (P.cell j)).2)
  have h₁ : Real.exp (-(p+1)) ≤ Real.exp (-p)/2 := by
    have h := Real.add_one_le_exp (1:ℝ)
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(p+1))).le
    rw [← Real.exp_add, show -(p+1)+1 = -p by ring] at hh
    linarith
  have h₂ : Real.exp (-(p+2)) ≤ Real.exp (-p)/4 := by
    have h := Real.add_one_le_exp (1:ℝ)
    have htwo : (4:ℝ) ≤ Real.exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [sq_nonneg (Real.exp 1-2)]
    have hh := mul_le_mul_of_nonneg_left htwo (Real.exp_pos (-(p+2))).le
    rw [← Real.exp_add, show -(p+2)+2 = -p by ring] at hh
    linarith
  have hbudget : (Fintype.card P.Label : ℝ) * (Real.exp (-u)*N) / Fintype.card (Fin N) +
      Real.exp (-(p+1)) < 7 * Real.exp (-p) / 8 := by
    rw [Fintype.card_fin, ← mul_assoc, mul_div_cancel_right₀ _ hn.ne']
    have h := mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-u)).le
    rw [← Real.exp_add, show r + -u = -(p+2) by dsimp [u]; ring] at h
    linarith [Real.exp_pos (-p)]
  obtain ⟨i, hlen, hcell⟩ := exists_large_cell_score P.cell g
    (L := Real.exp (-u)*N) (by positivity) (Real.exp_pos _).le hgle hscore₂ hbudget
  rw [P.card_cell] at hlen
  let S : ResidueBoxSlice (fun _ : Fin 1 => N) (P.step i) :=
    { start := fun _ => P.start i, length := fun _ => P.length i
      inside := fun _ _ hj => P.point_lt i hj }
  have hlength : Real.exp W ≤ (P.length i : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hN (Real.exp_pos (-u)).le
    rw [← Real.exp_add, show -u+((p+3)^2+(r+p+2)) = W by dsimp [u,W]; ring] at hh
    exact hh.trans hlen
  let : NeZero (P.length i) := ⟨by exact_mod_cast ((Real.exp_pos _).trans_le hlength).ne'⟩
  have hconst : (𝔼 j ∈ partitionCell P.cell i, g j) =
      𝔼 j ∈ partitionCell P.cell i, (F j.val-a)*w i := by
    apply Finset.expect_congr rfl
    intro j hj
    simp only [g, (mem_partitionCell _ _ _).mp hj]
  rw [hconst, P.expect_cell i (fun n => (F n-a)*w i),
    ← Finset.expect_mul, Finset.expect_sub_distrib] at hcell
  simp only [Finset.expect_const Finset.univ_nonempty] at hcell
  have hpos : 0 ≤ (𝔼 j : Fin (P.length i), F (P.start i + P.step i * j.val)) - a := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h.le (hw i).1, Real.exp_pos (-(p+1))]
  have hm : a + Real.exp (-(p+1)) ≤
      𝔼 x ∈ integerBox (fun _ : Fin 1 => P.length i), S.integerPullback f x := by
    rw [fin_one_expect]
    have hbound := mul_le_mul_of_nonneg_left (hw i).2 hpos
    change a + _ ≤ 𝔼 j : Fin (P.length i),
      f (fun _ => ((P.start i : ℕ) : ℤ) + ((P.step i : ℕ) : ℤ) * (j.val : ℤ))
    simp only [mul_one] at hbound
    dsimp only [F] at hbound hcell
    push_cast at hbound hcell
    linarith
  have hout := fin_one_prime_block_lift (s := s) (p := p+1) (by linarith) ha.1
    (habs.mono (by linarith)) (N := P.length i)
    (by simpa only [show p+1+2 = p+3 by ring] using hlength) (S.integerPullback f)
    (S.pullback_mem_Icc hf) (S.pullback_apFree (P.step_pos i) hfree) hm
  have hfinal := hout.comp S (P.step_pos i) (show 0 ≤ u by dsimp [u]; linarith)
    (fun _ => hlen)
  simpa only [show u+(p+1+2)^2 = (p+3)^2+(r+p+2) by dsimp [u]; ring] using hfinal

end Erdos142Lifting

namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

/-- The full target holds for every rank whose values are close in mean to
a bounded-period function. The period may grow exponentially in the stated
quadratic budget. -/
theorem periodic_approximation_lift {s d d₀ N q : ℕ} {p a Λ : ℝ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hq : 0 < q) (hqsize : (q : ℝ) ≤ Real.exp ((p+2)^2))
    (hN : Real.exp ((p+2)^3) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s d)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (v : ℕ → ℝ) (hv : ∀ i < q, v i ∈ Set.Icc (0 : ℝ) 1)
    (herr : (𝔼 j : Fin N, dist (A.value (fun _ => (j.val : ℝ))) (v (j.val % q))) ≤
      Real.exp (-p) / 8) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+2)^3) := by
  let P := FiniteProgressionPartition.blocks N q (N+1) hq (by omega)
  have hlabels : Fintype.card P.Label ≤ q := by
    change Fintype.card (Fin q × Fin (N / q / (N+1) + 1)) ≤ q
    simpa only [Nat.div_eq_of_lt (Nat.lt_succ_self N), zero_add] using
      progressionBlock_label_count N q (N+1)
  have hcost : (p+3)^2 + ((p+2)^2+p+2) ≤ (p+2)^3 := by
    nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg p) (show 0 ≤ p by linarith)]
  have hid (j : Fin N) : ((P.cell j).1 : ℕ) = j.val % q := by
    obtain ⟨⟨i,k⟩,rfl⟩ := P.equiv.surjective j
    change ((P.cell (P.point i k)).1 : ℕ) = (P.point i k).val % q
    rw [P.cell_point, P.point_val]
    change i.1.val = (i.1.val + q * ((N+1)*i.2.val) + q * k.val) % q
    simp [Nat.add_mod, Nat.mod_eq_of_lt i.1.isLt]
  have out := partition_approximation_lift hp ha (sq_nonneg (p+2)) habs P
    ((show (Fintype.card P.Label : ℝ) ≤ q by exact_mod_cast hlabels).trans hqsize)
    ((Real.exp_le_exp.mpr hcost).trans hN) f hf hfree A hscore
    (fun i => v i.1.val) (fun i => hv _ i.1.isLt) (by simpa only [hid] using herr)
  exact out.mono le_rfl hcost

/-- Compare two triangular models after a reindexing of the lattice of slots.
Only one lattice value can contribute on each side. -/
theorem patchValue_dist_of_residual_equiv {d : ℕ} (S T : TriangularSlots d)
    (K : PatchKernel d) (e : (Fin d → ℤ) ≃ (Fin d → ℤ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ b, dist (S.residual b) (T.residual (e b)) ≤ δ) :
    dist (S.patchValue K) (T.patchValue K) ≤ K.lip * δ := by
  have minor (U : TriangularSlots d) (b : Fin d → ℤ) :
      K.value (U.residual b) ≤ U.patchValue K := by
    by_cases hb : K.value (U.residual b) = 0
    · rw [hb]; exact (U.patchValue_mem_Icc K).1
    · rw [U.patchValue_eq_of_nonzero K hb]
  have directed (U V : TriangularSlots d) (g : (Fin d → ℤ) → (Fin d → ℤ))
      (hg : ∀ b, dist (U.residual b) (V.residual (g b)) ≤ δ) :
      U.patchValue K - V.patchValue K ≤ K.lip * δ := by
    by_cases hc : ∃ b, K.value (U.residual b) ≠ 0
    · obtain ⟨b,hb⟩ := hc
      rw [U.patchValue_eq_of_nonzero K hb]
      have hl := (K.lipschitz.dist_le_mul (U.residual b) (V.residual (g b))).trans
        (mul_le_mul_of_nonneg_left (hg b) K.lip.coe_nonneg)
      rw [Real.dist_eq, abs_le] at hl
      linarith [minor V (g b)]
    · rw [U.patchValue_eq_zero K (by simpa using hc)]
      linarith [(V.patchValue_mem_Icc K).1, mul_nonneg K.lip.coe_nonneg hδ]
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, directed S T e h⟩
  have hd := directed T S e.symm (fun b => by simpa only [e.apply_symm_apply, dist_comm] using h (e.symm b))
  linarith

/-- At rank one the center is independent of every lattice variable. -/
noncomputable def singleSlotCenter {s : ℕ} (A : PolynomialPatch (Fin 1) s 1) (n : ℕ) : ℝ :=
  (A.form.slots (fun _ => (n : ℝ))).center 0 0

def scalarSlots (x : ℝ) : TriangularSlots 1 where
  center _ _ := x
  lower := by intros; rfl

private theorem rank_one_center_eq {s : ℕ} (A : PolynomialPatch (Fin 1) s 1)
    (n : ℕ) (b : Fin 1 → ℝ) (i : Fin 1) :
    (A.form.slots (fun _ => (n : ℝ))).center b i = singleSlotCenter A n := by
  rw [Subsingleton.elim i (0 : Fin 1)]
  apply (A.form.slots _).lower
  intro j hj
  exact False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)

/-- The scalar patch descends to the circle, with the original kernel's
Lipschitz bound even at the boundary of its support. -/
theorem rank_one_value_dist {s : ℕ} (A : PolynomialPatch (Fin 1) s 1)
    (n : ℕ) (x : ℝ) (z : ℤ) :
    dist (A.value (fun _ => (n : ℝ))) ((scalarSlots x).patchValue A.kernel) ≤
      A.kernel.lip * |singleSlotCenter A n - x - (z : ℝ)| := by
  let e := Equiv.subRight (fun _ : Fin 1 => z)
  apply patchValue_dist_of_residual_equiv _ _ _ e (abs_nonneg _)
  intro b
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro i
  rw [Real.dist_eq]
  change |((b i : ℝ) - (A.form.slots (fun _ => (n : ℝ))).center _ i) -
    (((b i-z : ℤ) : ℝ) - x)| ≤ _
  rw [rank_one_center_eq, Int.cast_sub, ← abs_neg (singleSlotCenter A n - x - (z : ℝ))]
  exact le_of_eq (congrArg abs (by ring))

/-- A real polynomial phase can have an arbitrary real constant, an integral
polynomial divided by q, and a perturbation. Only the mean distance of the
perturbation from the integers enters the bound. -/
theorem rank_one_rational_polynomial_lift {s d₀ N q : ℕ} {p a Λ : ℝ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hq : 0 < q) (hqsize : (q : ℝ) ≤ Real.exp ((p+2)^2))
    (hN : Real.exp ((p+2)^3) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s 1)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (θ : ℝ) (R : Polynomial ℤ) (z : ℕ → ℤ)
    (herr : (𝔼 j : Fin N, (A.kernel.lip : ℝ) *
      |singleSlotCenter A j.val - (θ + ((R.eval (j.val : ℤ) : ℤ) : ℝ) / q) - z j.val|) ≤
      Real.exp (-p) / 8) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+2)^3) := by
  let phase (n : ℕ) := θ + ((R.eval (n : ℤ) : ℤ) : ℝ) / q
  let v (n : ℕ) := (scalarSlots (phase n)).patchValue A.kernel
  apply periodic_approximation_lift hp ha habs hq hqsize hN f hf hfree A hscore v
    (fun i _ => TriangularSlots.patchValue_mem_Icc _ _)
  apply le_trans (Finset.expect_le_expect _) herr
  intro j _
  have hn : ((j.val % q : ℕ) : ℤ) ≡ (j.val : ℤ) [ZMOD (q : ℤ)] := by
    rw [Int.natCast_mod]
    exact Int.mod_modEq _ _
  have hd := (Int.modEq_iff_dvd.mp hn).trans (Polynomial.sub_dvd_eval_sub _ _ R)
  obtain ⟨k,hk⟩ := hd
  have hkR : ((R.eval (j.val : ℤ) : ℤ) : ℝ) - ((R.eval ((j.val % q : ℕ) : ℤ) : ℤ) : ℝ) = (q : ℝ) * k := by
    exact_mod_cast hk
  have hphase : phase j.val - phase (j.val % q) = (k : ℝ) := by
    unfold phase
    field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne']
    linarith
  have H := rank_one_value_dist A j.val (phase (j.val % q)) (z j.val + k)
  change dist _ ((scalarSlots (phase (j.val % q))).patchValue A.kernel) ≤
    A.kernel.lip * |singleSlotCenter A j.val - phase j.val - (z j.val : ℝ)|
  rw [Int.cast_add] at H
  rwa [show singleSlotCenter A j.val - phase (j.val % q) - ((z j.val : ℝ) + k) =
    singleSlotCenter A j.val - phase j.val - (z j.val : ℝ) by linarith] at H

end Erdos142Lifting

namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

/-- A scored box contains a long scored cell if the partition has at most
exp(r) arithmetic progressions. The choice is made before freezing any slots. -/
theorem scored_progression_cell {s d N : ℕ} {p a r : ℝ}
    (ha : 0 ≤ a) (P : FiniteProgressionPartition N)
    (hcount : (Fintype.card P.Label : ℝ) ≤ Real.exp r) (hN : 0 < N)
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ≤ 1)
    (A : PolynomialPatch (Fin 1) s d)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A) :
    ∃ i : P.Label, Real.exp (-(r+p+2)) * N ≤ P.length i ∧
      Real.exp (-p)/2 < 𝔼 j : Fin (P.length i),
        (f (fun _ => ((P.start i + P.step i*j.val : ℕ) : ℤ)) - a) *
        A.value (fun _ => ((P.start i + P.step i*j.val : ℕ) : ℝ)) := by
  let : NeZero N := ⟨hN.ne'⟩
  let g (n : ℕ) := (f (fun _ => (n : ℤ))-a)*A.value (fun _ => (n : ℝ))
  have hg (n : Fin N) : g n.val ≤ 1 := by
    have h := hf (fun _ => (n.val : ℤ)) ((mem_integerBox _ _).mpr
      (fun _ => ⟨Int.natCast_nonneg _, by exact_mod_cast n.isLt⟩))
    have hw := A.value_mem_Icc (fun _ => (n.val : ℝ))
    exact (mul_le_mul_of_nonneg_right (show _ - a ≤ 1 by linarith) hw.1).trans
      (by simpa using hw.2)
  have hs : Real.exp (-p) ≤ 𝔼 j : Fin N, g j.val := by
    unfold relativePatchBoxScore at hscore
    rw [fin_one_expect] at hscore
    simpa only [Int.cast_natCast] using hscore
  have hB : (Fintype.card P.Label : ℝ) * (Real.exp (-(r+p+2))*N) / Fintype.card (Fin N)
      + Real.exp (-p)/2 < Real.exp (-p) := by
    rw [Fintype.card_fin, ← mul_assoc, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    have hh := mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-(r+p+2))).le
    rw [← Real.exp_add, show r + -(r+p+2) = -(p+2) by ring] at hh
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2:ℝ)) (Real.exp_pos (-(p+2))).le
    rw [← Real.exp_add, show -(p+2)+2 = -p by ring] at h₂
    linarith [Real.exp_pos (-(p+2))]
  obtain ⟨i,hlen,hcell⟩ := exists_large_cell_score P.cell (fun j => g j.val)
    (L := Real.exp (-(r+p+2))*N) (by positivity) (by positivity : 0 ≤ Real.exp (-p)/2) hg hs hB
  rw [P.card_cell] at hlen
  exact ⟨i,hlen, by rwa [P.expect_cell i g] at hcell⟩

/-- A rational model for a normalized lowest layer. The same q serves the D
coordinates. The offsets are real and the lifts may vary freely by integers.
The tail of the patch is unrestricted. -/
def HasRationalLowestLayer {s D e h N : ℕ} {A : PolynomialPatch (Fin 1) s (D+e)}
    (L : A.LowestLayerModel h) (q : ℕ) (δ : ℝ) : Prop :=
  ∃ (θ : Fin D → ℝ) (R : Fin D → Polynomial ℤ) (z : ℕ → Fin D → ℤ),
    ∀ n < N, ∀ j, |MvPolynomial.aeval (fun _ : Fin 1 => (n : ℝ)) (L.normalizedOrigin j) -
      (θ j + (((R j).eval (n : ℤ) : ℤ) : ℝ) / q) - (z n j : ℝ)| ≤ δ

/-- On one long progression the entire controlled prefix can be removed,
retaining the other weights and the Lipschitz constant. -/
theorem rational_lowest_layer_quotient {s D e h N q : ℕ} {p a r δ : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hN : 0 < N)
    (hq : 0 < q) (hqsize : (q : ℝ) ≤ Real.exp r)
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (A : PolynomialPatch (Fin 1) s (D+e))
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (L : A.LowestLayerModel h) (hmodel : HasRationalLowestLayer (N := N) L q δ)
    (hδ : 0 ≤ δ) (hlift : (2:ℝ)^(h+1)*δ < 1) (hfreeze : (D:ℝ)*(2*δ) < 1/12)
    (herr : (A.kernel.lip : ℝ)*((D:ℝ)*(2*δ)) ≤ Real.exp (-p)/4) :
    ∃ (S : ResidueBoxSlice (fun _ : Fin 1 => N) q) (F : PolynomialPatch (Fin 1) s e),
      (∀ i, Real.exp (-(r+p+2)) * N ≤ S.length i) ∧
      F.kernel.lip = A.kernel.lip ∧ (∀ j, F.weight j = A.weight (j.natAdd D)) ∧
      Real.exp (-(p+2)) ≤ relativePatchBoxScore S.length (S.integerPullback f) a F := by
  obtain ⟨θ,R,z,hmodel⟩ := hmodel
  let P := FiniteProgressionPartition.blocks N q (N+1) hq (by omega)
  have hlabels : Fintype.card P.Label ≤ q := by
    change Fintype.card (Fin q × Fin (N / q / (N+1) + 1)) ≤ q
    simpa only [Nat.div_eq_of_lt (Nat.lt_succ_self N), zero_add] using
      progressionBlock_label_count N q (N+1)
  obtain ⟨i,hlen,hcell⟩ := scored_progression_cell ha.1 P
    ((show (Fintype.card P.Label : ℝ) ≤ q by exact_mod_cast hlabels).trans hqsize)
    hN f (fun x hx => (hf x hx).2) A hscore
  let b := P.start i
  let M := P.length i
  let S : ResidueBoxSlice (fun _ : Fin 1 => N) q :=
    { start := fun _ => b, length := fun _ => M, inside := fun _ _ hj => P.point_lt i hj }
  let L' := L.onAffineLine (fun _ => (b : ℝ)) (fun _ => (q : ℝ))
  let offset (j : Fin D) := θ j + (((R j).eval (b : ℤ) : ℤ) : ℝ)/q
  have hdiff (t : ℕ) (j : Fin D) : (q : ℤ) ∣ (R j).eval ((b+q*t : ℕ) : ℤ) - (R j).eval (b : ℤ) := by
    apply dvd_trans _ (Polynomial.sub_dvd_eval_sub _ _ _)
    exact ⟨(t : ℤ), by push_cast; ring⟩
  choose k hk using hdiff
  let m (t : ℕ) (j : Fin D) := z (b+q*t) j + k t j
  have hnear (t : ℕ) (ht : t < M) (j : Fin D) :
      ‖MvPolynomial.aeval (fun _ : Unit => (t : ℝ)) (L'.normalizedOrigin j) -
        (m t j : ℝ) - offset j‖ ≤ δ := by
    erw [PolynomialPatch.LowestLayerModel.onAffineLine_normalizedOrigin_eval]
    have hkR : (((R j).eval ((b+q*t : ℕ) : ℤ) : ℤ) : ℝ) -
        (((R j).eval (b : ℤ) : ℤ) : ℝ) = (q : ℝ) * k t j := by exact_mod_cast hk t j
    have hphase : (((R j).eval ((b+q*t : ℕ) : ℤ) : ℤ) : ℝ)/q -
        (((R j).eval (b : ℤ) : ℤ) : ℝ)/q = k t j := by
      rw [← sub_div, hkR, mul_div_cancel_left₀ _ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)]
    have hd := hmodel (b+q*t) (P.point_lt i ht) j
    rw [Real.norm_eq_abs, ← Nat.cast_mul, ← Nat.cast_add]
    unfold m offset
    rw [Int.cast_add]
    convert hd using 1
    exact congrArg abs (by linarith)
  obtain ⟨B,hLip,hweights,herror⟩ := L'.exists_freeze_normalized_cell m offset hδ hlift hfreeze hnear
  let e₁ := Fintype.equivFinOfCardEq (show Fintype.card Unit = 1 by simp)
  let F := B.coordinateEquiv e₁
  refine ⟨S,F,fun _ => hlen,hLip,hweights,?_⟩
  have hpos : 0 < (M : ℝ) := (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr hN)).trans_le hlen
  let : NeZero M := ⟨by exact_mod_cast hpos.ne'⟩
  let g (t : ℕ) := f (fun _ => ((b+q*t : ℕ) : ℤ))
  let v (t : ℕ) := A.value (fun _ => ((b+q*t : ℕ) : ℝ))
  let w (t : ℕ) := F.value (fun _ => (t : ℝ))
  have hd (t : Fin M) : dist (v t.val) (w t.val) ≤ Real.exp (-p)/4 := by
    have ht := (herror t.val t.isLt).trans herr
    rw [PolynomialPatch.onAffineLine_value] at ht
    simpa only [v,w,F,PolynomialPatch.coordinateEquiv_value,Nat.cast_add,Nat.cast_mul] using ht
  have hfg (t : Fin M) : g t.val ∈ Set.Icc (0:ℝ) 1 :=
    hf _ ((mem_integerBox _ _).mpr (fun _ => ⟨Int.natCast_nonneg _, by exact_mod_cast P.point_lt i t.isLt⟩))
  have hh : (𝔼 t : Fin M, (g t.val-a)*v t.val) ≤
      (𝔼 t : Fin M, (g t.val-a)*w t.val) + Real.exp (-p)/4 := by
    calc
      _ ≤ 𝔼 t : Fin M, ((g t.val-a)*w t.val + Real.exp (-p)/4) :=
        Finset.expect_le_expect fun t _ => weighted_score_le_of_close (hfg t) ha (hd t)
      _ = _ := by rw [Finset.expect_add_distrib]; simp
  change Real.exp (-p)/2 < 𝔼 t : Fin M, (g t.val-a)*v t.val at hcell
  have hfour : (4:ℝ) ≤ Real.exp 2 := by
    have H := Real.add_one_le_exp (1:ℝ)
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [sq_nonneg (Real.exp 1-2)]
  have hsmall := mul_le_mul_of_nonneg_left hfour (Real.exp_pos (-(p+2))).le
  rw [← Real.exp_add, show -(p+2)+2 = -p by ring] at hsmall
  have hs : Real.exp (-(p+2)) ≤ 𝔼 t : Fin M, (g t.val-a)*w t.val := by linarith
  unfold relativePatchBoxScore
  change _ ≤ 𝔼 x ∈ integerBox (fun _ : Fin 1 => M), _
  rw [fin_one_expect]
  change _ ≤ 𝔼 j : Fin M,
    (f (fun _ => (b : ℤ)+(q : ℤ)*(j.val : ℤ))-a)*F.value (fun _ => ((j.val : ℤ) : ℝ))
  simpa only [g,w,Nat.cast_add,Nat.cast_mul,Int.cast_natCast] using hs

end Erdos142Lifting

namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

/-- These four constraints pay for the period, the integral polynomial lift,
freezing the triangular prefix, and the loss of score, respectively. -/
def ControlledLowestLayer {s D e h : ℕ} {A : PolynomialPatch (Fin 1) s (D+e)}
    (N : ℕ) (p : ℝ) (L : A.LowestLayerModel h) : Prop :=
  ∃ (q : ℕ) (δ : ℝ), 0 < q ∧ (q : ℝ) ≤ Real.exp ((p+2)^2) ∧
    HasRationalLowestLayer (N := N) L q δ ∧ 0 ≤ δ ∧ (2:ℝ)^(h+1)*δ < 1 ∧
    (D:ℝ)*(2*δ) < 1/12 ∧ (A.kernel.lip : ℝ)*((D:ℝ)*(2*δ)) ≤ Real.exp (-p)/4

private theorem pay_slice {N : ℕ} {U V C : ℝ} {m : ℕ}
    (hN : Real.exp C ≤ (N:ℝ)) (hlen : Real.exp (-U)*N ≤ m) (hcost : U+V ≤ C) :
    Real.exp V ≤ (m:ℝ) := by
  have hh := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hcost).trans hN) (Real.exp_pos (-U)).le
  rw [← Real.exp_add, neg_add_cancel_left] at hh
  exact hh.trans hlen

/-- When the prefix occupies the whole patch, the quotient is rank zero and
the absolute rule finishes the lift at exponent three for every rank D. -/
theorem single_layer_lift {s D h N d₀ : ℕ} {p a Λ : ℝ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hN : Real.exp ((p+2)^3) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s (D+0))
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (L : A.LowestLayerModel (D := D) (E := 0) h) (hmodel : ControlledLowestLayer N p L) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+2)^3) := by
  obtain ⟨q,δ,hq,hs,hm,hδ,hl,hfr,her⟩ := hmodel
  obtain ⟨S,F,hlen,_,_,hscore'⟩ := rational_lowest_layer_quotient ha
    (show 0 < N by exact_mod_cast ((Real.exp_pos _).trans_le hN)) hq hs f hf A hscore L hm hδ hl hfr her
  have hcost : ((p+2)^2+p+2)+(p+2+2)^2 ≤ (p+2)^3 := by
    nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (sq_nonneg (p+2)), sq_nonneg (p-2)]
  have out := one_dimensional_zero_rank_lifting (p := p+2) (by linarith) ha.1 (habs.mono (by linarith))
    (Fintype.card_fin 1) S.length (fun i => pay_slice hN (hlen i) hcost)
    (S.integerPullback f) (S.pullback_mem_Icc hf) (S.pullback_apFree hq hfree) F hscore'
  exact (out.comp S hq (by nlinarith [sq_nonneg (p+2)]) hlen).mono le_rfl hcost

/-- Periodic approximation in mean may also discharge a patch whose
particular normalized lowest layer is uncontrolled. -/
def HasPeriodicValueApproximation {s d : ℕ} (N : ℕ) (p : ℝ)
    (A : PolynomialPatch (Fin 1) s d) : Prop :=
  ∃ (q : ℕ) (v : ℕ → ℝ), 0 < q ∧ (q : ℝ) ≤ Real.exp ((p+2)^2) ∧
    (∀ i < q, v i ∈ Set.Icc (0:ℝ) 1) ∧
    (𝔼 j : Fin N, dist (A.value (fun _ => (j.val : ℝ))) (v (j.val % q))) ≤ Real.exp (-p)/8

/-- The remaining rule needs only the finite coordinate Fin 1 and the first
entire nonempty weight layer. All admissible rational models for that layer
are excluded. -/
def UncontrolledLayerLifting (s : ℕ) (τ : ℝ) (E : ℕ) : Prop :=
  ∀ (p a Λ : ℝ) (d₀ : ℕ), 2 ≤ p → Real.exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
    RelativePatchAbsoluteRule s 1 p a Λ d₀ →
    ∀ (N : ℕ), Real.exp ((p+2)^E) ≤ (N : ℝ) →
    ∀ (f : (Fin 1 → ℤ) → ℝ), (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (D e h : ℕ) (A : PolynomialPatch (Fin 1) s (D+e)), 0 < D →
        (∀ i : Fin D, A.weight (i.castAdd e) = h) → (∀ j : Fin e, h < A.weight (j.natAdd D)) →
        (∀ L : A.LowestLayerModel (D := D) (E := e) h, ¬ ControlledLowestLayer N p L) →
        ¬ HasPeriodicValueApproximation N p A →
        relativePatchComplexity A ≤ p → Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A →
        RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f ((1-τ)^(s+1)*Λ) (d₀+s*(D+e)) ((p+2)^E)

private theorem weight_cost {p : ℝ} {B : ℕ} (hp : 2 ≤ p) (hB : 2 ≤ B) :
    ((p+2)^2+p+2) + (p+2+2)^B ≤ (p+2)^(3*B) := by
  let W := (p+2)^B
  have hW : (p+2)^2 ≤ W := pow_le_pow_right₀ (by linarith) hB
  have hW' : 4 ≤ W := by nlinarith [sq_nonneg p]
  have hshift : (p+2+2)^B ≤ W^2 := by
    have H := pow_le_pow_left₀ (by linarith : 0 ≤ p+2+2)
      (show p+2+2 ≤ (p+2)^2 by nlinarith [sq_nonneg p]) B
    simpa only [W, ← pow_mul, Nat.mul_comm 2 B] using H
  rw [Nat.mul_comm 3 B, pow_mul]
  change _ ≤ W^3
  nlinarith [sq_nonneg p, mul_nonneg (show 0 ≤ W-2 by linarith) (sq_nonneg W), sq_nonneg (W-1)]

private theorem lift_by_weight {s E : ℕ} {τ : ℝ} (hE : 2 ≤ E)
    (hτ : 0 ≤ τ) (hhalf : τ ≤ 1/2) (hremainder : UncontrolledLayerLifting s τ E)
    (m h : ℕ) (hh : 0 < h) (hlevel : h+m = s+1)
    {p a Λ : ℝ} {d₀ N d : ℕ} (hp : 2 ≤ p) (ha : Real.exp (-p) ≤ a)
    (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1) (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hN : Real.exp ((p+2)^(3^m*E)) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s d) (hw : ∀ j, h ≤ A.weight j)
    (hcomp : relativePatchComplexity A ≤ p)
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f ((1-τ)^(s+1)*Λ) (d₀+s*d) ((p+2)^(3^m*E)) := by
  induction m generalizing h p N d f with
  | zero =>
    have hd : d = 0 := by
      by_contra! hn
      let j : Fin d := ⟨0,by omega⟩
      have := A.weight_le j
      have := hw j
      omega
    subst d
    have hpow : (p+2)^2 ≤ (p+2)^(3^0*E) := pow_le_pow_right₀ (by linarith) (by simpa using hE)
    have out := one_dimensional_zero_rank_lifting hp ((Real.exp_pos _).le.trans ha) habs
      (Fintype.card_fin 1) (fun _ : Fin 1 => N) (fun _ => (Real.exp_le_exp.mpr hpow).trans hN)
      f hf hfree A hscore
    have hfac : (1-τ)^(s+1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have ht : (1-τ)^(s+1)*Λ ≤ Λ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (((Real.exp_pos _).le.trans ha).trans haΛ)
    exact (out.target_mono ht).mono (by omega) hpow
  | succ m ih =>
    let B := 3^m*E
    have hEB : E ≤ B := Nat.le_mul_of_pos_left _ (by positivity)
    have hsuc : 3^(m+1)*E = 3*B := by dsimp [B]; rw [pow_succ]; ring
    rw [hsuc] at hN ⊢
    have hpow : (p+2)^B ≤ (p+2)^(3*B) := pow_le_pow_right₀ (by linarith) (by omega)
    obtain ⟨D,hD,hhead,htail⟩ := monotone_weight_layer A.weight A.weight_mono hw
    by_cases hzero : D=0
    · have out := ih (h+1) (by omega) (by omega) hp ha habs ((Real.exp_le_exp.mpr hpow).trans hN) f hf hfree A
        (fun i => htail i (by omega)) hcomp hscore
      exact out.mono le_rfl hpow
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hD
    by_cases hc : ∃ L : A.LowestLayerModel (D := D) (E := e) h, ControlledLowestLayer N p L
    · obtain ⟨L,q,δ,hq,hqsize,hm,hδ,hl,hfr,her⟩ := hc
      obtain ⟨S,F,hlen,hlip,hwt,hs⟩ := rational_lowest_layer_quotient
        ⟨(Real.exp_pos _).le.trans ha, haΛ.trans hΛ⟩ (show 0 < N by exact_mod_cast ((Real.exp_pos _).trans_le hN))
        hq hqsize f hf A hscore L hm hδ hl hfr her
      let M := S.length 0
      have hM : S.length = fun _ => M := funext fun i => congrArg S.length (Subsingleton.elim i 0)
      have hcost := weight_cost hp (hE.trans hEB)
      have hF : relativePatchComplexity F ≤ p+2 := by
        unfold relativePatchComplexity at hcomp ⊢
        rw [hlip]
        push_cast at hcomp
        linarith [Nat.cast_nonneg (α := ℝ) D]
      have out := ih (h+1) (by omega) (by omega) (show 2 ≤ p+2 by linarith)
        ((Real.exp_le_exp.mpr (by linarith : -(p+2) ≤ -p)).trans ha) (habs.mono (by linarith))
        (pay_slice hN (hlen 0) hcost) (S.integerPullback f)
        (hM ▸ S.pullback_mem_Icc hf) (hM ▸ S.pullback_apFree hq hfree) F
        (fun j => by rw [hwt]; exact htail _ (by simp)) hF (hM ▸ hs)
      have out' : RelativePatchSliceConclusion s S.length (S.integerPullback f) ((1-τ)^(s+1)*Λ)
          (d₀+s*e) ((p+2+2)^B) := by rwa [hM]
      exact (out'.comp S hq (by nlinarith [sq_nonneg (p+2)]) hlen).mono
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) hcost
    · have hCE := (pow_le_pow_right₀ (by linarith : 1 ≤ p+2) hEB).trans hpow
      by_cases hper : HasPeriodicValueApproximation N p A
      · obtain ⟨q,v,hq,hqsize,hv,he⟩ := hper
        have hc3 : (p+2)^3 ≤ (p+2)^(3*B) := pow_le_pow_right₀ (by linarith) (by omega)
        have out := periodic_approximation_lift hp ⟨(Real.exp_pos _).le.trans ha, haΛ.trans hΛ⟩ habs
          hq hqsize ((Real.exp_le_exp.mpr hc3).trans hN) f hf hfree A hscore v hv he
        have hfac : (1-τ)^(s+1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have ht : (1-τ)^(s+1)*Λ ≤ Λ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (((Real.exp_pos _).le.trans ha).trans haΛ)
        exact (out.target_mono ht).mono (by omega) hc3
      have out := hremainder p a Λ d₀ hp ha haΛ hΛ habs N ((Real.exp_le_exp.mpr hCE).trans hN)
        f hf hfree D e h A (by omega) (fun j => hhead _ j.isLt)
        (fun j => htail _ (by simp)) (by simpa using hc) hper hcomp hscore
      exact out.mono le_rfl hCE

/-- Each rational layer costs one weight level. The resulting exponent is
uniform in patch rank, including after a succession of quotients. -/
theorem positive_lifting_of_uncontrolled {s E : ℕ} {τ : ℝ} (hE : 2 ≤ E)
    (hτ : 0 ≤ τ) (hhalf : τ ≤ 1/2) (h : UncontrolledLayerLifting s τ E) :
    OneCoordinatePositiveLifting s τ (3^s*E) := by
  intro p a Λ d₀ hp ha haΛ hΛ habs X _ _ _ hX N hN f hf hfree d A _ hcomp hscore
  let e := Fintype.equivFinOfCardEq hX
  let M := N (e.symm 0)
  have hM : coordinateReindexedSides e N = fun _ => M := by
    funext j; rw [Subsingleton.elim j (0 : Fin 1)]; rfl
  apply RelativePatchSliceConclusion.coordinateReturn e
  rw [hM]
  apply lift_by_weight hE hτ hhalf h s 1 (by decide) (by omega) hp ha haΛ hΛ habs
    (hN (e.symm 0)) _ _ _ (A.coordinateEquiv e) (A.coordinateEquiv e).weight_pos hcomp
  · have hs := (relativePatchBoxScore_coordinateEquiv e N f a A).ge.trans' hscore
    simpa only [hM] using hs
  · simpa only [hM] using coordinateReindexedFunction_bounds e N f hf
  · simpa only [hM] using coordinateReindexedFunction_apFree e N f hfree

theorem exists_positive_lifting_iff_uncontrolled {s : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hhalf : τ ≤ 1/2) :
    (∃ E : ℕ, 2 ≤ E ∧ OneCoordinatePositiveLifting s τ E) ↔
      ∃ E : ℕ, 2 ≤ E ∧ UncontrolledLayerLifting s τ E := by
  constructor
  · rintro ⟨E,hE,H⟩
    refine ⟨E,hE,?_⟩
    intro p a Λ d₀ hp ha haΛ hΛ habs N hN f hf hfree D e h A hD _ _ _ _ hcomp hs
    exact H p a Λ d₀ hp ha haΛ hΛ habs (Fin 1) (Fintype.card_fin 1) (fun _ => N) (fun _ => hN)
      f hf hfree (D+e) A (by omega) hcomp hs
  · rintro ⟨E,hE,H⟩
    exact ⟨3^s*E,hE.trans (Nat.le_mul_of_pos_left E (by positivity)),
      positive_lifting_of_uncontrolled hE hτ hhalf H⟩

end Erdos142Lifting
