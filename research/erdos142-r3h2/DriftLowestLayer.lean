import AffineDriftLifting

/-!
# Removing a slowly varying lowest layer on a macroscopic progression

Thomas Fredrickson (@thomasfredrickson) with Codex. The last step uses OpenAI's
normalized-cell freezing theorem at 3344da59991ed94f9ba711217b29c1d760badfa6.
The score transfer follows rational_lowest_layer_quotient in RationalLifting.
-/
namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

private theorem fin_one_expect (N : ℕ) (g : (Fin 1 → ℤ) → ℝ) :
    (𝔼 x ∈ integerBox (fun _ : Fin 1 => N), g x) =
      𝔼 j : Fin N, g (fun _ => (j.val : ℤ)) := by
  rw [fin_one_box_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => g (fun _ => (j : ℤ)))]

/-- Stepwise drift modulo integers may have different integer corrections
at every point. Accumulating the corrections costs only the number of steps. -/
private theorem accumulate_mod_drift {N q : ℕ} {η : ℝ} {g : ℕ → ℝ}
    (hg : ∀ n, n+q < N → ∃ z : ℤ, |g (n+q)-g n-z| ≤ η) (b t : ℕ)
    (ht : b+q*t < N) : ∃ m : ℤ, |g (b+q*t)-g b-m| ≤ (t:ℝ)*η := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at ht ⊢
    obtain ⟨k,hk⟩ := ih (by omega)
    obtain ⟨z,hz⟩ := hg (b+q*t) ht
    refine ⟨k+z,?_⟩
    rw [Int.cast_add, Nat.cast_succ, add_mul, one_mul,
      show g (b+q*t+q)-g b-((k:ℝ)+z) =
        (g (b+q*t)-g b-k)+(g (b+q*t+q)-g (b+q*t)-z) by ring]
    exact (abs_add_le _ _).trans (add_le_add hk hz)

/-- At step q the normalized origins of the lowest-weight layer change by
at most η/N modulo integers. For any admissible freezing accuracy δ, one
can remove that entire layer on a slice of length at least
N exp(-(r+p+2)), with exp(r) ≥ q+η/δ. All higher rows are unrestricted. -/
theorem drift_lowest_layer_quotient {s D e h N q : ℕ} {p a r δ η : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hN : 0 < N) (hq : 0 < q)
    (hη : 0 < η) (hδ : 0 < δ) (hcount : η/δ + q ≤ Real.exp r)
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (A : PolynomialPatch (Fin 1) s (D+e))
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (L : A.LowestLayerModel h)
    (hstep : ∀ n : ℕ, n+q < N → ∀ j, ∃ z : ℤ,
      |MvPolynomial.aeval (fun _ : Fin 1 => ((n+q:ℕ):ℝ)) (L.normalizedOrigin j) -
        MvPolynomial.aeval (fun _ : Fin 1 => (n:ℝ)) (L.normalizedOrigin j) - z| ≤ η/N)
    (hlift : (2:ℝ)^(h+1)*δ < 1) (hfreeze : (D:ℝ)*(2*δ) < 1/12)
    (herr : (A.kernel.lip : ℝ)*((D:ℝ)*(2*δ)) ≤ Real.exp (-p)/4) :
    ∃ (S : ResidueBoxSlice (fun _ : Fin 1 => N) q) (F : PolynomialPatch (Fin 1) s e),
      (∀ i, Real.exp (-(r+p+2)) * N ≤ S.length i) ∧
      F.kernel.lip = A.kernel.lip ∧ (∀ j, F.weight j = A.weight (j.natAdd D)) ∧
      Real.exp (-(p+2)) ≤ relativePatchBoxScore S.length (S.integerPullback f) a F := by
  let H := ⌊(N:ℝ)*δ/η⌋₊ + 1
  have hH : 0 < H := Nat.succ_pos _
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let P := FiniteProgressionPartition.blocks N q H hq hH
  have hcount' : (Fintype.card P.Label : ℝ) ≤ Real.exp r := by
    have hs : (N:ℝ)*δ/η < H := by
      simpa only [H, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((N:ℝ)*δ/η)
    have hdiv : ((N/H:ℕ):ℝ)*H ≤ N := by exact_mod_cast Nat.div_mul_le_self N H
    have hquot : ((N/H:ℕ):ℝ) ≤ η/δ := by
      apply (le_div_iff₀ hδ).mpr
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hH : (0:ℝ) < H)
      nlinarith only [(div_lt_iff₀ hη).mp hs, mul_le_mul_of_nonneg_right hdiv hδ.le]
    have hlabels : Fintype.card P.Label ≤ N/H+q := progressionBlock_label_count N q H
    have hh : (Fintype.card P.Label:ℝ) ≤ ((N/H:ℕ):ℝ)+q := by exact_mod_cast hlabels
    linarith
  obtain ⟨i,hlen,hcell⟩ := scored_progression_cell ha.1 P hcount' hN f
    (fun x hx => (hf x hx).2) A hscore
  let b := P.start i
  let M := P.length i
  let S : ResidueBoxSlice (fun _ : Fin 1 => N) q :=
    { start := fun _ => b, length := fun _ => M, inside := fun _ _ hj => P.point_lt i hj }
  let L' := L.onAffineLine (fun _ => (b : ℝ)) (fun _ => (q : ℝ))
  let g₀ (t : ℕ) (j : Fin D) := MvPolynomial.aeval (fun _ : Fin 1 => (t:ℝ)) (L.normalizedOrigin j)
  let offset := g₀ b
  have hacc (t : ℕ) (ht : t < M) (j : Fin D) : ∃ m : ℤ, |g₀ (b+q*t) j - g₀ b j - m| ≤ δ := by
    obtain ⟨m,hm⟩ := accumulate_mod_drift (g := fun n => g₀ n j)
        (fun n hn => hstep n hn j) b t (P.point_lt i ht)
    refine ⟨m,hm.trans ?_⟩
    have htH : t < H := ht.trans_le (truncatedProgressionLength_le _ _ _ _)
    have ht' : (t:ℝ) ≤ (N:ℝ)*δ/η := by
      exact (show (t:ℝ) ≤ (⌊(N:ℝ)*δ/η⌋₊ : ℝ) by
        exact_mod_cast (show t ≤ ⌊(N:ℝ)*δ/η⌋₊ by omega)).trans (Nat.floor_le (by positivity))
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).mpr
    simpa only [mul_comm (N:ℝ) δ] using (le_div_iff₀ hη).mp ht'
  choose corr hcorr using hacc
  let m (t : ℕ) (j : Fin D) := if ht : t < M then corr t ht j else 0
  have hm (t : ℕ) (j : Fin D) (ht : t < M) :
      |g₀ (b+q*t) j - g₀ b j - m t j| ≤ δ := by
    simpa only [m, dif_pos ht] using hcorr t ht j
  have hnear (t : ℕ) (ht : t < M) (j : Fin D) :
      ‖MvPolynomial.aeval (fun _ : Unit => (t : ℝ)) (L'.normalizedOrigin j) -
        (m t j : ℝ) - offset j‖ ≤ δ := by
    erw [PolynomialPatch.LowestLayerModel.onAffineLine_normalizedOrigin_eval]
    rw [Real.norm_eq_abs, ← Nat.cast_mul, ← Nat.cast_add]
    simpa only [g₀,offset,sub_right_comm] using hm t j ht
  obtain ⟨B,hLip,hweights,herror⟩ := L'.exists_freeze_normalized_cell m offset hδ.le hlift hfreeze hnear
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

private theorem pay_slice {N : ℕ} {U V C : ℝ} {m : ℕ}
    (hN : Real.exp C ≤ (N:ℝ)) (hlen : Real.exp (-U)*N ≤ m) (hcost : U+V ≤ C) :
    Real.exp V ≤ (m:ℝ) := by
  have hh := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hcost).trans hN) (Real.exp_pos (-U)).le
  rw [← Real.exp_add, neg_add_cancel_left] at hh
  exact hh.trans hlen

/-- When the prefix occupies the whole patch, the quotient is rank zero and
the absolute rule finishes the drift-based lift at exponent three for every rank D. -/
theorem drift_single_layer_lift {s D h N d₀ q : ℕ} {p a Λ δ η : ℝ}
    (hp : 2 ≤ p) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀)
    (hN : Real.exp ((p+2)^3) ≤ (N : ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch (Fin 1) s (D+0))
    (hscore : Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A)
    (L : A.LowestLayerModel (D := D) (E := 0) h)
    (hq : 0 < q) (hη : 0 < η) (hδ : 0 < δ)
    (hcount : η/δ + q ≤ Real.exp ((p+2)^2))
    (hstep : ∀ n : ℕ, n+q < N → ∀ j, ∃ z : ℤ,
      |MvPolynomial.aeval (fun _ : Fin 1 => ((n+q:ℕ):ℝ)) (L.normalizedOrigin j) -
        MvPolynomial.aeval (fun _ : Fin 1 => (n:ℝ)) (L.normalizedOrigin j) - z| ≤ η/N)
    (hlift : (2:ℝ)^(h+1)*δ < 1) (hfreeze : (D:ℝ)*(2*δ) < 1/12)
    (herr : (A.kernel.lip : ℝ)*((D:ℝ)*(2*δ)) ≤ Real.exp (-p)/4) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ ((p+2)^3) := by
  obtain ⟨S,F,hlen,_,_,hscore'⟩ := drift_lowest_layer_quotient ha
    (show 0 < N by exact_mod_cast ((Real.exp_pos _).trans_le hN)) hq hη hδ hcount f hf A hscore L
    hstep hlift hfreeze herr
  have hcost : ((p+2)^2+p+2)+(p+2+2)^2 ≤ (p+2)^3 := by
    nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (sq_nonneg (p+2)), sq_nonneg (p-2)]
  have out := one_dimensional_zero_rank_lifting (p := p+2) (by linarith) ha.1 (habs.mono (by linarith))
    (Fintype.card_fin 1) S.length (fun i => pay_slice hN (hlen i) hcost)
    (S.integerPullback f) (S.pullback_mem_Icc hf) (S.pullback_apFree hq hfree) F hscore'
  exact (out.comp S hq (by nlinarith [sq_nonneg (p+2)]) hlen).mono le_rfl hcost

end Erdos142Lifting
