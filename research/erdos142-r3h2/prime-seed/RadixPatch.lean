import PrimeTerminal
/-!
# Encoding a prime interval with linear polynomial coordinates

Thomas Fredrickson (@thomasfredrickson) with Codex. The patch is the polynomial
patch of OpenAI Progressions. Its affine coordinates read the digits at successively
finer scales. The chart averaging follows the torus partition in the prior port.
-/
namespace Erdos142PrimeSeed
open OAI.Erdos3 MvPolynomial
open scoped BigOperators Classical NNReal

/-- Two integers with close residues at every radix scale agree modulo the full radix power. -/
private theorem radix_divisibility {q : ℕ} (hq : 0 < q) (z : ℤ) (d : ℕ)
    (hc : ∀ i : ℕ, i < d → ∃ b : ℤ, |(b:ℝ) - z/(q:ℝ)^(i+1)| < 1/(q:ℝ)) :
    (q:ℤ)^d ∣ z := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi => hc i (by omega))
    obtain ⟨b,hb⟩ := hc d (by omega)
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have harr : (a:ℝ)/(q:ℝ) = (z:ℝ)/(q:ℝ)^(d+1) := by
      rw [ha,Int.cast_mul,Int.cast_pow,Int.cast_natCast,pow_succ]
      field_simp
    rw [← harr, sub_div' hq'.ne',abs_div,abs_of_pos hq',
      div_lt_div_iff_of_pos_right hq'] at hb
    have he : b*(q:ℤ)-a=0 := by
      by_contra hn
      have hge := Int.one_le_abs hn
      exact (not_lt_of_ge (by exact_mod_cast hge : (1:ℝ) ≤ |(b:ℝ)*q-a|)) hb
    refine ⟨b,?_⟩
    rw [ha, ← sub_eq_zero.mp he,pow_succ]
    ring

private theorem chart_cover (x : ℝ) : ∃ (a : Fin 8) (b : ℤ),
    |(b:ℝ) - (x - (a.val:ℝ)/8)| ≤ 1/8 := by
  let a := ⌊8 * Int.fract x⌋₊
  have hn : 0 ≤ 8 * Int.fract x := by positivity [Int.fract_nonneg x]
  have hlt : a < 8 := (Nat.floor_lt (by norm_num)).mpr (by norm_num; linarith [Int.fract_lt_one x])
  refine ⟨⟨a,hlt⟩,⌊x⌋,?_⟩
  have hlo := Nat.floor_le hn
  have hhi := Nat.lt_floor_add_one (8 * Int.fract x)
  change |(⌊x⌋:ℝ) - (x - (a:ℝ)/8)| ≤ _
  dsimp [a]
  rw [Int.fract] at hlo hhi
  rw [Int.fract,abs_le]
  constructor <;> linarith

/-- Interpolate a finite selection of points lying inside one patch chart. -/
private noncomputable def interpolationKernel {d : ℕ} (q : ℕ) (hq : 8 ≤ q)
    (S : Set (Fin d → ℝ)) (hne : S.Nonempty) (hs : ∀ z ∈ S, ∀ i, |z i| ≤ 1/8) :
    PatchKernel d where
  value z := max 0 (1 - (q:ℝ) * Metric.infDist z S)
  nonneg _ := le_max_left _ _
  le_one z := max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg q) Metric.infDist_nonneg))
  support z hn i := by
    have hq' : (8:ℝ) ≤ q := by exact_mod_cast hq
    have hnear : Metric.infDist z S < 1/(q:ℝ) := by
      apply (lt_div_iff₀ (by positivity : (0:ℝ) < q)).mpr
      by_contra! h
      exact hn (max_eq_left (by nlinarith))
    obtain ⟨w,hw,hd⟩ := (Metric.infDist_lt_iff hne).mp hnear
    have hi := (dist_le_pi_dist z w i).trans hd.le
    rw [Real.dist_eq] at hi
    have hscale : 1/(q:ℝ) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) hq'
    have htriangle := abs_add_le (z i - w i) (w i)
    rw [sub_add_cancel] at htriangle
    linarith [hs w hw i]
  lip := q
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |max 0 (1-(q:ℝ)*Metric.infDist x S) - max 0 (1-(q:ℝ)*Metric.infDist y S)| ≤ _
    rw [max_comm 0 _,max_comm 0 _]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [show (1-(q:ℝ)*Metric.infDist x S)-(1-q*Metric.infDist y S) =
      -(q:ℝ)*(Metric.infDist x S-Metric.infDist y S) by ring,abs_mul,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt S).dist_le_mul x y

private noncomputable def radixPatch {d s : ℕ} (hs : 1 ≤ s) (q : ℕ)
    (c : Fin d → ℝ) (K : PatchKernel d) : PolynomialPatch (Fin 1) s d where
  weight _ := 1
  weight_pos _ := le_rfl
  weight_le _ := hs
  weight_mono := monotone_const
  form.center i := C (((q:ℝ)^(i.val+1))⁻¹) * X (Sum.inl 0) - C (c i)
  form.degree i := by
    apply (weightedSupportLE _ _).sub_mem _ (weightedSupportLE_C _ _ _)
    exact weightedSupportLE_mul (weightedSupportLE_C _ 0 _) (weightedSupportLE_X _ (Sum.inl 0))
  kernel := K

private theorem radixResidual {d s : ℕ} (hs : 1 ≤ s) (q : ℕ)
    (c : Fin d → ℝ) (K : PatchKernel d) (n : ℕ) (b : Fin d → ℤ) (i : Fin d) :
    (((radixPatch hs q c K).form.slots (fun _ => (n:ℝ))).residual b) i =
      (b i:ℝ) - ((n:ℝ)/(q:ℝ)^(i.val+1)-c i) := by
  simp [radixPatch,PolynomialSlots.slots,TriangularSlots.residual,div_eq_inv_mul]

private theorem radix_period {d s : ℕ} (hs : 1 ≤ s) (q : ℕ) (hq : 0 < q)
    (c : Fin d → ℝ) (K : PatchKernel d) (n h : ℕ) :
    (radixPatch hs q c K).value (fun _ => ((n+q^d*h:ℕ):ℝ)) =
      (radixPatch hs q c K).value (fun _ => (n:ℝ)) := by
  let A := radixPatch hs q c K
  let t (n : ℕ) := fun _ : Fin 1 => (n:ℝ)
  let v (i : Fin d) : ℤ := (q:ℤ)^(d-(i.val+1))*h
  change (∑' b, K.value ((A.form.slots (t (n+q^d*h))).residual b)) =
    ∑' b, K.value ((A.form.slots (t n)).residual b)
  refine ((Equiv.addRight v).tsum_eq _).symm.trans (tsum_congr fun b => ?_)
  apply congrArg K.value
  funext i
  change (((radixPatch hs q c K).form.slots _).residual (b+v)) i = _
  rw [radixResidual,show ((A.form.slots (t n)).residual b) i =
    (b i:ℝ) - ((n:ℝ)/(q:ℝ)^(i.val+1)-c i) from radixResidual hs q c K n b i]
  have hpow : (q:ℝ)^(d-(i.val+1)) * (q:ℝ)^(i.val+1) = (q:ℝ)^d := by
    rw [← pow_add,Nat.sub_add_cancel (by have := i.isLt; omega)]
  simp only [Pi.add_apply,v,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Nat.cast_add,Nat.cast_pow,Nat.cast_mul,← hpow]
  field_simp [show (q:ℝ) ≠ 0 by positivity]
  ring

/-- When the interval fits in (d) radix-(q) digits, a patch with (d) linear
coordinates and Lipschitz constant (q) captures one eighth per coordinate of the
positive part of any signed score. -/
theorem exists_periodic_radix_patch {m d s q : ℕ} (hs : 1 ≤ s) (hq : 8 ≤ q) (hm : m ≤ q^d)
    (w : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) (hmass : σ ≤ 𝔼 n, max 0 (w n)) :
    ∃ A : PolynomialPatch (Fin 1) s d, (A.kernel.lip:ℝ) = q ∧
      (∀ n h : ℕ, A.value (fun _ => ((n+q^d*h:ℕ):ℝ)) = A.value (fun _ => (n:ℝ))) ∧
      σ/(8:ℝ)^d ≤ 𝔼 n, w n * A.value (fun _ => (n.val:ℝ)) := by
  classical
  let v (n : Fin m) (i : Fin d) : ℝ := (n.val:ℝ)/(q:ℝ)^(i.val+1)
  choose cell index hcell using fun (n : Fin m) (i : Fin d) => chart_cover (v n i)
  let val (c : Fin d → Fin 8) (n : Fin m) : ℝ :=
    if cell n = c then max 0 (w n) else 0
  have ht : (∑ c, 𝔼 n, val c n) = 𝔼 n, max 0 (w n) := by
    rw [← Finset.expect_sum_comm]
    simp [val]
  have havg : σ/(8:ℝ)^d ≤ 𝔼 c, 𝔼 n, val c n := by
    rw [Fintype.expect_eq_sum_div_card,ht]
    simpa using div_le_div_of_nonneg_right hmass (by positivity : 0 ≤ (8:ℝ)^d)
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty havg
  let c (i : Fin d) : ℝ := (a i).val/8
  let pts : Set (Fin m) := {n | cell n = a ∧ 0 < w n}
  let u (n : Fin m) (i : Fin d) := (index n i:ℝ) - (v n i - c i)
  let S := u '' pts
  have hpt : pts.Nonempty := by
    by_contra! h
    have hz (n) : val a n = 0 := by
      by_cases hh : cell n = a
      · have hw : w n ≤ 0 := le_of_not_gt (fun hn => (Set.notMem_empty n) (h ▸ (show n ∈ pts from ⟨hh,hn⟩)))
        simp [val,hh,max_eq_left hw]
      · simp [val,hh]
    simp [hz] at ha
    exact (not_le_of_gt (div_pos hσ (by positivity : 0 < (8:ℝ)^d))) ha
  have hS : S.Nonempty := hpt.image u
  have hwidth : ∀ z ∈ S, ∀ i, |z i| ≤ 1/8 := by
    rintro _ ⟨n,hn,rfl⟩ i
    have he := congrFun hn.1 i
    simpa [u,c,← he] using hcell n i
  let K := interpolationKernel q hq S hS hwidth
  let A := radixPatch hs q c K
  have hv (n) (hn : n ∈ pts) : A.value (fun _ => (n.val:ℝ)) = 1 := by
    have hu : u n ∈ S := ⟨n,hn,rfl⟩
    have he : (A.form.slots (fun _ => (n.val:ℝ))).residual (index n) = u n :=
      funext (radixResidual hs q c K n.val (index n))
    change (A.form.slots _).patchValue K = 1
    rw [TriangularSlots.patchValue_eq_at_residual _ K (b := index n)
      (by rw [he]; exact fun i => (hwidth _ hu i).trans (by norm_num)),he]
    simp [K,interpolationKernel,Metric.infDist_zero_of_mem hu]
  have hzero (n : Fin m) (hn : n ∉ pts) : A.value (fun _ => (n.val:ℝ)) = 0 := by
    change (A.form.slots _).patchValue K = 0
    apply TriangularSlots.patchValue_eq_zero
    intro b
    let z := (A.form.slots (fun _ => (n.val:ℝ))).residual b
    change max 0 (1-(q:ℝ)*Metric.infDist z S) = 0
    apply max_eq_left
    have hqR : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    suffices 1/(q:ℝ) ≤ Metric.infDist z S by
      have h := (div_le_iff₀ hqR).mp this
      nlinarith
    apply (Metric.le_infDist hS).mpr
    rintro _ ⟨n',hn',rfl⟩
    by_contra! hdist
    have hdiv := radix_divisibility (show 0 < q by omega) ((n.val:ℤ)-n'.val) d (by
      intro j hj
      let i : Fin d := ⟨j,hj⟩
      refine ⟨b i-index n' i,?_⟩
      have hcoord := (dist_le_pi_dist z (u n') i).trans_lt hdist
      rw [Real.dist_eq] at hcoord
      have he : ((b i - index n' i : ℤ) : ℝ) - (((n.val:ℤ)-n'.val:ℤ):ℝ)/(q:ℝ)^(j+1) =
          z i - u n' i := by
        simp only [z,A,radixResidual,u,v,Int.cast_sub,Int.cast_natCast,sub_div,i]
        ring
      rw [he]
      exact hcoord)
    have hm' : (m:ℤ) ≤ (q:ℤ)^d := by exact_mod_cast hm
    have heq : n = n' := by
      apply Fin.ext
      have h₁ := n.isLt
      have h₂ := n'.isLt
      have hz : (n.val:ℤ)-n'.val = 0 := Int.eq_zero_of_abs_lt_dvd hdiv (abs_lt.mpr (by constructor <;> omega))
      omega
    exact hn (heq ▸ hn')
  refine ⟨A,rfl,radix_period hs q (by omega) c K,ha.trans_eq ?_⟩
  apply Finset.expect_congr rfl
  intro n _
  by_cases hn : n ∈ pts
  · simp [val,hn.1,hv n hn,max_eq_right hn.2.le]
  · rw [hzero n hn,mul_zero]
    by_cases hc : cell n = a
    · simp [val,hc,max_eq_left (le_of_not_gt (fun h => hn ⟨hc,h⟩))]
    · simp [val,hc]

theorem exists_radix_patch {m d s q : ℕ} (hs : 1 ≤ s) (hq : 8 ≤ q) (hm : m ≤ q^d)
    (w : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) (hmass : σ ≤ 𝔼 n, max 0 (w n)) :
    ∃ A : PolynomialPatch (Fin 1) s d, (A.kernel.lip:ℝ) = q ∧
      σ/(8:ℝ)^d ≤ 𝔼 n, w n * A.value (fun _ => (n.val:ℝ)) := by
  obtain ⟨A,hL,_,hA⟩ := exists_periodic_radix_patch hs hq hm w hσ hmass
  exact ⟨A,hL,hA⟩

end Erdos142PrimeSeed
