import CutoffWindowLifting
import CheckedTerminal

/-!
# An upper bound on the length of a scored AP-free box

Thomas Fredrickson (@thomasfredrickson) with Codex. The quantitative patch
reset is OpenAI's Progressions theorem at 3344da59991ed94f9ba711217b29c1d760badfa6.
The finite Szemerédi bound is Gabriel Dahia's density Hales–Jewett formalization
at fc13f6ed360bbe2300f844f34fc5d06eca9c216c, via CheckedTerminal.
-/
namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

/-- Convert the weighted mean on any ordinary progression into an upper bound
on its length, using the integer-vector AP-free hypothesis on the original box. -/
theorem apFree_dense_progression_length {s N b q M : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hδ : 0 < δ) (hq : 0 < q) (hM : 0 < M)
    (f : (Fin 1 → ℤ) → ℝ) (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ≤ 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (hin : ∀ n < M, b+q*n < N)
    (hmean : δ ≤ 𝔼 j : Fin M, f (fun _ => ((b+q*j.val:ℕ):ℤ))) :
    M < Combinatorics.ArithmeticProgression.densityTheoremBound (s+2) δ := by
  let F (n : ℕ) := f (fun _ => ((b+q*n:ℕ):ℤ))
  let B := (Finset.range M).filter (fun n => F n ≠ 0)
  have hbox (n : ℕ) (hn : n < M) : (fun _ : Fin 1 => ((b+q*n:ℕ):ℤ)) ∈
      integerBox (fun _ : Fin 1 => N) := (mem_integerBox _ _).mpr fun _ =>
        ⟨Int.natCast_nonneg _,by exact_mod_cast hin n hn⟩
  have hcard : δ*(M:ℝ) ≤ B.card := by
    change δ ≤ 𝔼 j : Fin M, F j.val at hmean
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range F] at hmean
    apply ((le_div_iff₀ (Nat.cast_pos.mpr hM : 0 < (M:ℝ))).mp hmean).trans
    calc
      ∑ j ∈ Finset.range M, F j = ∑ j ∈ B, F j := by
        rw [show B = (Finset.range M).filter (fun j => F j ≠ 0) by rfl, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs with hj
        · rfl
        · exact not_ne_iff.mp hj
      _ ≤ ∑ _j ∈ B, (1:ℝ) := Finset.sum_le_sum fun j hj =>
        hf _ (hbox j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      _ = _ := by simp
  by_contra! hlen
  obtain ⟨P,hP⟩ := Combinatorics.ArithmeticProgression.exists_of_density_nat (s+2) (by omega)
    δ hδ M hlen B (Finset.filter_subset _ _) hcard
  let a₀ : Fin 1 → ℤ := fun _ => ((b+q*P.start:ℕ):ℤ)
  let d₀ : Fin 1 → ℤ := fun _ => ((q*P.diff:ℕ):ℤ)
  have hd₀ : d₀ ≠ 0 := by
    intro h
    have hz : ((q*P.diff:ℕ):ℤ) = 0 := congrFun h 0
    exact (Nat.mul_ne_zero hq.ne' P.diff_ne_zero) (by exact_mod_cast hz)
  obtain ⟨i,hi⟩ := hfree a₀ d₀ hd₀
  have hm := Finset.mem_filter.mp (show P.term i ∈ B from hP i)
  have he : a₀ + (i.val:ℤ) • d₀ = fun _ => ((b+q*P.term i:ℕ):ℤ) := by
    funext j
    change ((b+q*P.start:ℕ):ℤ)+(i.val:ℤ)*((q*P.diff:ℕ):ℤ) = _
    simp only [Combinatorics.ArithmeticProgression.term,nsmul_eq_mul]
    push_cast
    ring
  rw [he] at hi
  exact hi ⟨hbox _ (Finset.mem_range.mp hm.1),hm.2⟩

/-- A degree-dependent power works simultaneously for every rank. This upper
bound on log N uses the finite Szemerédi threshold at any density δ ≤ a,
even when the global mean of f is much smaller than δ. -/
theorem scored_patch_length_cap (s : ℕ) (hs : 1 ≤ s) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ {p a δ : ℝ} {d N : ℕ}, 2 ≤ p → 0 < δ → δ ≤ a → a ≤ 1 →
      ∀ (f : (Fin 1 → ℤ) → ℝ),
      (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (A : PolynomialPatch (Fin 1) s d), relativePatchComplexity A ≤ p →
      Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A →
      Real.log N < (p+2)^J *
        (1+Real.log ((Combinatorics.ArithmeticProgression.densityTheoremBound (s+2) δ : ℝ)+1)) := by
  obtain ⟨C,P,hC,hP,reset⟩ := logarithmic_polynomial_patch_reset s
  obtain ⟨J,hJ,hbud⟩ := cutoff_budget s P C hP hC
  refine ⟨J,hJ,?_⟩
  intro p a δ d N hp hδ hδa ha f hf hfree A hcomp hscore
  let W := (p+2)^J
  let Z := Combinatorics.ArithmeticProgression.densityTheoremBound (s+2) δ
  let Q := (P:ℝ)*((d:ℝ)+1)^(2*s*s)
  let T := Real.log (2*C)+Real.log ((d:ℝ)+1)+2*p
  have hZ : 0 ≤ Real.log ((Z:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Z])
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hW : 0 < W := pow_pos (by linarith) _
  have hd : (d:ℝ) ≤ p := by
    unfold relativePatchComplexity at hcomp
    linarith [Real.log_nonneg (by linarith [A.kernel.lip.coe_nonneg] : (1:ℝ) ≤ 1+A.kernel.lip)]
  have hT : 0 ≤ T := by
    dsimp [T]
    linarith [Real.log_nonneg (by linarith : 1 ≤ 2*C),
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) d; linarith : 1 ≤ (d:ℝ)+1)]
  have hb : 4*Q*(T+2+(p+3)^2) ≤ W := by
    convert hbud hp hd (le_refl J) using 1
    dsimp [Q,T]
    ring
  have hsmall : 2*Q*T ≤ W := by
    nlinarith only [hb, mul_nonneg hQ.le hT, mul_nonneg hQ.le (sq_nonneg (p+3)),hQ.le]
  have hscale : 2*Q ≤ W := by
    nlinarith only [hb, mul_nonneg hQ.le hT, mul_nonneg hQ.le (sq_nonneg (p+3)),hQ.le]
  change Real.log N < W*(1+Real.log ((Z:ℝ)+1))
  by_cases hfit : 2*Q*T ≤ Real.log N
  · let F (n : ℕ) := f (fun _ => (n:ℤ))
    let B := A.onAffineLine (fun _ => 0) (fun _ => 1)
    have hF (n : ℕ) (hn : n < N) : F n ∈ Set.Icc (0:ℝ) 1 :=
      hf _ ((mem_integerBox _ _).mpr (fun _ => ⟨Int.natCast_nonneg _,by exact_mod_cast hn⟩))
    have hs' : Real.exp (-p) ≤ 𝔼 n : Fin N, (F n.val-a)*B.value (fun _ => (n.val:ℝ)) := by
      unfold relativePatchBoxScore at hscore
      rw [fin_one_box_expect] at hscore
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range
        (fun n => (F n-a)*B.value (fun _ => (n:ℝ)))]
      simpa [F,B,PolynomialPatch.onAffineLine_value] using hscore
    have hc := log_patch_reset_cost_le (by linarith : 0 < C) A.kernel.lip.coe_nonneg
      (Real.exp_pos (-p)) (relativePatchComplexity_kernel_bound A hcomp) le_rfl d
    have hroom : 2*((P*(d+1)^(2*s*s):ℕ):ℝ) *
        Real.log (2*C*((d:ℝ)+1)*((B.kernel.lip:ℝ)+1)/Real.exp (-p)) ≤ Real.log N := by
      push_cast
      exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*Q)).trans hfit
    obtain ⟨q,b,M,hq,hM,hin,hr,_,hm⟩ := reset d N B F hF a (Real.exp (-p))
      ⟨hδ.le.trans hδa,ha⟩ (Real.exp_pos _) hroom hs'
    have hterm := apFree_dense_progression_length hs hδ hq (by omega : 0 < M) f
      (fun x hx => (hf x hx).2) hfree hin (hδa.trans hm.le)
    push_cast at hr
    have hMR : (M:ℝ) < Z := by exact_mod_cast hterm
    have hlog : Real.log N / (2*Q) < Real.log ((Z:ℝ)+1) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr (hr.trans_lt (by linarith))
    have hcap := (div_lt_iff₀ (by positivity : 0 < 2*Q)).mp hlog
    nlinarith only [hcap,mul_le_mul_of_nonneg_right hscale hZ,hW]
  · nlinarith only [lt_of_not_ge hfit, hsmall, mul_nonneg hW.le hZ]


/-- For an input threshold bounded below by a fixed positive density, the
large-box case is impossible for every rank and every choice of coefficients.
The exponent may depend on the density floor and the degree alone. -/
theorem fixed_density_floor_excludes_scored_boxes (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {p a : ℝ} {d N : ℕ}, 2 ≤ p → δ ≤ a → a ≤ 1 →
      Real.exp ((p+2)^E) ≤ (N:ℝ) → ∀ (f : (Fin 1 → ℤ) → ℝ),
      (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (A : PolynomialPatch (Fin 1) s d), relativePatchComplexity A ≤ p →
      relativePatchBoxScore (fun _ : Fin 1 => N) f a A < Real.exp (-p) := by
  obtain ⟨J,hJ,H⟩ := scored_patch_length_cap s hs
  let L := 1+Real.log ((Combinatorics.ArithmeticProgression.densityTheoremBound (s+2) δ:ℝ)+1)
  let m := ⌈L⌉₊
  refine ⟨J+m,by omega,?_⟩
  intro p a d N hp hδa ha hN f hf hfree A hcomp
  by_contra! hscore
  have hcap := H hp hδ hδa ha f hf hfree A hcomp hscore
  change Real.log N < (p+2)^J*L at hcap
  have hm : L ≤ (p+2)^m := by
    have h2 : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    exact (Nat.le_ceil _).trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))
  have hn : (0:ℝ) < N := (Real.exp_pos _).trans_le hN
  have hlog := (Real.le_log_iff_exp_le hn).mpr hN
  rw [pow_add] at hlog
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm (pow_nonneg (by linarith) J)).trans hlog)) hcap

/-- The length cap also holds at the absolute target, with a power that depends
only on the degree, uniformly as both the input and target densities vary. -/
theorem absolute_target_length_cap (s : ℕ) (hs : 1 ≤ s) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {p a Λ δ : ℝ} {d₀ d N : ℕ}, 2 ≤ p → 0 ≤ a → 0 < δ → δ ≤ Λ → Λ ≤ 1 →
      RelativePatchAbsoluteRule s 1 p a Λ d₀ → ∀ (f : (Fin 1 → ℤ) → ℝ),
      (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (A : PolynomialPatch (Fin 1) s d), relativePatchComplexity A ≤ p →
      Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A →
      Real.log N < (p+2)^E *
        (1+Real.log ((Combinatorics.ArithmeticProgression.densityTheoremBound (s+2) δ : ℝ)+1)) := by
  obtain ⟨J,hJ,terminal⟩ := scored_patch_length_cap s hs
  obtain ⟨C,P,hC,hP,extract⟩ := absolute_slice_of_patch_reset s
  obtain ⟨K,hK,hbud⟩ := cutoff_budget s P C hP hC
  refine ⟨K+3*J,by omega,?_⟩
  intro p a Λ δ d₀ d N hp ha hδ hδΛ hΛ habs f hf hfree A hcomp hscore
  by_contra! hlog
  let Z := Combinatorics.ArithmeticProgression.densityTheoremBound (s+2) δ
  let L := 1+Real.log ((Z:ℝ)+1)
  have hL : 1 ≤ L := by
    have hh := Real.log_nonneg (show 1 ≤ (Z:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) Z])
    dsimp only [L]
    linarith
  let Q := (P:ℝ)*((d:ℝ)+1)^(2*s*s)
  let W := (p+3)^2
  let T := Real.log (2*C)+Real.log ((d:ℝ)+1)+2*(p+1)
  let t := p+2
  change t^(K+3*J)*L ≤ Real.log N at hlog
  have hd : (d:ℝ) ≤ p := by
    unfold relativePatchComplexity at hcomp
    linarith [Real.log_nonneg (by linarith [A.kernel.lip.coe_nonneg] : (1:ℝ) ≤ 1+A.kernel.lip)]
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hW : 2 ≤ W := by dsimp [W]; nlinarith [sq_nonneg p]
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have hT : 0 ≤ T := by
    dsimp [T]
    linarith [Real.log_nonneg (by linarith : 1 ≤ 2*C),
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) d; linarith : 1 ≤ (d:ℝ)+1)]
  have hsum : 4*Q*(T+W) ≤ t^K := hbud hp hd (le_refl K)
  have hbase : t^K ≤ Real.log N := (pow_le_pow_right₀ ht (by omega : K ≤ K+3*J)).trans
    ((le_mul_of_one_le_right (pow_nonneg (by linarith) _) hL).trans hlog)
  have hn : (0:ℝ) < N := by
    have h := (pow_pos (by linarith : 0 < t) K).trans_le hbase
    by_contra! hzero
    have hz : N = 0 := by exact_mod_cast (le_antisymm hzero (Nat.cast_nonneg N))
    simp [hz] at h
  have hfit : 2*Q*T ≤ Real.log N := by
    nlinarith only [hsum,hbase,mul_nonneg hQ.le hT,mul_nonneg hQ.le (by linarith : 0 ≤ W)]
  have hWQ : 4*Q*W ≤ t^K := by nlinarith only [hsum,mul_nonneg hQ.le hT]
  have hpowW : W+2 ≤ t^3 := by
    dsimp [W,t]
    nlinarith [mul_nonneg (sq_nonneg p) (by linarith : 0 ≤ p), sq_nonneg p]
  have hpow : (W+2)^J ≤ t^(3*J) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hpowW _
  have hu : 1 ≤ t^(3*J) := one_le_pow₀ ht
  have huL : 1 ≤ t^(3*J)*L := one_le_mul_of_one_le_of_one_le hu hL
  have hdom : W+(W+2)^J*L ≤ 2*W*(t^(3*J)*L) := by
    nlinarith only [mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ L),
      mul_nonneg (by linarith : 0 ≤ W-1) (sub_nonneg.mpr huL), hW, huL]
  have hroom : W+(W+2)^J*L ≤ Real.log N / (2*Q) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*Q)).mpr
    have H := mul_le_mul_of_nonneg_right hWQ (by linarith : 0 ≤ t^(3*J))
    rw [← pow_add] at H
    nlinarith only [mul_le_mul_of_nonneg_right H (by linarith : 0 ≤ L),hlog,mul_le_mul_of_nonneg_right hdom (by positivity : 0 ≤ 2*Q)]
  have hprime : W ≤ Real.log N/(2*Q) := by linarith [mul_nonneg (pow_nonneg (show 0 ≤ W+2 by linarith) J) (by linarith : 0 ≤ L)]
  obtain ⟨q,hq,S,d',G,hlen,_,hc,hsc⟩ := extract hp ha habs (by exact_mod_cast hn)
    f hf hfree A hcomp hscore hfit hprime
  let M := S.length 0
  have hlen' : Real.exp ((W+2)^J*L) ≤ (M:ℝ) := by
    apply le_trans _ (hlen 0)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by change (W+2)^J*L ≤ -W+Real.log N/(2*Q); linarith)
  have hshape : S.length = fun _ : Fin 1 => M := funext fun i =>
    congrArg S.length (Subsingleton.elim i 0)
  have hh := S.pullback_mem_Icc hf
  have hfr := S.pullback_apFree hq hfree
  have hbox : Real.exp (-W) ≤ relativePatchBoxScore S.length (S.integerPullback f) Λ G := by
    rw [relativePatchBoxScore_pullback]
    exact hsc
  rw [hshape] at hh hfr hbox
  have hcap := terminal hW hδ hδΛ hΛ _ hh hfr G hc hbox
  exact (not_lt_of_ge ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlen')).mpr hlen')) hcap

/-- A positive floor on the absolute target suffices even when a tends to zero.
The exponent depends only on the target floor and the degree. -/
theorem fixed_target_floor_excludes_scored_boxes (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {p a Λ : ℝ} {d₀ d N : ℕ}, 2 ≤ p → 0 ≤ a → δ ≤ Λ → Λ ≤ 1 →
      RelativePatchAbsoluteRule s 1 p a Λ d₀ →
      Real.exp ((p+2)^E) ≤ (N:ℝ) → ∀ (f : (Fin 1 → ℤ) → ℝ),
      (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (A : PolynomialPatch (Fin 1) s d), relativePatchComplexity A ≤ p →
      relativePatchBoxScore (fun _ : Fin 1 => N) f a A < Real.exp (-p) := by
  obtain ⟨J,hJ,H⟩ := absolute_target_length_cap s hs
  let L := 1+Real.log ((Combinatorics.ArithmeticProgression.densityTheoremBound (s+2) δ:ℝ)+1)
  let m := ⌈L⌉₊
  refine ⟨J+m,by omega,?_⟩
  intro p a Λ d₀ d N hp ha hδΛ hΛ habs hN f hf hfree A hcomp
  by_contra! hscore
  have hcap := H hp ha hδ hδΛ hΛ habs f hf hfree A hcomp hscore
  change Real.log N < (p+2)^J*L at hcap
  have hm : L ≤ (p+2)^m := by
    have h2 : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    exact (Nat.le_ceil _).trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))
  have hn : (0:ℝ) < N := (Real.exp_pos _).trans_le hN
  have hlog := (Real.le_log_iff_exp_le hn).mpr hN
  rw [pow_add] at hlog
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm (pow_nonneg (by linarith) J)).trans hlog)) hcap

end Erdos142Lifting
