import Erdos142SparseDescent

/-!
# Positive-rank lifting near the length cutoff

Thomas Fredrickson (@thomasfredrickson) with Codex. Uses OpenAI's logarithmic
polynomial patch reset (openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6)
as adapted in Erdos142SparseDescent, and the one-coordinate prime-block lift.
The input patch has arbitrary real coefficients in every row.
-/
namespace Erdos142Lifting
open OAI.Erdos3
open scoped BigOperators Classical

private theorem box_eq_fin (N : ℕ) (g : (Fin 1 → ℤ) → ℝ) :
    (𝔼 x ∈ integerBox (fun _ : Fin 1 => N), g x) = 𝔼 t : Fin N, g (fun _ => (t.val : ℤ)) := by
  rw [fin_one_box_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun n => g (fun _ => (n : ℤ)))]

/-- The global mean only needs to exceed a by twice the shortest useful
prime-block fraction. This holds at every input length above exp(U), for
every patch, regardless of the behavior of its phases. -/
theorem mean_surplus_lifting {s d₀ N : ℕ} {p a Λ U : ℝ}
    (hp : 2 ≤ p) (ha : 0 ≤ a) (hpU : p ≤ U)
    (habs : RelativePatchAbsoluteRule s 1 p a Λ d₀) (hN : Real.exp U ≤ (N:ℝ))
    (f : (Fin 1 → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2))
    (hmean : a+2*Real.exp (p-U) ≤ 𝔼 x ∈ integerBox (fun _ : Fin 1 => N), f x) :
    RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ U := by
  let x := Real.exp (p-U)*(N:ℝ)
  have hx : Real.exp p ≤ x := by
    have H := mul_le_mul_of_nonneg_left hN (Real.exp_pos (p-U)).le
    rwa [← Real.exp_add,sub_add_cancel] at H
  let m := ⌊x⌋₊
  have hfloor : (m:ℝ) ≤ x := Nat.floor_le ((Real.exp_pos _).le.trans hx)
  have hnext : x < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : 0 < m := by
    exact_mod_cast (show (0:ℝ) < m by linarith [Real.add_one_le_exp p])
  obtain ⟨P,hP,hmP,hPm⟩ := Nat.exists_prime_lt_and_le_two_mul m hm.ne'
  have hlt : (m:ℝ)+1 ≤ P := by exact_mod_cast hmP
  have hle : (P:ℝ) ≤ 2*m := by exact_mod_cast hPm
  have hrem : ((N%P:ℕ):ℝ) < 2*Real.exp (p-U)*N := by
    have := (show ((N%P:ℕ):ℝ) < P by exact_mod_cast Nat.mod_lt N hP.pos)
    dsimp [x] at hfloor
    linarith
  rw [fin_one_box_expect] at hmean
  have hn : (0:ℝ) < N := (Real.exp_pos _).trans_le hN
  obtain ⟨b,hb,hbm⟩ := exists_dense_block ha (fun n => f (fun _ => (n:ℤ)))
    (fun n hn => (hf _ ((mem_integerBox _ _).mpr (fun _ => ⟨Int.natCast_nonneg _,by exact_mod_cast hn⟩))).2)
    ((le_div_iff₀ hn).mp hmean) hrem
  let S : ResidueBoxSlice (fun _ : Fin 1 => N) 1 :=
    { start := fun _ => b*P, length := fun _ => P, inside := fun _ j hj => by
        rw [Nat.add_mul,Nat.one_mul] at hb; omega }
  have hdense : a ≤ 𝔼 x ∈ integerBox S.length, S.integerPullback f x := by
    change a ≤ 𝔼 x ∈ integerBox (fun _ : Fin 1 => P), S.integerPullback f x
    rw [fin_one_box_expect, le_div_iff₀ (Nat.cast_pos.mpr hP.pos)]
    change a*(P:ℝ) ≤ ∑ n ∈ Finset.range P, f (fun _ => ((b*P:ℕ):ℤ)+(1:ℤ)*(n:ℤ))
    simpa only [Nat.cast_add,one_mul] using hbm
  have out := habs S.length (fun _ => hP) (fun i j _ => Subsingleton.elim i j)
    (fun i j => by change P ≤ 2^(1+1)*P; omega) (fun _ => by change Real.exp p ≤ P; linarith)
    (S.integerPullback f) (S.pullback_mem_Icc hf) (S.pullback_apFree (by decide) hfree) hdense
  have hlen : ∀ i : Fin 1, Real.exp (-(U-p))*(N:ℝ) ≤ S.length i := by
    intro i
    change Real.exp (-(U-p))*(N:ℝ) ≤ P
    rw [neg_sub]
    exact (hnext.trans_le hlt).le
  simpa only [sub_add_cancel] using out.comp S (by decide) (sub_nonneg.mpr hpU) hlen

/-- Reset an arbitrary scored patch and apply the absolute rule. The output
score and complexity bounds depend only on p. The length bound holds on
arbitrarily large input boxes. -/
theorem absolute_slice_of_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
    ∀ {p a Λ : ℝ} {d₀ d N : ℕ}, 2 ≤ p → 0 ≤ a →
      RelativePatchAbsoluteRule s 1 p a Λ d₀ → 0 < N →
      ∀ (f : (Fin 1 → ℤ) → ℝ), (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (A : PolynomialPatch (Fin 1) s d), relativePatchComplexity A ≤ p →
      Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A →
      let Q : ℝ := (P : ℝ) * ((d : ℝ)+1)^(2*s*s)
      2*Q*(Real.log (2*C)+Real.log ((d:ℝ)+1)+2*(p+1)) ≤ Real.log N →
      (p+3)^2 ≤ Real.log N/(2*Q) →
      ∃ (q : ℕ), 0 < q ∧ ∃ (S : ResidueBoxSlice (fun _ : Fin 1 => N) q) (d' : ℕ)
        (G : PolynomialPatch (Fin 1) s d'),
        (∀ i, Real.exp (-((p+3)^2))*Real.exp (Real.log N/(2*Q)) ≤ S.length i) ∧
        d' ≤ d₀ ∧ relativePatchComplexity G ≤ (p+3)^2 ∧
        Real.exp (-((p+3)^2)) ≤ relativePatchSliceScore S f Λ G := by
  obtain ⟨C,P,hC,hP,hreset⟩ := logarithmic_polynomial_patch_reset s
  refine ⟨C,P,hC,hP,?_⟩
  intro p a Λ d₀ d N hp ha habs hN f hf hfree A hcomp hs Q hsize hprime
  let : NeZero N := ⟨hN.ne'⟩
  let σ := Real.exp (-(p+1))
  let F (n : ℕ) := f (fun _ => (n : ℤ))
  let B := A.onAffineLine (fun _ => 0) (fun _ => 1)
  let w (t : Fin N) := B.value (fun _ => (t.val : ℝ))
  have hF (t : ℕ) (ht : t < N) : F t ∈ Set.Icc (0:ℝ) 1 :=
    hf _ ((mem_integerBox _ _).mpr (fun _ => ⟨Int.natCast_nonneg _, by exact_mod_cast ht⟩))
  have hw (t : Fin N) := B.value_mem_Icc (fun _ => (t.val : ℝ))
  have hs₁ : Real.exp (-p) ≤ 𝔼 t : Fin N, (F t.val-a)*w t := by
    unfold relativePatchBoxScore at hs
    rw [box_eq_fin] at hs
    simpa only [F,w,B,PolynomialPatch.onAffineLine_value,one_mul,zero_add,Int.cast_natCast] using hs
  have hdbl : 2*σ ≤ Real.exp (-p) := by
    have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos (-(p+1))).le
    rw [← Real.exp_add, show -(p+1)+1 = -p by ring] at H
    dsimp [σ]; linarith
  have hσ : 0 < σ := Real.exp_pos _
  have hs₂ : σ ≤ 𝔼 t : Fin N, (F t.val-(a+σ))*w t := by
    have HH : (𝔼 t : Fin N, (F t.val-a)*w t) ≤ 𝔼 t : Fin N, ((F t.val-(a+σ))*w t + σ) := by
      apply Finset.expect_le_expect
      intro t _
      nlinarith [mul_le_mul_of_nonneg_left (hw t).2 hσ.le]
    rw [Finset.expect_add_distrib, Fintype.expect_const] at HH
    linarith
  have hb : a+σ ∈ Set.Icc (0:ℝ) 1 := ⟨add_nonneg ha hσ.le,
    (positive_patch_score_target_lt_one B F (fun t ht => (hF t ht).2) (hσ.trans_le hs₂)).le⟩
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hlog := log_patch_reset_cost_le (lt_of_lt_of_le zero_lt_one hC) A.kernel.lip.coe_nonneg hσ
    ((relativePatchComplexity_kernel_bound A hcomp).trans (Real.exp_le_exp.mpr (by linarith : p ≤ p+1)))
    (le_rfl : Real.exp (-(p+1)) ≤ σ) d
  have hbudget : 2*((P*(d+1)^(2*s*s) : ℕ) : ℝ) *
      Real.log (2*C*((d:ℝ)+1)*((B.kernel.lip:ℝ)+1)/σ) ≤ Real.log N := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*Q)).trans hsize
  obtain ⟨q,b,M,hq,hM,hin,hroot,_,hmean⟩ := hreset d N B F hF (a+σ) σ hb hσ hbudget hs₂
  push_cast at hroot
  change Real.exp (Real.log N/(2*Q)) ≤ (M:ℝ) at hroot
  let S : ResidueBoxSlice (fun _ : Fin 1 => N) q :=
    { start := fun _ => b, length := fun _ => M, inside := fun _ _ ht => hin _ ht }
  have hm : a+σ ≤ 𝔼 x ∈ integerBox (fun _ : Fin 1 => M), S.integerPullback f x := by
    rw [box_eq_fin]
    change a+σ ≤ 𝔼 t : Fin M, f (fun _ => (b:ℤ)+(q:ℤ)*(t.val:ℤ))
    simpa only [F,Nat.cast_add,Nat.cast_mul] using hmean.le
  have out := fin_one_prime_block_lift (p := p+1) (s := s) (N := M) (by linarith) ha (habs.mono (by linarith))
    (by simpa only [show p+1+2=p+3 by ring] using (Real.exp_le_exp.mpr hprime).trans hroot)
    (S.integerPullback f) (S.pullback_mem_Icc hf) (S.pullback_apFree hq hfree) hm
  rw [show p+1+2 = p+3 by ring] at out
  obtain ⟨q',hq',S',d',G,hlen,hr,hc,hsc⟩ := out
  refine ⟨q*q',Nat.mul_pos hq hq',S.comp S',d',G,?_,hr,hc,?_⟩
  · intro i
    exact (mul_le_mul_of_nonneg_left hroot (Real.exp_pos _).le).trans (hlen i)
  · rwa [← relativePatchSliceScore_comp]

/-- Extract an absolute slice from a completely arbitrary scored patch.
The inequalities on the root length are stated separately so the result
can also be used with a length budget other than a power of p+2. -/
theorem arbitrary_patch_lift_of_root_room (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
    ∀ {p a Λ U : ℝ} {d₀ d N : ℕ}, 2 ≤ p → 0 ≤ a →
      RelativePatchAbsoluteRule s 1 p a Λ d₀ → 0 < N →
      ∀ (f : (Fin 1 → ℤ) → ℝ), (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (A : PolynomialPatch (Fin 1) s d), relativePatchComplexity A ≤ p →
      Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A →
      let Q : ℝ := (P : ℝ) * ((d : ℝ)+1)^(2*s*s)
      2*Q*(Real.log (2*C)+Real.log ((d:ℝ)+1)+2*(p+1)) ≤ Real.log N →
      (p+3)^2 ≤ Real.log N/(2*Q) → (p+3)^2 ≤ U →
      Real.log N-U+(p+3)^2 ≤ Real.log N/(2*Q) →
      RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ U := by
  obtain ⟨C,P,hC,hP,H⟩ := absolute_slice_of_patch_reset s
  refine ⟨C,P,hC,hP,?_⟩
  intro p a Λ U d₀ d N hp ha habs hN f hf hfree A hcomp hs Q hsize hprime hU hlength
  obtain ⟨q,hq,S,d',G,hlen,hr,hc,hsc⟩ := H hp ha habs hN f hf hfree A hcomp hs hsize hprime
  refine ⟨q,hq,S,d',G,?_,hr,hc.trans hU,(Real.exp_le_exp.mpr (neg_le_neg hU)).trans hsc⟩
  intro i
  apply le_trans _ (hlen i)
  rw [← Real.exp_log (Nat.cast_pos.mpr hN : (0:ℝ) < N), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  dsimp only [Q] at hlength
  linarith

private theorem cutoff_budget (s P : ℕ) (C : ℝ) (hP : 0 < P) (hC : 1 ≤ C) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {p : ℝ} {d E : ℕ}, 2 ≤ p → (d:ℝ) ≤ p → K ≤ E →
      4*((P:ℝ)*((d:ℝ)+1)^(2*s*s)) *
        (Real.log (2*C)+Real.log ((d:ℝ)+1)+2*(p+1)+(p+3)^2) ≤ (p+2)^E := by
  let a := 2*s*s
  let Z := 4*(P:ℝ)*(Real.log (2*C)+5)
  let M := ⌈Z⌉₊
  refine ⟨M+a+2,by omega,?_⟩
  intro p d E hp hd hE
  let t := p+2
  have ht : 2 ≤ t := by dsimp [t]; linarith
  have hlogC : 0 ≤ Real.log (2*C) := Real.log_nonneg (by linarith)
  have hlogd : Real.log ((d:ℝ)+1) ≤ (d:ℝ) := by
    have H := Real.log_le_sub_one_of_pos (show 0 < (d:ℝ)+1 by positivity)
    linarith
  have hcoef : Z ≤ t^M := by
    have hc : (M : ℝ) ≤ (2 : ℝ)^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    exact (Nat.le_ceil Z).trans (hc.trans (pow_le_pow_left₀ (by norm_num) ht _))
  have hsmall : Real.log (2*C)+Real.log ((d:ℝ)+1)+2*(p+1)+(p+3)^2 ≤
      (Real.log (2*C)+5)*t^2 := by
    dsimp [t]
    have hsq : (1:ℝ) ≤ (p+2)^2 := by nlinarith [sq_nonneg p]
    nlinarith [mul_le_mul_of_nonneg_left hsq hlogC, sq_nonneg p]
  have hpow : ((d:ℝ)+1)^a ≤ t^a := pow_le_pow_left₀ (by positivity) (by dsimp [t]; linarith) _
  calc
    _ ≤ 4*((P:ℝ)*((d:ℝ)+1)^a)*((Real.log (2*C)+5)*t^2) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = Z * ((d:ℝ)+1)^a * t^2 := by dsimp [Z]; ring
    _ ≤ t^M * t^a * t^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef hpow (by positivity) (pow_nonneg (by linarith) _)) (sq_nonneg _)
    _ = t^(M+a+2) := by rw [pow_add,pow_add]
    _ ≤ t^E := pow_le_pow_right₀ (by linarith) hE

/-- For every degree s there is a uniform threshold exponent. At every larger
exponent E, the exact lifting conclusion holds throughout a right-hand
neighborhood of the cutoff, with the full target Λ and the absolute rank d₀.
This covers arbitrary positive-rank input patches, including uncontrolled layers. -/
theorem cutoff_window_lifting (s : ℕ) :
    ∃ P K : ℕ, 0 < P ∧ 2 ≤ K ∧ ∀ {E d d₀ N : ℕ} {p a Λ : ℝ},
      K ≤ E → 2 ≤ p → 0 ≤ a → RelativePatchAbsoluteRule s 1 p a Λ d₀ →
      let U := (p+2)^E
      let Q := (P:ℝ)*((d:ℝ)+1)^(2*s*s)
      Real.exp U ≤ (N:ℝ) → Real.log N ≤ U + U/(4*Q) →
      ∀ (f : (Fin 1 → ℤ) → ℝ), (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (A : PolynomialPatch (Fin 1) s d), relativePatchComplexity A ≤ p →
      Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A →
      RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ U := by
  obtain ⟨C,P,hC,hP,H⟩ := arbitrary_patch_lift_of_root_room s
  obtain ⟨K,hK,hbud⟩ := cutoff_budget s P C hP hC
  refine ⟨P,K,hP,hK,?_⟩
  intro E d d₀ N p a Λ hE hp ha habs U Q hN hupper f hf hfree A hcomp hscore
  have hpos : (0:ℝ) < N := (Real.exp_pos _).trans_le hN
  have hlo : U ≤ Real.log N := (Real.le_log_iff_exp_le hpos).mpr hN
  have hd : (d:ℝ) ≤ p := by
    unfold relativePatchComplexity at hcomp
    linarith [Real.log_nonneg (by linarith [A.kernel.lip.coe_nonneg] : (1:ℝ) ≤ 1+A.kernel.lip)]
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hP)
    (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) d; linarith : 1 ≤ (d:ℝ)+1))
  let T := Real.log (2*C)+Real.log ((d:ℝ)+1)+2*(p+1)
  let V := (p+3)^2
  have hT : 0 ≤ T := by
    dsimp [T]
    linarith [Real.log_nonneg (by linarith : 1 ≤ 2*C),
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) d; linarith : 1 ≤ (d:ℝ)+1)]
  have hV : 0 ≤ V := sq_nonneg _
  have Hsum : 4*Q*(T+V) ≤ U := hbud hp hd hE
  have hfit : 2*Q*T ≤ Real.log N := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ Q) hT, mul_nonneg (by linarith : 0 ≤ Q) hV]
  have hVR : V ≤ U/(4*Q) := (le_div_iff₀ (by linarith : 0 < 4*Q)).mpr (by
    nlinarith [mul_nonneg (by linarith : 0 ≤ Q) hT])
  have hroom : U/(4*Q)+U/(4*Q) ≤ Real.log N/(2*Q) := by
    rw [← add_div]
    apply (div_le_div_iff₀ (by linarith : 0 < 4*Q) (by linarith : 0 < 2*Q)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (by linarith : 0 ≤ Q)]
  apply H hp ha habs (by exact_mod_cast hpos) f hf hfree A hcomp hscore hfit
  · linarith
  · nlinarith [mul_nonneg (by linarith : 0 ≤ Q) hT, mul_nonneg (by linarith : 0 ≤ Q-1) hV]
  · linarith

/-- At bounded input rank the multiplicative window in log N has a fixed
positive width independent of the density parameter, all coefficients and E. -/
theorem bounded_rank_cutoff_window (s r : ℕ) :
    ∃ (ε : ℝ) (K : ℕ), 0 < ε ∧ 2 ≤ K ∧ ∀ {E d d₀ N : ℕ} {p a Λ : ℝ},
      d ≤ r → K ≤ E → 2 ≤ p → 0 ≤ a → RelativePatchAbsoluteRule s 1 p a Λ d₀ →
      let U := (p+2)^E
      Real.exp U ≤ (N:ℝ) → Real.log N ≤ (1+ε)*U →
      ∀ (f : (Fin 1 → ℤ) → ℝ), (∀ x ∈ integerBox (fun _ : Fin 1 => N), f x ∈ Set.Icc (0:ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Fin 1 => N) ∧ f x ≠ 0} (s+2) →
      ∀ (A : PolynomialPatch (Fin 1) s d), relativePatchComplexity A ≤ p →
      Real.exp (-p) ≤ relativePatchBoxScore (fun _ : Fin 1 => N) f a A →
      RelativePatchSliceConclusion s (fun _ : Fin 1 => N) f Λ d₀ U := by
  obtain ⟨P,K,hP,hK,H⟩ := cutoff_window_lifting s
  let Z (n : ℕ) := 4*((P:ℝ)*((n:ℝ)+1)^(2*s*s))
  have hZ (n : ℕ) : 0 < Z n := by dsimp [Z]; positivity
  refine ⟨(Z r)⁻¹,K,inv_pos.mpr (hZ r),hK,?_⟩
  intro E d d₀ N p a Λ hdr hE hp ha habs U hN hw
  apply H hE hp ha habs hN
  have hden : Z d ≤ Z r := by
    dsimp [Z]
    gcongr
  have hu : 0 ≤ U := pow_nonneg (by linarith) _
  calc
    _ ≤ (1 + (Z r)⁻¹)*U := hw
    _ = U + U / Z r := by rw [div_eq_mul_inv]; ring
    _ ≤ U + U / Z d := add_le_add le_rfl (div_le_div_of_nonneg_left hu (hZ d) hden)

end Erdos142Lifting
