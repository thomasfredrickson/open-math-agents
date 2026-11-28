import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1
import PatchSourceBridge

/-! Thomas Fredrickson with Codex. The R3 patch producer implies the affine
density increment of Nicholas Wierenga's R1 reduction. On the exact pending
reduction in PR 36674, by mijuny, the same witness feeds the R2 pointwise route. -/
namespace Erdos142PatchInterface
open OAI.Erdos3 Real
open scoped BigOperators NNReal

lemma affine_preimage_unshift {S : Finset ℕ} {N : ℕ} (hs : S ⊆ Finset.Icc 1 N)
    (a q m : ℕ) :
    progressionPreimage (unshift N S) a q m =
      unshift m ((Finset.Icc 1 m).filter (fun i => (a+1)+(i-1)*q ∈ S)) := by
  ext i
  simp only [progressionPreimage, unshift, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc, Nat.add_sub_cancel, Nat.mul_comm i q]
  constructor
  · rintro ⟨hi,_,h⟩
    exact ⟨hi,⟨by omega,by omega⟩,by simpa only [Nat.add_right_comm a 1] using h⟩
  · rintro ⟨hi,_,h⟩
    have hm : a+q*i+1 ∈ S := by simpa only [Nat.add_right_comm a 1] using h
    have hbound := (Finset.mem_Icc.mp (hs hm)).2
    exact ⟨hi,by omega,hm⟩

theorem affine_descent_of_patch_source
    (source : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1.H1 := by
  intro k hk
  obtain ⟨A,K,B,D,Ts,hA,hK,hB,hD,src⟩ := source k hk
  obtain ⟨c,T,Cmin,_,_,descent⟩ := subquadratic_patch_descent (k-2)
    (by norm_num : (0:ℝ)<1) (show 1 < 1*A by simpa using hA) hK
    (le_refl (1:ℝ)) (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<1) hB hD
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlogK := log_le_log (by norm_num : (0:ℝ)<2) hK
  have hpos := hl.trans_le hlogK
  have hfrac : 0 < t * log 2 := by dsimp [t]; positivity
  have hupper : t * log 2 ≤ 1 := by
    dsimp [t]
    rw [one_div,inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨β,1,max Ts T,max (log 2) Cmin,by dsimp [β]; linarith,
    by dsimp [β]; linarith,by norm_num,?_⟩
  intro C hC N S hN hs hnon hf p hT hinv
  let α := (S.card:ℝ)/N
  have hne := Finset.card_pos.mp hnon
  have hinvSrc : p^β+log 2 ≤ log (log N) := by
    simpa only [one_mul] using (le_trans (add_le_add_right ((le_max_left _ _).trans hC) _)
      (show p^β + C ≤ log (log N) by simpa only [one_mul] using hinv))
  have hcert := src N S hN hne hs hf ((le_max_left _ _).trans_lt hT) hinvSrc
  obtain ⟨d,M,a,q,U,g,hpatch,hq,hinside,hU,hlen,hrank,hlog,hscore⟩ := hcert
  obtain ⟨w,P,φ,L,hw,hwgt,hdeg,hφ,hsupp,hLip,hcost,hval⟩ := hpatch
  let Q : PolynomialPatch Unit (k-2) d :=
    ⟨w,fun i => (hwgt i).1,fun i => (hwgt i).2,hw,⟨P,hdeg⟩,
      ⟨φ,fun x => (hφ x).1, fun x => (hφ x).2,hsupp,L,hLip⟩⟩
  have hg (i : ℕ) : g i = Q.value (fun _ => (i:ℝ)) := hval i
  let X := asInterval hN hne hs hf
  have hx : X.density = α := by
    change (unshift N S).card / (N : ℝ) = _
    rw [unshift_card hs]
  have hp : X.parameter = p := by rw [interval_parameter]; change max 2 (log (2 * N / ((unshift N S).card:ℝ))) = _; rw [unshift_card hs]
  have hmean : (𝔼 i : Fin N, intervalIndicator X.points i.val) = α :=
    (mean_intervalIndicator X.subset).trans hx
  have hα : 0 < α := hx ▸ X.density_pos
  have hαp : densityParameter (𝔼 i : Fin N, intervalIndicator X.points i.val) = p := by
    rw [hmean,← hx]; exact hp
  have indicator (i : ℕ) : intervalIndicator X.points i = (if i+1 ∈ S then 1 else 0) := by
    simp only [intervalIndicator, X, asInterval, unshift_mem hs]
  have hinv' : (1:ℝ) * p^(1 - (gainExponent K - levelCoefficient K * log 1) / 2) + C ≤ log (log N) := by
    simpa [β,t,gainExponent,levelCoefficient] using hinv
  have hrank' : log ((d:ℝ)+1) ≤ B * p^(levelCoefficient K * log 1) * log (2+p) := by simpa using hrank
  have hsco : exp (-U) ≤ 𝔼 i : Fin M, (intervalIndicator X.points (a + q*i.val) -
      (1 * amplificationGain 1 A ⌊levelCoefficient K * log p⌋₊ / 2) *
      (𝔼 j : Fin N, intervalIndicator X.points j.val)) * Q.value (fun _ => (i.val:ℝ)) := by
    rw [hmean]
    simpa only [indicator,← hg,amplificationGain_closed (by norm_num : (1:ℝ) ≠ 0),
      one_mul,inv_one,levelCoefficient,t] using hscore
  obtain ⟨q',a',m,hq',hm,hinside',hpositive,_,hgain,hnext⟩ := descent C ((le_max_right _ _).trans hC) p ((le_max_right _ _).trans_lt hT).le
    d N M a q U Q (intervalIndicator X.points) hN hq hinside
    (fun i _ => intervalIndicator_mem_Icc X.points i) hU hlen hcost hrank' hlog hinv'
    (hmean ▸ hα) hαp hsco
  have hnewmean := mean_progression_indicator X.points a' q' m
  have hpos : 0 < intervalDensity m (progressionPreimage X.points a' q' m) := hnewmean ▸ hpositive
  let Y := X.reindex a' q' m hq' hm hpos
  let V := (Finset.Icc 1 m).filter (fun i => (a'+1)+(i-1)*q' ∈ S)
  have hsV : V ⊆ Finset.Icc 1 m := Finset.filter_subset _ _
  have heq : Y.points = unshift m V := affine_preimage_unshift hs a' q' m
  have hsz : V.card = Y.points.card := heq ▸ (unshift_card hsV).symm
  refine ⟨a'+1,q',m,hq',hm,?_,?_⟩
  · intro i hi
    have ⟨hil,hiu⟩ := Finset.mem_Icc.mp hi
    have hbound := hinside' (i-1) (by omega)
    apply Finset.mem_Icc.mpr
    rw [Nat.mul_comm (i-1) q']
    omega
  · refine ⟨hsz ▸ Y.nonempty.card_pos,?_,?_⟩
    · change max 2 (log (2*m/(V.card:ℝ))) + 1 ≤ p
      rw [hsz]
      change max 2 (log (2*Y.length/(Y.points.card:ℝ))) + 1 ≤ p
      rw [← interval_parameter Y]
      change densityParameter (intervalDensity m (progressionPreimage X.points a' q' m))+1 ≤ p
      rwa [← hnewmean]
    · change 1 * (max 2 (log (2*m/(V.card:ℝ))))^β + C ≤ log (log m)
      rw [hsz]
      change 1 * (max 2 (log (2*Y.length/(Y.points.card:ℝ))))^β+C ≤ log (log m)
      rw [← interval_parameter Y]
      change 1 * densityParameter (intervalDensity m (progressionPreimage X.points a' q' m)) ^ β + C ≤ log (log m)
      rw [← hnewmean]
      simpa only [β,t,gainExponent,levelCoefficient,log_one,mul_zero,sub_zero] using hnext

theorem pointwise_of_patch_source_and_terminal
    (source : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.H1)
    (terminal : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1.H2) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1.main
    (affine_descent_of_patch_source source) terminal

/-- The same missing prime seed and positive-rank input feed two independent
branches. The second argument is the fixed-density terminal theorem already
proved in the registry and by the shorter Dahia port. -/
theorem density_bounds_of_prime_seed_and_positive_rank
    (inputs : ∀ s : ℕ, 2 ≤ s →
      PrimeBoxPatch (Fin 1) (s+2) ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
        ∃ E : ℕ, 2 ≤ E ∧ Erdos142Lifting.OneCoordinatePositiveLifting s τ E)
    (terminal : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1.H2) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1.H2 ∧
      OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1 := by
  have src := source_of_prime_seed_and_positive_rank inputs
  exact ⟨OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1.main
    (affine_descent_of_patch_source src) terminal,
    pointwise_of_patch_source_and_terminal src terminal⟩

end Erdos142PatchInterface
