import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1
import OneMaxDyadicEndpoint
import OAI.Combinatorics.Progressions.Results.Conclusions

/-! At the true manuscript dimension, the published initial absolute rule supplies H1 and the published relative power alone supplies H2. OpenAI supplied the mathematics and Lean proof. Thomas Fredrickson with Codex supplied this registry specialization. -/
namespace R1ManuscriptBox
open Real Erdos142 Filter Set MvPolynomial
open scoped BigOperators NNReal Classical
open OAI.Erdos3

private noncomputable def Box (s : ℕ) (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) : Prop :=
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧ (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧
    Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
    (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
    d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
      (f (fun i => (u i+q*(t i).val : ℕ)) - b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))

private noncomputable def Prime (s n k : ℕ) (x a b : ℝ) (D : ℕ) : Prop :=
    ∀ (N : Fin n → ℕ), (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) → (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Box s (Fin n) x b N f D

private theorem box_iff {I : Type} [Fintype I] {s D : ℕ} {x b : ℝ} {N : I → ℕ} {f : (I → ℤ) → ℝ} :
    Box s I x b N f D ↔ RelativePatchSliceConclusion s N f b D x := by
  constructor
  · rintro ⟨q,d,M,u,w,F,φ,L,hq,hin,hM,hd,hmono,hw,hF,hφ,hs,hl,hx,hscore⟩
    let slice : ResidueBoxSlice N q := ⟨u,M,hin⟩
    let A : PolynomialPatch I s d :=
      ⟨w,fun i => (hw i).1,fun i => (hw i).2,hmono,⟨F,hF⟩,
       ⟨φ,fun t => (hφ t).1,fun t => (hφ t).2,hs,L,hl⟩⟩
    exact ⟨q,hq,slice,d,A,hM,hd,hx,hscore⟩
  · rintro ⟨q,hq,slice,d,A,hM,hd,hx,hscore⟩
    exact ⟨q,d,slice.length,slice.start,A.weight,A.form.center,A.kernel.value,A.kernel.lip,
      hq,slice.inside,hM,hd,A.weight_mono,fun i => ⟨A.weight_pos i,A.weight_le i⟩,
      A.form.degree,fun t => ⟨A.kernel.nonneg t,A.kernel.le_one t⟩,A.kernel.support,
      A.kernel.lipschitz,hx,hscore⟩

private theorem prime_iff {s n k D : ℕ} (he : k=s+2) {x a b : ℝ} :
    Prime s n k x a b D ↔ RelativePatchAbsoluteRule s n x a b D := by
  subst k
  constructor
  · intro h N hp hi hc hN f hf hfree hm
    exact box_iff.mp (h N hp hi hc hN f hf hfree hm)
  · intro h N hp hi hc hN f B S hf hfree hm
    exact box_iff.mpr (h N hp hi hc hN f hf hfree hm)

theorem native_seed : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro k hk s n Q P
  have he : k = s+2 := by dsimp only [s]; omega
  letI : NeZero n := ⟨(VectorPolynomial.scalarNativeDimension_pos s).ne'⟩
  obtain ⟨C,hC,ξ,hξ,absolute⟩ := exists_initial_relative_absolute_rule n k (by omega)
  refine ⟨C,1+ξ,hC,by linarith,?_⟩
  intro p hp a ha
  apply (prime_iff (n:=n) he).mpr
  exact absolute hp ha

theorem native_lift (power : ∀ s : ℕ, 1 ≤ s → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
    ∃ E : ℕ, 2 ≤ E ∧ RelativePatchPowerInductionRule s (VectorPolynomial.scalarNativeDimension s) s τ E) :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro k hk s n Q P H hH
  have he : k=s+2 := by dsimp only [s]; omega
  have hs : 1 ≤ s := by dsimp only [s]; omega
  letI : NeZero n := ⟨(VectorPolynomial.scalarNativeDimension_pos s).ne'⟩
  obtain ⟨τ,hτ,hhalf,hκ,hκ1,_,hκH⟩ := exists_relative_amplification_discount s hH
  obtain ⟨E,hE,rel⟩ := power s hs τ hτ hhalf
  change RelativePatchPowerInductionRule s n s τ E at rel
  let κ := (1-τ)^(s+1)
  refine ⟨κ,E,hκ,hκ1,hκH,hE,?_⟩
  intro x a b D hx hn ha hab hb hfirst
  have first := (prime_iff (n:=n) he).mp hfirst
  constructor
  · intro N V hN hne hsub hfree hmean hsize
    have hv : APFree (V : Set ℕ) (s+2) := by rw [←he]; exact hfree
    let S : APFreeInterval (s+2) := ⟨N,hN,V,hsub,hne,hv⟩
    have hm : 2*a ≤ 𝔼 z ∈ integerBox (fun _ : Unit => N), S.integerIndicator z := by
      rw [show N = S.length from rfl,S.integerIndicator_mean]
      exact hmean.ge
    change Box s Unit ((2+x)^E) (κ*b) (fun _ => N) S.integerIndicator D
    apply (box_iff (s:=s) (I:=Unit)).mpr
    simpa only [add_comm x 2] using rel.of_mean_increment hx ha hab hb first Unit (by simpa using (by linarith : 1 ≤ x))
      (fun _ => N) (fun _ => by simpa only [add_comm x 2] using hsize) S.integerIndicator
      (fun z _ => S.integerIndicator_mem_Icc z) (S.integerIndicator_apFree (by omega)) hm
  · intro G heq hG hraw hsecond
    subst b
    have second := (prime_iff (n:=n) he).mp hsecond
    have updated := rel.amplify hx hn hG ha hraw first second
    have hc : x+(x+2)^E ≤ (2+x)^(E+1) := by
      simpa only [add_comm x 2] using amplificationResource_room (by linarith : 0 ≤ x) E
    apply (prime_iff (n:=n) he).mpr
    have hh : κ*G*(G*a) = κ*G^2*a := by ring
    rw [hh]
    exact updated.mono hc

theorem published_lift : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1.H2 := native_lift exists_manuscriptRelativePatchPower

end R1ManuscriptBox
#print axioms R1ManuscriptBox.native_seed
#print axioms R1ManuscriptBox.native_lift
#print axioms R1ManuscriptBox.published_lift

theorem R1ManuscriptBox.exact_h2 : OMA.R_Erdos142_erdos_142_variants_lower_R3.H2 :=
  R1Dyadic.endpoint_of_max_source (OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1.main R1ManuscriptBox.native_seed R1ManuscriptBox.published_lift)
#print axioms R1ManuscriptBox.exact_h2
