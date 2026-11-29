import ScalarTail
import ScalarProducer
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Exact two-sided replay for the R1 registry reduction. Source mathematics by OpenAI; extraction and integration by Thomas Fredrickson with Codex. -/
namespace Erdos142Scalar
open Real Set OAI.Erdos3 Erdos142Integral
open scoped Pointwise NNReal BigOperators Classical
theorem inverse : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro A almost kernel energy s hs
  have h : Erdos142Period.Input := by
    intro N _ B S L M hB hS hL q hq u hu
    exact almost ⟨N,Nat.pos_of_ne_zero (NeZero.ne N)⟩ B S L M hB hS hL q hq u hu
  obtain ⟨C,hC,inv⟩ := fromPublished h kernel energy s hs
  refine ⟨C,hC,?_⟩
  intro n p hp f hf d m y hcube
  exact inv hp f hf hcube

theorem remaining : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
  intro A V
  choose K hK using fun s => offset (ChartAt s) (chart s)
  have budget (s : ℕ) (e : ℝ) := offset (P := 1 ≤ s ∧ e ∈ Ioo (0:ℝ) 1 ∧ Erdos142Scalar.Input)
    (ShiftAt s e) (fun h => Erdos142ScalarDerived.OAI.Erdos3.exists_cyclicShiftComparison_translated h.2.2 s h.1 h.2.1.1 h.2.1.2)
  choose C hC using budget
  refine ⟨K,C,?_⟩
  intro n G
  let T : ℕ → ℝ →o Set (G → ℝ≥0) := fun s => ⟨
    (fun p => {v | PositiveCyclicNiltest.{0} s n p (fun x => (v x : ℝ))}),
    fun p q hp v hv => hv.mono le_rfl hp⟩
  refine ⟨T,?_,?_⟩
  · intro s
    let D := RationalTorus.trivialNilmanifold 0
    let V := RationalFilteredNilmanifold.Niltest.const D (fun _ : Unit => 1) 1
    apply PositiveCyclicNiltest.of_test D (Nat.zero_le s) V
    · intro z; norm_num [V,RationalFilteredNilmanifold.Niltest.const]
    · exact RationalTorus.trivialNilmanifold_const_one_complexity 0 _ le_rfl
    · intro x; simp [V,RationalFilteredNilmanifold.Niltest.evalCyclic]
  intro s hs
  refine ⟨?_,?_⟩
  · intro inv e he p hp y ho hN f J g I hf hJ hg tests
    have input : Erdos142Scalar.Input := by
      intro l hl
      obtain ⟨k,hk,test⟩ := inv l hl
      refine ⟨k,hk,?_⟩
      intro m _ u hu F hF hm
      exact test ⟨m,Nat.pos_of_ne_zero (NeZero.ne m)⟩ u hu F hF hm
    have shift := hC s e ⟨hs,he,input⟩
    have cmp : CyclicNiltestUpperComparison.{0} s n y (exp (-y)) f (fun _ => g) := by
      intro L _ _ degree dim _ _ _ _ D hd V hv hc
      let v := fun x => (V.evalCyclic n (fun _ => x)).re
      have vp : PositiveCyclicNiltest.{0} s n y v :=
        PositiveCyclicNiltest.of_test D hd V hv hc (fun _ => rfl)
      let u : G → ℝ≥0 := fun x => ⟨v x,(vp.unit_interval x).1⟩
      exact tests u vp
    obtain ⟨E,hE,good⟩ := shift n hp ho hN f (fun _ => g) J (fun x => ⟨hf.1 x,hf.2 x⟩)
      (fun _ => ⟨by linarith [hg.1],hg.2⟩) (fun x => ⟨hJ.1 x,hJ.2 x⟩) cmp
    exact ⟨E,hE,fun h hh v hv => good h hh (fun x => (v x : ℝ)) hv h⟩
  intro q hq v hv c t F y hscore
  obtain ⟨d,w,P,b,L,hw,deg,poly,hv0,sup,lip,bd,det⟩ := hK s hs n q hq (fun x => (v x : ℝ)) hv c t F hscore
  let g (u : G) : ℝ := ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-MvPolynomial.aeval
    (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))
  exact ⟨fun x => (g x:ℂ),⟨d,w,P,b,L,hw,deg,poly,hv0,sup,lip,bd,fun _ => rfl⟩,det⟩

theorem replay : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.main inverse remaining
end Erdos142Scalar
#print axioms Erdos142Scalar.inverse
#print axioms Erdos142Scalar.remaining
#print axioms Erdos142Scalar.replay
