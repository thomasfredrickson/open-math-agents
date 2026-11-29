import FixedSourcePatch
import PackingIsolated

/-! Thomas Fredrickson with Codex. The sparse window follows from one patch
on one chosen maximizing set at each size. The choice is independent of the
reserve parameter. The same set supplies the indicator used by the reset. -/
open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3 Real MvPolynomial Set
open scoped NNReal BigOperators
namespace R1Max
def OneMaximizer : Prop :=
  ∀ k : ℕ, 4 ≤ k → 
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∃ A K B D T : ℝ, 1 < A ∧ 2 ≤ K ∧ 0 < B ∧ 0 < D ∧
  ∀ (N : ℕ), 1 < N → 0 < Erdos142.r k N →
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = Erdos142.r k N ∧
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) ∧
  let α := (S.card : ℝ) / N
  let p := max 2 (log (2*N/(S.card : ℝ)))
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  T < p →
  p^β + log 2 ≤ log (log N) → ∃ (d M a q : ℕ) (U : ℝ) (g : ℕ → ℝ), patch d U g ∧ 0 < q ∧
    (∀ i < M, a+q*i < N) ∧ 1 ≤ U ∧ log N-U ≤ log M ∧
    log (d+1 : ℝ) ≤ B*log (2+p) ∧ log U ≤ D*p^(1/4 : ℝ)*log (2+p) ∧
    exp (-U) ≤ 𝔼 i : Fin M, ((if a+q*i.val+1 ∈ S then 1 else 0) -
      A^(2^⌊t*log p⌋₊)/2*α) * g i.val

theorem sparse : OneMaximizer → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1.H2 := by
  intro hsource hreset k hk
  obtain ⟨A,K,B,D,Ts,hA,hK,hB,hD,source⟩ := hsource k hk
  obtain ⟨Tr,Cr,reset⟩ := hreset k hk A K B D hA hK hB hD
  let β := 1 - 1/(4*log K)*log 2/2
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hKlog : log 2 ≤ log K := log_le_log (by norm_num) hK
  have hKpos : 0 < log K := hl.trans_le hKlog
  have hfrac : 0 < 1/(4*log K)*log 2 := by positivity
  have hupper : 1/(4*log K)*log 2 ≤ 1 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hb : 0 ≤ β := by dsimp [β]; linarith
  have hlt : β < 1 := by dsimp [β]; linarith
  obtain ⟨D',hF⟩ := OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.power_reserve hb hlt
  refine ⟨(· ^ β),max Ts Tr+1,D',max Cr (log 2),hF,?_⟩
  intro p valid C hC N V hv hp hinv
  obtain ⟨hN,hne,hsub,hfree⟩ := hv
  have hk' : 1 < k := by omega
  have card_le : V.card ≤ r k N := card_le_r hsub ((apFree_iff hk').mpr hfree)
  have rpos := hne.card_pos.trans_le card_le
  obtain ⟨S,hS,hcard,hSfree,src⟩ := source N hN rpos
  have hnS : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ rpos)
  have hnorm : p N S ≤ p N V := by
    apply max_le_max_left
    apply log_le_log (by positivity)
    apply div_le_div_of_nonneg_left (by positivity)
    · exact_mod_cast hne.card_pos
    · exact_mod_cast (card_le.trans_eq hcard.symm)
  have hcap : (p N S)^β+C ≤ log (log N) :=
    (add_le_add_left (rpow_le_rpow (by exact le_trans (by norm_num) (le_max_left _ _)) hnorm hb) _).trans hinv
  by_cases small : p N S ≤ max Ts Tr
  · exact ⟨N,S,⟨hN,hnS,hS,hSfree⟩,hcap,by linarith⟩
  have active : max Ts Tr < p N S := lt_of_not_ge small
  have hseed := src ((le_max_left _ _).trans_lt active)
    (le_trans (add_le_add_right ((le_max_right _ _).trans hC) _) hcap)
  obtain ⟨M,B,hM,hnB,hsB,hfB,hgain,hnext⟩ := reset N S hN hnS hS hSfree
    ((le_max_right _ _).trans_lt active) C ((le_max_left _ _).trans hC) hcap hseed
  exact ⟨M,B,⟨hM,hnB,hsB,hfB⟩,hnext,hgain.trans hnorm⟩

theorem one_maximizer : OneMaximizer := by
  classical
  intro k hk patch
  obtain ⟨A,K,B,D,T,hA,hK,hB,hD,s⟩ := R1Fixed.published_fixed_set_patch k hk
  refine ⟨A,K,B,D,T,hA,hK,hB,hD,?_⟩
  intro N hN hr
  obtain ⟨S,hsub,hfree,hc⟩ := exists_maximizer (by omega : 1<k) N
  have hno := (apFree_iff (by omega : 1<k)).mp hfree
  refine ⟨S,hsub,hc.symm,hno,?_⟩
  exact s N S hN (Finset.card_pos.mp (hc ▸ hr)) hsub hno

theorem window_from_one_maximizer : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1.H2 :=
  sparse one_maximizer GainChainPacking.CheckedPacking

end R1Max
#print axioms R1Max.one_maximizer
#print axioms R1Max.window_from_one_maximizer
