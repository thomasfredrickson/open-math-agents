import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1
import OAI.Combinatorics.Progressions.Model
import OAI.Combinatorics.Progressions.Polynomial.PolynomialPatchProductBudget
import OAI.Combinatorics.Progressions.Estimates.AmplificationFinalCostGrowth
import OAI.Combinatorics.Progressions.Estimates.UniformRelativePatchSource
import OAI.Combinatorics.Progressions.Estimates.CanonicalEmptyLayerGeometry

import OAI.Combinatorics.Progressions.Results.Conclusions

open Erdos142 OAI.Erdos3 Real
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped BigOperators

/-- The patch is scored against the same one-based set supplied by the caller.
This includes any fixed cardinality maximizer. OpenAI supplied the patch theorem;
Thomas Fredrickson with Codex supplied the R1 registry bridge. -/
theorem R1Fixed.patch_of_source
    (source : ∀ s : ℕ, 1 ≤ s → ∃ κ H₀ K B D pmin : ℝ,
      0 < κ ∧ 1 < κ*H₀ ∧ 2 ≤ K ∧ 0 < B ∧ 0 < D ∧
      SubquadraticPatchSource (s+2) s κ H₀ K 1 1 B D pmin (log 2)) :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.H1 := by
  intro k hk patch
  have he : k-2+2 = k := Nat.sub_add_cancel (by omega)
  obtain ⟨κ,H,K,B,D,T,hκ,hH,hK,hB,hD,hs⟩ := source (k-2) (by omega)
  rw [he] at hs
  refine ⟨κ*H,K,B,D,T,hH,hK,hB,hD,?_⟩
  intro N S α p t β hN hne hS hno hT hsize
  let V := (Finset.range N).filter (fun i => i+1 ∈ S)
  have hVcard : V.card = S.card := by
    apply Finset.card_bij (fun i _ => i+1)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; omega
    · intro y hy
      have hh := Finset.mem_Icc.mp (hS hy)
      exact ⟨y-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [Nat.sub_add_cancel hh.1] using hy⟩,by omega⟩
  have hVfree : APFree (V : Set ℕ) k := by
    rintro ⟨a,d,hd,h⟩
    refine hno ⟨a+1,d,hd,fun i hi => ?_⟩
    have h' := (Finset.mem_filter.mp (h i hi)).2
    change a+1+i*d ∈ S
    simpa only [Nat.add_right_comm] using h'
  let X : APFreeInterval k :=
    ⟨N,hN,V,Finset.filter_subset _ _, Finset.card_pos.mp (hVcard.symm ▸ hne.card_pos),hVfree⟩
  have ha : X.density = α := by
    simp only [X,APFreeInterval.density,intervalDensity,hVcard,α]
  have hp : X.parameter = p := by
    simp only [APFreeInterval.parameter,ha,densityParameter,p,α,div_div_eq_mul_div]
  obtain ⟨d,M,a,q,U,Q,hq,hin,hU,hlen,hL,hd,hcost,hscore⟩ := hs X (hp ▸ hT.le)
    (by simpa only [X, hp, log_one, mul_zero, sub_zero,one_mul,gainExponent,levelCoefficient,β,t] using hsize)
  refine ⟨d,M,a,q,U,fun n => Q.value (fun _ => (n:ℝ)),
    ⟨Q.weight,Q.form.center,Q.kernel.value,Q.kernel.lip,Q.weight_mono,
     fun i => ⟨Q.weight_pos i,Q.weight_le i⟩,Q.form.degree,
     fun z => ⟨Q.kernel.nonneg z,Q.kernel.le_one z⟩,Q.kernel.support,Q.kernel.lipschitz,hL,fun _ => rfl⟩,
    hq,hin,hU,hlen,?_,?_,?_⟩
  · simpa only [hp,log_one,mul_zero,rpow_zero,mul_one] using hd
  · simpa only [hp] using hcost
  · dsimp only at hscore
    rw [amplificationGain_closed hκ.ne',← mul_assoc,mul_inv_cancel₀ hκ.ne',one_mul] at hscore
    apply hscore.trans
    apply Finset.expect_le_expect
    intro i _
    have hi : a+q*i.val<N := hin i.val i.isLt
    have hmem : a+q*i.val ∈ X.points ↔ a+q*i.val+1 ∈ S := by
      simp only [X,V,Finset.mem_filter,Finset.mem_range,hi,true_and]
    simp only [intervalIndicator,hmem,hp,ha,levelCoefficient,t,le_refl]

theorem R1Fixed.published_fixed_set_patch :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.H1 := by
  apply R1Fixed.patch_of_source
  intro s hs
  let n := VectorPolynomial.scalarNativeDimension s
  let : NeZero n := ⟨(VectorPolynomial.scalarNativeDimension_pos s).ne'⟩
  exact exists_subquadratic_patch_source_of_uniform_relative_lifting s n hs
    (exists_manuscriptRelativePatchPower s hs)

#print axioms R1Fixed.published_fixed_set_patch
