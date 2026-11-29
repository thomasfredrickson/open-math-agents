import PeriodInput
import OAI.Combinatorics.Progressions.Estimates.LocalBoostedAlmostPeriods
open Real Finset OAI.Erdos3 OAI.Erdos3.CyclicCrootSisask
open scoped BigOperators Pointwise
namespace Erdos142Period
theorem iterate_average {N : ℕ} (X : Finset (ZMod N)) (u : ZMod N → ℝ) (q : ℕ) :
    (setAverageTranslate X)^[q] u = iteratedSetAverage X u q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', ih]; rfl
theorem supplied (h : Input) {N : ℕ} [NeZero N] {A S L : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (M : Finset (ZMod N)) (q : ℕ) (hq : 0 < q) {delta : ℝ} (hdelta : 0 < delta) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m ((delta / q) / Real.exp 1)
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ (T X : Finset (ZMod N)) (z : ZMod N), T ⊆ S ∧ z ∈ T ∧
      X = T.map (Equiv.subRight z).toEmbedding ∧ 0 ∈ X ∧ X ⊆ S - S ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ x, |iteratedSetAverage X u q x - u x| ≤ delta := by
  intro m k u
  obtain ⟨T,hTS,z,hz,hcount,good⟩ := h N A S L M hA hS hL q hq delta hdelta
  let X := T.map (Equiv.subRight z).toEmbedding
  refine ⟨T,X,z,hTS,hz,rfl,?_,?_,hcount,?_⟩
  · exact Finset.mem_map.mpr ⟨z,hz,sub_self z⟩
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hy
    exact Finset.sub_mem_sub (hTS ht) (hTS hz)
  · intro x
    rw [← iterate_average]
    exact good x

end Erdos142Period
#check @OAI.Erdos3.CyclicCrootSisask.exists_local_boosted_triple_almostPeriods
#print axioms Erdos142Period.supplied
