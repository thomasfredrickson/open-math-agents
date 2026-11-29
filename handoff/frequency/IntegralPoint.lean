import IntegralMath
namespace Erdos142Integral
open OAI.Erdos3 Module
open scoped Pointwise
theorem point (supply : Input)
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ b : Basis (Fin r) ℤ (cyclicIntegerKernel η), ∀ i j,
      |(b i : Fin r → ℝ) j| ≤ properCyclicKernelBasisBound r δ * ((R j : ℝ) + 1) := by
  classical
  let n : ℕ+ := ⟨N,Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let D := Finset.Icc (-(fun i => (R i : ℤ))) (fun i => (R i : ℤ))
  have hn : (0:ℝ) < N := by exact_mod_cast n.property
  have hi : Set.InjOn η D := by
    intro x hx y hy h
    exact hinj ((mem_box R x).1 hx) ((mem_box R y).1 hy) h
  have bounded : ∃ b : Basis (Fin r) ℤ η.toIntLinearMap.ker, ∀ i j,
      |((b i).1 j : ℝ)| ≤ r*(2:ℝ)^(r*(r-1)/2+r)/(D.card/(N:ℝ))*(R j+1) :=
    supply n r η R hi
  obtain ⟨b,hb⟩ := bounded
  let e : η.toIntLinearMap.ker ≃ₗ[ℤ] cyclicIntegerKernel η :=
    Submodule.equivMapOfInjective integerVectorRealMap integerVectorRealMap_injective η.toIntLinearMap.ker
  have hsub : J ⊆ D.image (fun x => h₀+η x) := by
    intro h hh
    obtain ⟨x,hx,eq⟩ := hrep h hh
    exact Finset.mem_image.mpr ⟨x,(mem_box R x).2 hx,eq.symm⟩
  have hcount : J.card ≤ D.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hd : δ ≤ D.card/(N:ℝ) := (le_div_iff₀ hn).2 (hdense.trans (by exact_mod_cast hcount))
  refine ⟨b.map e,?_⟩
  intro i j
  rw [Basis.map_apply,rearrange]
  change |((b i).1 j : ℝ)| ≤ _
  apply (hb i j).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hδ hd
end Erdos142Integral
#print axioms Erdos142Integral.point
