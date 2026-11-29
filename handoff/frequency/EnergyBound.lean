import EnergyInput
namespace Erdos142Energy
open scoped Pointwise Finset Classical
theorem bounded {G : Type} [AddCommGroup G] [Fintype G] [deq : DecidableEq G]
    (input : Input) (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (henergy : K⁻¹ * (#A : ℝ)^3 ≤ (A.addEnergy A : ℝ)) :
    ∃ S ⊆ A, S.Nonempty ∧ (2^4:ℝ)⁻¹*K⁻¹*#A ≤ (#S:ℝ) ∧
      (#(S-S):ℝ) ≤ (2^14:ℝ)*K^6*#S := by
  classical
  obtain ⟨S,hSA,hsize,hdiff⟩ := input G A
  rw [show (fun a b : G => Classical.propDecidable (a = b)) = deq from Subsingleton.elim _ _] at hsize hdiff
  let a : ℝ := #A
  let E : ℝ := A.addEnergy A
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hA.card_pos
  have he : 0 < E := by dsimp [E]; exact_mod_cast Finset.addEnergy_pos hA hA
  have h₁ : E ≤ 16*(#S:ℝ)*a^2 := by dsimp [E,a]; exact_mod_cast hsize
  have h₂ : (#(S-S):ℝ)*E^6 ≤ 16384*a^18*#S := by dsimp [E,a]; exact_mod_cast hdiff
  have hpos : S.Nonempty := by
    by_contra hz
    rw [Finset.not_nonempty_iff_eq_empty.mp hz] at h₁
    simp at h₁
    linarith
  refine ⟨S,hSA,hpos,?_,?_⟩
  · have h := (div_le_iff₀ (by positivity : 0 < 16*a^2)).2 <|
      (henergy.trans h₁).trans_eq (show 16*(#S:ℝ)*a^2=(#S:ℝ)*(16*a^2) by ring)
    calc
      (2^4:ℝ)⁻¹*K⁻¹*#A = K⁻¹*a^3/(16*a^2) := by change (2^4:ℝ)⁻¹*K⁻¹*a = _; field_simp; ring
      _ ≤ (#S:ℝ) := h
  · have hratio : a^3/E ≤ K := by
      apply (div_le_iff₀ he).2
      exact (div_le_iff₀ hK).mp (by simpa [div_eq_inv_mul] using henergy) |>.trans_eq (by ring)
    have hd := (le_div_iff₀ (by positivity : 0<E^6)).2 h₂
    calc
      (#(S-S):ℝ) ≤ 16384*a^18*#S/E^6 := hd
      _ = 16384*(a^3/E)^6*#S := by ring
      _ ≤ (2^14:ℝ)*K^6*#S := by norm_num; gcongr
end Erdos142Energy
