import LinearExact
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-! The Fourier small-modulus bound for the quadratic inverse. OpenAI mathematics, Thomas Fredrickson with Codex integration. -/
namespace Erdos142Quadratic
open Real Set OAI.Erdos3 Erdos142Circle Erdos142Scalar
open scoped BigOperators
theorem small : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1
  intro A n p hp f hf d m cube
  have mass : exp (-p)^8 ≤ ∑ c : AddChar (ZMod n) ℂ, ‖finiteFourierCoeff f c‖ := by
    calc
      _ ≤ gowersNorm 3 f^8 := cube.trans_eq (Erdos142Cube.norm_pow_eq 2 f).symm
      _ ≤ 𝔼 x, ‖f x‖ := gowersNorm_pow_le_mean_norm 2 f hf
      _ ≤ _ := mean_norm_le_fourier_sum f
  obtain ⟨χ,_,best⟩ := Finset.exists_max_image Finset.univ (fun c : AddChar (ZMod n) ℂ => ‖finiteFourierCoeff f c‖) Finset.univ_nonempty
  have peak : exp (-p)^8 ≤ (n:ℝ)*‖finiteFourierCoeff f χ‖ := mass.trans (by
    simpa using Finset.sum_le_sum (fun c (hc : c ∈ Finset.univ) => best c hc))
  obtain ⟨θ,t,a,det⟩ := char_chart f χ
  obtain ⟨D,w,P,b,L,mono,weight,deg,unitv,sup,lip,cost,val⟩ := chart_member (n := (n:ℕ)) θ t a (le_refl (150:ℝ))
  refine ⟨fun x => (chartFn θ t a x:ℂ),⟨D,w,P,b,L,mono,fun i => ⟨(weight i).1,(weight i).2.trans (by decide)⟩,
    deg,unitv,sup,lip,cost,val⟩,?_⟩
  simp only [Complex.star_def,Complex.conj_ofReal]
  change exp (-p)^8 ≤ 32*(n:ℝ)*‖𝔼 x, f x*(chartFn θ t a x:ℂ)‖
  exact (peak.trans (mul_le_mul_of_nonneg_left det (by positivity))).trans_eq (by ring)
end Erdos142Quadratic
#print axioms Erdos142Quadratic.small
