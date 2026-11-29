import OneMaximizerWindow
import LandedGowersUniformity
import LandedGowersSpectrum
import Cyclic
import FixedDensity
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1
import Mathlib


/-! A single maximizing set at each size suffices throughout the chain.
OpenAI supplied the analytic patch, Gabriel Dahia the finite Szemerédi
theorem, @DPS0340 the Gowers lemmas and Thomas Fredrickson with Codex the
maximizer, packing and registry bridges. -/
open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3 Real MvPolynomial Set
open scoped NNReal BigOperators

theorem R1Dyadic.max_source : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1.H1 := by
  intro k hk
  exact R1Max.one_maximizer k (by omega)

theorem R1Dyadic.max_reset : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1.H2 := by
  classical
  intro k hk patch A K B D hA hK hB hD
  obtain ⟨T,Cmin,reset⟩ := GainChainPacking.CheckedPacking k (by omega) A K B D hA hK hB hD
  refine ⟨T,Cmin,?_⟩
  intro N S α p t β hN hn hS hfree hcard hT hreserve scored
  let C := log (log (N:ℝ))-p^β
  obtain ⟨M,V,hM,hne,hsub,hfr,gain,room⟩ := reset N S hN hn hS hfree hT C
    (by dsimp only [C]; linarith) (by dsimp only [C]; linarith) scored
  have hcardV := card_le_r hsub ((apFree_iff (by omega : 1<k)).mpr hfr)
  have low := OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1.lower_level (by omega : 0<M) hne.card_pos hcardV
  have hβ : 0≤β := (OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1.beta_range hK).1.le
  have pow := rpow_le_rpow (le_trans (by norm_num : (0:ℝ)≤2) (le_max_left _ _)) low hβ
  refine ⟨M,hM,hne.card_pos.trans_le hcardV,by linarith,?_⟩
  dsimp only [C] at room; linarith

open Erdos142 Filter Real OMA.R_Erdos142_erdos_142_variants_lower_R3
theorem R1Dyadic.max_terminal : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1.H3 := by
  classical
  intro k hk T
  filter_upwards [CheckedFixedDensity k (by omega) (exp (-T)) (exp_pos _),eventually_ge_atTop 2] with m terminal hm
  intro hpos
  by_contra! small
  obtain ⟨S,sub,free,card⟩ := exists_maximizer (by omega : 1<k) m
  have rs : 0<(r k m:ℝ) := by exact_mod_cast hpos
  have ml : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have denom := (log_le_iff_le_exp (by positivity : 0<2*(m:ℝ)/(r k m:ℝ))).mp
    ((le_max_right _ _).trans small)
  rw [div_le_iff₀ rs] at denom
  apply (apFree_iff (by omega : 1<k)).mp free (terminal S sub ?_)
  rw [← card,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  linarith only [denom,ml,mul_comm (exp T) (r k m:ℝ)]

theorem R1Dyadic.rate_of_max_source (source : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1.H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1.main source max_reset max_terminal

theorem R1Dyadic.endpoint_of_max_source (source : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1.H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R3.H2 := by
  have threshold := OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1.main (rate_of_max_source source) OMA.solution
  have patch := OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2.main LandedGowersUniformity LandedGowersSpectrum threshold
  have sparse := OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1.main patch GainChainPacking.CheckedPacking
  exact OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1.main CheckedFixedDensity sparse

theorem R1Dyadic.max_endpoint :
    OMA.R_Erdos142_erdos_142_variants_lower_R3.H2 := endpoint_of_max_source max_source
#print axioms R1Dyadic.max_source
#print axioms R1Dyadic.rate_of_max_source
#print axioms R1Dyadic.endpoint_of_max_source
#print axioms R1Dyadic.max_endpoint
