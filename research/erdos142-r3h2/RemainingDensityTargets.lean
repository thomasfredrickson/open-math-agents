import GeometricScaleReuse
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2

/-! Additional LeftToSolve consequences of the pointwise density bound.
The leading constant can be absorbed by halving its exponential rate.
The coloring argument uses the largest color class of the interval. -/
namespace Erdos142PatchInterface
open Real Erdos142 Filter

theorem eventual_extremal_of_pointwise
    (bound : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1)
    (k : ℕ) (hk : 4 ≤ k) : ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ N * exp (-c * (log (log N))^(1+η)) := by
  obtain ⟨C,c,η,hC,hc,hη,hbound⟩ := bound k hk
  refine ⟨c/2,η,by positivity,hη,?_⟩
  have hlarge : Tendsto (fun N : ℕ => (log (log N))^(1+η)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hlarge.eventually_ge_atTop (log C / (c/2)),eventually_ge_atTop (3:ℕ)]
    with N hlarge hN
  obtain ⟨S,hS,hfree,heq⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.exists_maximizer
      (show 1<k by omega) N
  rw [heq]
  have h := hbound N S hN hS
    ((OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.apFree_iff (by omega)).mp hfree)
  let L := (log (log N))^(1+η)
  have hcut : log C ≤ L*(c/2) := (div_le_iff₀ (by positivity)).mp hlarge
  calc
    _ ≤ C*N*exp (-c*L) := h
    _ = N*exp (log C-c*L) := by rw [exp_sub,exp_log hC,neg_mul,exp_neg];ring
    _ ≤ _ := by gcongr; change log C-c*L ≤ -(c/2)*L; linarith

theorem split_lengths_of_pointwise
    (bound : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1.H1 ∧
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1.H2 := by
  have hall (k : ℕ) (hk : 4 ≤ k) : ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ N*exp (-c*(log (log N))^A) := by
    obtain ⟨c,η,hc,hη,hbound⟩ := eventual_extremal_of_pointwise bound k hk
    exact ⟨1+η,c,by linarith,hc,hbound⟩
  exact ⟨hall 4 (by decide),fun k hk => hall k (by omega)⟩

theorem five_term_series_of_pointwise
    (bound : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2.H3 := by
  intro k hk
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.main
    bound loglog_saving_summable k (by omega)

theorem polylog_coloring_of_pointwise
    (bound : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2.H1 := by
  intro k hk
  obtain ⟨c,η,hc,hη,hbound⟩ := eventual_extremal_of_pointwise bound k hk
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
    tendsto_log_atTop.comp hlog
  have hpower : Tendsto (fun N : ℕ => (log (log N))^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp hloglog
  filter_upwards [hbound,hlog.eventually_ge_atTop 2,hloglog.eventually_ge_atTop 1,
      hloglog.eventually_ge_atTop (log 2),hpower.eventually_ge_atTop (9/c),
      eventually_ge_atTop (1:ℕ)] with N hb hl hll h2 h9 hN
  intro col
  let q := (⌈log (N:ℝ)⌉₊+1)^4
  let L := log (log N)
  have hL : 0 < L := by dsimp [L]; linarith
  have hq : (0:ℝ)<q := by dsimp [q]; positivity
  have hceil : (⌈log (N:ℝ)⌉₊:ℝ) < log (N:ℝ)+1 := Nat.ceil_lt_add_one (by linarith)
  have hqR : (q:ℝ) ≤ (2*log N)^4 := by
    dsimp [q]; push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hlogq : log q ≤ 8*L := by
    calc log q ≤ log ((2*log N)^4) := log_le_log hq hqR
         _ = 4*(log 2+L) := by rw [log_pow,log_mul (by norm_num) (by linarith)]; norm_num [L]
         _ ≤ _ := by dsimp [L] at *; linarith
  have hmul : 9 ≤ c * L^η := by simpa only [mul_comm] using (div_le_iff₀ hc).mp h9
  have hlen : log q < c * L^(1+η) := calc
    _ ≤ 8*L := hlogq
    _ < 9*L := by linarith
    _ ≤ (c*L^η)*L := mul_le_mul_of_nonneg_right hmul hL.le
    _ = _ := by rw [rpow_add hL,rpow_one]; ring
  have hsave : (q:ℝ)*exp (-c*L^(1+η)) < 1 := by
    rw [← exp_log hq,← exp_add]
    exact (exp_lt_exp.mpr (show log q + -c * L^(1+η) < 0 by linarith)).trans_eq exp_zero
  have hlim : (q:ℝ)*(r k N:ℝ) < N := calc
    _ ≤ (q:ℝ)*(N*exp (-c*L^(1+η))) := mul_le_mul_of_nonneg_left hb hq.le
    _ = N*((q:ℝ)*exp (-c*L^(1+η))) := by ring
    _ < N*1 := mul_lt_mul_of_pos_left hsave (by exact_mod_cast (show 0<N by omega))
    _ = _ := mul_one _
  have hlimNat : q*r k N < N := by exact_mod_cast hlim
  obtain ⟨color,_,hcard⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s:=Finset.Icc 1 N) (t:=Finset.univ) (f:=col) (n:=r k N)
      (fun i _ => Finset.mem_univ (col i)) (by simpa [q] using hlimNat)
  let S := (Finset.Icc 1 N).filter (fun i => col i = color)
  have hap : ∃ a d : ℕ, 0<d ∧ ∀ i<k, a+i*d ∈ S := by
    by_contra hno
    exact (not_lt_of_ge (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1.card_le_r
      (Finset.filter_subset _ _) (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1.free_of_no_step
        (by omega) hno))) hcard
  obtain ⟨a,d,hd,ha⟩ := hap
  have hbase : col a = color := by simpa using (Finset.mem_filter.mp (ha 0 (by omega))).2
  exact ⟨a,d,hd,fun i hi => ⟨(Finset.mem_filter.mp (ha i hi)).1,
    (Finset.mem_filter.mp (ha i hi)).2.trans hbase.symm⟩⟩

end Erdos142PatchInterface
