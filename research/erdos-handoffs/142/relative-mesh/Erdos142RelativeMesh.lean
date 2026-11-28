import Erdos142NoCarryPacking

/-! A uniform relative modulus for the actual extremal function, including sparse
    exceptional scales. An asymptotic equivalent on the squares extends to all N. -/
open Finset Erdos142 BlockerDistribution ScaleDrops Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology
namespace RelativeMesh

/-- The elementary separated-digit product bound for the extremal cardinalities. -/
theorem product_lower {k u v : ℕ} (hk : 1<k) (hu : 0<u) (hv : 0<v) :
    r k u * r k v ≤ r k (4*u*v) := by
  classical
  obtain ⟨A,hA,hAf,ha⟩ := exists_maximizer hk u
  obtain ⟨C,hC,hCf,hc⟩ := exists_maximizer hk v
  let B := 2*u+1
  let S := C.biUnion (fun c => A.image (fun a => 0+B*c+a))
  have hS := replicate_free (t:=0) (B:=B) hk (show 2*u<B by dsimp [B]; omega)
    (fun g hg => (mem_Icc.mp (hA hg)).2) hCf hAf
  have inside : S⊆Icc 1 (4*u*v) := by
    intro x hx
    obtain ⟨c,hc,hh⟩ := mem_biUnion.mp hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hh
    have cb := mem_Icc.mp (hC hc); have gb := mem_Icc.mp (hA hg)
    have b := Nat.mul_le_mul_left B cb.2
    have uprod := Nat.mul_le_mul_left u (show 1≤v by omega)
    have vprod := Nat.mul_le_mul_right v (show 1≤u by omega)
    exact mem_Icc.mpr (by dsimp [B] at b ⊢; constructor <;> nlinarith only [b,uprod,vprod,gb.1,gb.2,Nat.zero_le ((2*u+1)*c)])
  have dis : (C:Set ℕ).PairwiseDisjoint (fun c => A.image (fun a => 0+B*c+a)) := by
    intro c _ d _ ne
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨g,hg,he⟩ := mem_image.mp hx
    obtain ⟨f,hf,he'⟩ := mem_image.mp hx'
    have gb := (mem_Icc.mp (hA hg)).2
    have fb := (mem_Icc.mp (hA hf)).2
    exact ne (BlockerChoices.split_digits (V:=B) (show g<B by dsimp [B]; omega)
      (show f<B by dsimp [B]; omega) (show g+B*c=f+B*d by omega)).2
  have sc : S.card=C.card*A.card := by
    unfold S
    rw [card_biUnion dis]
    calc
      _ = ∑ _c ∈ C, A.card := sum_congr rfl fun c _ =>
        card_image_of_injective A (show Function.Injective (fun a : ℕ => 0+B*c+a) from fun _ _ h => Nat.add_left_cancel h)
      _ = _ := by simp
  rw [ha,hc,Nat.mul_comm,←sc]
  exact card_le_r inside hS

/-- A finite relative-error certificate. It also works with an upper bound on the gap. -/
theorem increments {k N g m : ℕ} (hk : 3≤k) (hg : 0<g) (hm : 0 < m)
    (fits : 4*g*m≤N) :
    (r k (N+g)-r k N)*rothNumberNat m ≤ r k N := by
  have add := r_add_le (by omega : 1<k) N g
  have gap : r k (N+g)-r k N≤r k g := by omega
  exact (Nat.mul_le_mul gap (rothNumber_le hk m)).trans
    ((product_lower (by omega) hg hm).trans (r_mono (by omega) fits))

private theorem pos {k N : ℕ} (hk : 3≤k) (hN : 1≤N) : 0<r k N := by
  have h := Behrend.roth_lower_bound (N:=N)
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have positive := (mul_pos nn (exp_pos _)).trans_le h
  exact (Nat.cast_pos.mp positive).trans_le (rothNumber_le hk N)

/-- Given a relative accuracy, the same allowed relative gap works simultaneously
    at all positions and all lengths k≥3. -/
theorem uniform_relative_modulus {ε : ℝ} (hε : 0<ε) :
    ∃ q : ℕ, 0<q ∧ ∀ k N g : ℕ, 3≤k → 1≤N → q*g≤N →
      1 ≤ (r k (N+g):ℝ)/r k N ∧ (r k (N+g):ℝ)/r k N ≤ 1+ε := by
  obtain ⟨l,hl⟩ := exists_nat_gt (1/ε)
  obtain ⟨m,A,hA,hc,hf⟩ := BlockerChoices.alphabet l
  have lr := hf.le_rothNumberNat A (fun p hp => mem_range.mp (hA hp)) hc
  have ll : 0<l := by exact_mod_cast (lt_trans (by positivity : (0:ℝ)<1/ε) hl)
  have mp : 0 < m := by have := rothNumberNat_le m; omega
  refine ⟨4*m,by positivity,?_⟩
  intro k N g hk hN hfit
  have positive : 0<(r k N:ℝ) := Nat.cast_pos.mpr (pos hk hN)
  have mono := r_mono (by omega : 1<k) (Nat.le_add_right N g)
  refine ⟨(one_le_div positive).mpr (by exact_mod_cast mono),?_⟩
  by_cases gz : g=0
  · simp [gz,positive.ne',hε.le]
  have fit : 4*g*m≤N := by nlinarith only [hfit]
  have raw := increments hk (by omega) mp fit
  have nr := Nat.mul_le_mul_left (r k (N+g)-r k N) lr
  have scaled : ((r k (N+g):ℝ)-r k N)*l ≤ r k N := by
    exact_mod_cast (by simpa only [Nat.cast_mul,Nat.cast_sub mono] using
      (Nat.cast_le (α:=ℝ)).mpr (nr.trans raw) :
      ((r k (N+g):ℝ)-r k N)*l ≤ r k N)
  have gain := (div_lt_iff₀ hε).mp hl
  apply (div_le_iff₀ positive).mpr
  have non : 0≤(r k (N+g):ℝ)-r k N := sub_nonneg.mpr (by exact_mod_cast mono)
  have h1 := mul_le_mul_of_nonneg_right scaled hε.le
  have h2 := mul_le_mul_of_nonneg_left gain.le non
  nlinarith only [h1,h2]

theorem relative_mesh_limit (k b g : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 3≤k n)
    (hb : ∀ᶠ n in atTop, 1≤b n) (mesh : ∀ q : ℕ, ∀ᶠ n in atTop, q*g n≤b n) :
    Tendsto (fun n => (r (k n) (b n+g n):ℝ)/r (k n) (b n)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,_,bound⟩ := uniform_relative_modulus (show 0<ε/2 by positivity)
  filter_upwards [hk,hb,mesh q] with n hn hpos hm
  have hr := bound (k n) (b n) (g n) hn hpos hm
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
  linarith only [hr.2,hε]

/-- Behrend's explicit denominator gives a bound uniform in the progression length. -/
theorem explicit_modulus {k N g m : ℕ} (hk : 3≤k) (hg : 0<g) (hm : 0 < m)
    (fit : 4*g*m≤N) :
    (r k (N+g):ℝ)/r k N-1 ≤ exp (4*√(log m))/(m:ℝ) := by
  have hN : 1≤N := (show 0<4*g*m by positivity).trans_le fit
  have hpos : 0<(r k N:ℝ) := Nat.cast_pos.mpr (pos hk hN)
  have mpos : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  let z := 4*√(log m)
  have be : (m:ℝ)*exp (-z) ≤ rothNumberNat m := by
    simpa only [z,neg_mul] using (Behrend.roth_lower_bound (N:=m))
  have mono := r_mono (by omega : 1<k) (Nat.le_add_right N g)
  have raw := (Nat.cast_le (α:=ℝ)).mpr (increments hk hg hm fit)
  push_cast [Nat.cast_sub mono] at raw
  have delta : 0≤(r k (N+g):ℝ)-r k N := sub_nonneg.mpr (by exact_mod_cast mono)
  have h₁ := (mul_le_mul_of_nonneg_left be delta).trans raw
  rw [exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_le_iff₀ (exp_pos _)] at h₁
  change (r k (N+g):ℝ)/r k N-1 ≤ exp z/(m:ℝ)
  rw [div_sub_one hpos.ne',div_le_div_iff₀ hpos mpos]
  nlinarith only [h₁]

/-- An explicit square-interval error, uniform at every position and every k≥3. -/
theorem square_interval_error {k n M : ℕ} (hk : 3≤k) (hn : 8≤n)
    (lo : n^2≤M) (hi : M<(n+1)^2) :
    |(r k M:ℝ)/r k (n^2)-1| ≤ exp (4*√(log ((n/8:ℕ):ℝ)))/((n/8:ℕ):ℝ) := by
  let g := M-n^2
  have eq : n^2+g=M := Nat.add_sub_of_le lo
  have gap : g≤2*n := by dsimp [g]; nlinarith only [eq,hi]
  have hm : 0<n/8 := by omega
  have fit : 4*g*(n/8)≤n^2 := by
    have a := Nat.mul_le_mul_right (n/8) gap
    have b := Nat.mul_le_mul_left n (Nat.mul_div_le n 8)
    nlinarith only [a,b]
  have p : 0<(r k (n^2):ℝ) := Nat.cast_pos.mpr (pos hk (Nat.one_le_pow _ _ (by omega)))
  have mono := r_mono (by omega : 1<k) lo
  rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div p).mpr (by exact_mod_cast mono)))]
  by_cases zero : g=0
  · have e : M=n^2 := by omega
    rw [e,div_self p.ne',sub_self]; positivity
  · rw [←eq]
    exact explicit_modulus hk (by omega) hm fit

private theorem sqrt_grows : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨b^2,fun n hn => ?_⟩
  exact (Nat.le_sqrt.mpr (by simpa [pow_two] using hn))

/-- Squares recover the relative value of r, even with a varying progression length. -/
theorem squares_ratio (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 3≤k n) :
    Tendsto (fun n : ℕ => (r (k n) n:ℝ)/r (k n) (n.sqrt^2)) atTop (𝓝 1) := by
  let b (n : ℕ) := n.sqrt^2
  let g (n : ℕ) := n-b n
  have le (n : ℕ) : b n≤n := by simpa [b,pow_two] using Nat.sqrt_le n
  have hb : ∀ᶠ n in atTop, 1≤b n := by
    filter_upwards [sqrt_grows.eventually (eventually_ge_atTop 1)] with n hn
    exact (Nat.one_le_pow _ _ hn)
  have mesh (q : ℕ) : ∀ᶠ n in atTop, q*g n≤b n := by
    filter_upwards [sqrt_grows.eventually (eventually_ge_atTop (2*q))] with n hn
    change 2*q≤n.sqrt at hn
    have bnd := Nat.lt_succ_sqrt n
    have rest : n≤n.sqrt^2+2*n.sqrt := by nlinarith only [bnd]
    have gap : g n≤2*n.sqrt := by dsimp [g,b]; omega
    have h₁ := Nat.mul_le_mul_left q gap
    have h₂ := Nat.mul_le_mul_right n.sqrt hn
    dsimp [b]; nlinarith only [h₁,h₂]
  have h := relative_mesh_limit k b g hk hb mesh
  simpa only [b,g,Nat.add_sub_of_le (le _)] using h

/-- An equivalent on the squares gives an equivalent on every positive integer
    by using the same value up to the next square. -/
theorem squares_equivalent_iff {k : ℕ} (hk : 3≤k) (f : ℕ → ℝ) :
    Tendsto (fun n : ℕ => (r k (n^2):ℝ)/f n) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => (r k n:ℝ)/f n.sqrt) atTop (𝓝 1) := by
  constructor
  · intro h
    have factor := (squares_ratio (fun _ => k) (Eventually.of_forall fun _ => hk)).mul (h.comp sqrt_grows)
    rw [one_mul] at factor
    apply factor.congr'
    filter_upwards [sqrt_grows.eventually (eventually_ge_atTop 1)] with n hn
    have hp : (r k (n.sqrt^2):ℝ)≠0 := (Nat.cast_pos.mpr (pos hk (Nat.one_le_pow _ _ hn))).ne'
    change ((r k n:ℝ)/r k (n.sqrt^2))*((r k (n.sqrt^2):ℝ)/f n.sqrt)=(r k n:ℝ)/f n.sqrt
    field_simp [hp]
  · intro h
    have sq : Tendsto (fun n : ℕ => n^2) atTop atTop := by
      apply tendsto_atTop_atTop.mpr
      intro b; exact ⟨b,fun n hn => hn.trans (Nat.le_self_pow (by decide) n)⟩
    simpa [Function.comp_def,Nat.sqrt_eq'] using h.comp sq

end RelativeMesh
