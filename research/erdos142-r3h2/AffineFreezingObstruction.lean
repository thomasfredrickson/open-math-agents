import Erdos142SparseDescent

/-!
# Limits of uniform phase freezing on one-dimensional boxes

Thomas Fredrickson (@thomasfredrickson) with Codex.
-/
namespace Erdos142Lifting
open OAI.Erdos3
open scoped Classical

/-- If every phase in a progression is in a single interval of radius ε < 1/4
modulo the integers, the integer corrections have one common difference. -/
theorem frozen_affine_length {β x ε : ℝ} {k : ℕ} (hε : ε < 1/4)
    (z : ℕ → ℤ) (h : ∀ j ≤ k, |x + j*β - (z j : ℝ)| ≤ ε) :
    (k:ℝ)*|β - round β| ≤ 2*ε := by
  have hd (j : ℕ) (hj : j < k) : round β = z (j+1)-z j := by
    have h0 := abs_le.mp (h j hj.le)
    have h1 := abs_le.mp (h (j+1) hj)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h1
    apply round_eq_iff.mpr
    rw [Set.mem_Ico, Int.cast_sub]
    constructor <;> linarith
  have hz (j : ℕ) (hj : j ≤ k) : z j = z 0 + (j : ℤ)*round β := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [ih (by omega), hd j (by omega)]
  have hk := abs_le.mp (h k le_rfl)
  have h0 := abs_le.mp (h 0 (Nat.zero_le _))
  simp only [Nat.cast_zero,zero_mul,add_zero] at h0
  rw [hz k le_rfl, Int.cast_add,Int.cast_mul,Int.cast_natCast] at hk
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), ← abs_mul,abs_le,mul_sub]
  constructor <;> linarith

/-- Given any positive requested fraction of the box, on all sufficiently large
boxes every progression of that size fails uniform freezing of an irrational
affine phase. The starting point and the proposed frozen phase may both vary. -/
theorem irrational_affine_no_long_freeze {α ρ ε : ℝ}
    (hα : Irrational α) (hρ : 0 < ρ) (hε : ε < 1/4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ b q k : ℕ, 0 < q → b+q*k < N → ρ*N ≤ (k:ℝ)+1 →
      ∀ x : ℝ, ¬ ∃ z : ℕ → ℤ, ∀ j ≤ k, |x + j*((q:ℝ)*α) - (z j : ℝ)| ≤ ε := by
  obtain ⟨B,hB⟩ := exists_nat_gt (2/ρ)
  let cutoff (q : ℕ) := ⌈2*ε / |(q:ℝ)*α - round ((q:ℝ)*α)|⌉₊
  let K := (Finset.range (B+1)).sup cutoff
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (((K:ℝ)+2)/ρ)
  refine ⟨N₀, ?_⟩
  intro N hN b q k hq hin hlen x
  rintro ⟨z,hz⟩
  have hlarge : (K:ℝ)+2 < (N:ℝ)*ρ := (div_lt_iff₀ hρ).mp
    (hN₀.trans_le (by exact_mod_cast hN))
  have hk : (K:ℝ) < k := by linarith
  have hkpos : (0:ℝ) < k := (Nat.cast_nonneg K).trans_lt hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by exact_mod_cast Nat.cast_pos.mp hkpos)
  have hin' : (q:ℝ)*k < N := by exact_mod_cast (show q*k < N by omega)
  have hqB : q ≤ B := by
    by_contra! hg
    have hg' : (2:ℝ) < (q:ℝ)*ρ := (div_lt_iff₀ hρ).mp
      (hB.trans (by exact_mod_cast hg))
    have h1 := mul_lt_mul_of_pos_right hg' hkpos
    have h2 := mul_lt_mul_of_pos_right hin' hρ
    nlinarith only [h1,h2,hlen,hk1]
  have hd : 0 < |(q:ℝ)*α - round ((q:ℝ)*α)| :=
    abs_pos.mpr (sub_ne_zero.mpr ((hα.natCast_mul hq.ne').ne_int _))
  have hf := frozen_affine_length hε z hz
  have hcut : (k:ℝ) ≤ cutoff q := ((le_div_iff₀ hd).mpr hf).trans (Nat.le_ceil _)
  have hm : cutoff q ≤ K := Finset.le_sup (f := cutoff) (Finset.mem_range.mpr (by omega))
  exact (not_le_of_gt hk) (hcut.trans (by exact_mod_cast hm))

end Erdos142Lifting

namespace Erdos142Lifting
open OAI.Erdos3

/-- At modulus 2H-1 these two short intervals map, by doubling, to the
consecutive even and odd representatives. This matters because the absolute
rule uses AP-freeness in the integer box. -/
def twoIntervalSupport (H m : ℕ) : Set (Fin 1 → ℤ) :=
  {x | (0 ≤ x 0 ∧ x 0 < m) ∨ ((H:ℤ) ≤ x 0 ∧ x 0 < (H:ℤ)+m)}

private theorem two_intervals_no_increasing {H m k : ℕ} (hHm : 2*m ≤ H)
    (hm : m < k) (hk : 3 ≤ k) {a d : ℤ} (hd : 0 < d)
    (h : ∀ j < k, (0 ≤ a+(j:ℤ)*d ∧ a+(j:ℤ)*d < m) ∨
      ((H:ℤ) ≤ a+(j:ℤ)*d ∧ a+(j:ℤ)*d < H+m)) : False := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  norm_num at h0 h1 h2
  have hd' : d < m := by
    rcases h0 with ha|ha <;> rcases h1 with hb|hb <;> rcases h2 with hc|hc <;> omega
  let j := k-1
  have hj : j < k := by dsimp [j]; omega
  have hspan : (m:ℤ) ≤ (j:ℤ)*d := by
    have hjm : m ≤ j := by dsimp [j]; omega
    have hmul := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ d by omega) (Int.natCast_nonneg j)
    simp only [mul_one] at hmul
    omega
  rcases h0 with ha|ha
  · have hlow (t : ℕ) (ht : t < k) : a+(t:ℤ)*d < m := by
      induction t with
      | zero => simpa using ha.2
      | succ t ih =>
        have hprev := ih (by omega)
        rcases h (t+1) ht with hl|hr
        · exact hl.2
        · rw [Nat.cast_add, Nat.cast_one, add_mul,one_mul] at hr
          omega
    have hh := hlow j hj
    omega
  · have hh := h j hj
    omega

theorem twoIntervalSupport_apFree {H m k : ℕ} (hHm : 2*m ≤ H) (hm : m < k) (hk : 3 ≤ k) :
    IntegerVectorAPFree (twoIntervalSupport H m) k := by
  intro a d hd
  by_contra! hall
  have hn : d 0 ≠ 0 := by
    intro hz
    apply hd
    funext i
    rw [Subsingleton.elim i (0:Fin 1)]
    exact hz
  have h (j : ℕ) (hj : j < k) := hall (⟨j,hj⟩ : Fin k)
  change ∀ j, j < k → (0 ≤ a 0+(j:ℤ)*d 0 ∧ a 0+(j:ℤ)*d 0 < m) ∨
      ((H:ℤ) ≤ a 0+(j:ℤ)*d 0 ∧ a 0+(j:ℤ)*d 0 < H+m) at h
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · apply two_intervals_no_increasing hHm hm hk (a := a 0+((k-1:ℕ):ℤ)*d 0)
      (d := -d 0) (by omega)
    intro j hj
    have he : ((k-1-j:ℕ):ℤ) = ((k-1:ℕ):ℤ)-(j:ℤ) := by omega
    have hh := h (k-1-j) (by omega)
    rw [he,sub_mul] at hh
    rwa [show a 0+((k-1:ℕ):ℤ)*d 0+(j:ℤ)*(-d 0) =
      a 0+(((k-1:ℕ):ℤ)*d 0-(j:ℤ)*d 0) by ring]
  · exact two_intervals_no_increasing hHm hm hk hpos h

/-- For every progression length k≥3 this obstruction occurs at arbitrarily
large odd moduli, including primes. Doubling takes the AP-free support to a
set containing an ordinary k-term progression. -/
theorem doubling_breaks_interval_apFree {H m k : ℕ} (hHm : 2*m ≤ H)
    (hm : m < k) (hk : 3 ≤ k) (hcover : k ≤ 2*m) :
    IntegerVectorAPFree (twoIntervalSupport H m) k ∧
    ¬ IntegerVectorAPFree ((fun x : Fin 1 → ℤ => fun i =>
      (2*x i) % (2*(H:ℤ)-1)) '' twoIntervalSupport H m) k := by
  refine ⟨twoIntervalSupport_apFree hHm hm hk,?_⟩
  intro hfree
  have hstep : (fun _ : Fin 1 => (1:ℤ)) ≠ 0 := by
    intro h
    have := congrFun h (0:Fin 1)
    norm_num at this
  obtain ⟨j,hj⟩ := hfree 0 (fun _ => 1) hstep
  apply hj
  let t := j.val/2
  have hsmall : t < m := by dsimp [t]; have := j.isLt; omega
  have hmod : (j.val:ℤ) < 2*(H:ℤ)-1 := by have := j.isLt; omega
  have hrep : (j.val:ℤ) % (2*(H:ℤ)-1) = j.val := Int.emod_eq_of_lt (Int.natCast_nonneg _) hmod
  by_cases hpar : j.val%2 = 0
  · refine ⟨fun _ => (t:ℤ), Or.inl ⟨Int.natCast_nonneg _, by change (t:ℤ) < m; exact_mod_cast hsmall⟩,?_⟩
    funext i
    change (2*(t:ℤ)) % _ = (0:ℤ) + (j.val:ℤ)*1
    rw [show 2*(t:ℤ) = j.val by dsimp [t]; omega,hrep,zero_add,mul_one]
  · refine ⟨fun _ => (H:ℤ)+t, Or.inr ⟨by dsimp; omega,by dsimp; omega⟩,?_⟩
    funext i
    change (2*((H:ℤ)+t)) % _ = (0:ℤ) + (j.val:ℤ)*1
    rw [show 2*((H:ℤ)+t) = (j.val:ℤ) + (2*(H:ℤ)-1) by dsimp [t]; omega,
      Int.add_emod_right,hrep,zero_add,mul_one]

end Erdos142Lifting

namespace Erdos142Lifting

/-- A single turn across the box already defeats any whole-box integral
polynomial model with a small denominator. Along the zero residue the model
has constant fractional part, whereas the phase reaches almost a half turn. -/
theorem one_turn_excludes_global_rational_model {N q : ℕ} (hq : 0 < q) (hN : 8*q ≤ N)
    (θ : ℝ) (R : Polynomial ℤ) (z : ℕ → ℤ) :
    ¬ ∀ n < N, |(n:ℝ)/N - (θ + ((R.eval (n:ℤ) : ℤ) : ℝ)/q) - z n| ≤ 1/8 := by
  intro hmodel
  let n := q*(N/2/q)
  have hrel := Nat.mod_add_div (N/2) q
  change N/2 % q + n = N/2 at hrel
  have hmod := Nat.mod_lt (N/2) hq
  have hsmall : n < N := by omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hlow : (1:ℝ)/4 < (n:ℝ)/N := by
    apply (lt_div_iff₀ hn).mpr
    have hh : N < 4*n := by omega
    have hh' : (N:ℝ) < 4*(n:ℝ) := by exact_mod_cast hh
    linarith
  have hhigh : (n:ℝ)/N ≤ 1/2 := by
    apply (div_le_iff₀ hn).mpr
    have hh : 2*n ≤ N := by omega
    have hh' : 2*(n:ℝ) ≤ N := by exact_mod_cast hh
    linarith
  have hdiv : (q:ℤ) ∣ R.eval (n:ℤ) - R.eval 0 := by
    apply dvd_trans _ (Polynomial.sub_dvd_eval_sub _ _ R)
    exact ⟨(N/2/q:ℕ),by simp [n]⟩
  obtain ⟨t,ht⟩ := hdiv
  have ht' : ((R.eval (n:ℤ):ℤ):ℝ) - ((R.eval 0:ℤ):ℝ) = (q:ℝ)*t := by exact_mod_cast ht
  have hr : ((R.eval (n:ℤ):ℤ):ℝ)/q - ((R.eval 0:ℤ):ℝ)/q = t := by
    rw [← sub_div, ht', mul_div_cancel_left₀ _ hqR]
  have he := abs_le.mp (hmodel n hsmall)
  have h0 := abs_le.mp (hmodel 0 (by omega))
  simp only [Nat.cast_zero, zero_div] at h0
  by_cases hint : t+z n-z 0 ≤ 0
  · have hh : (t:ℝ)+(z n:ℝ)-(z 0:ℝ) ≤ 0 := by exact_mod_cast hint
    linarith
  · have hh : (1:ℝ) ≤ (t:ℝ)+(z n:ℝ)-(z 0:ℝ) := by
      exact_mod_cast (show 1 ≤ t+z n-z 0 by omega)
    linarith

end Erdos142Lifting
