import FormalConjectures.ErdosProblems.«687»

/-!
# Checking a list of prime divisors for a Jacobsthal gap
Thomas Fredrickson (@thomasfredrickson), with Codex. Each 14-bit entry
gives a candidate prime divisor for one interior position.
-/
namespace Fredrickson687.TransferDivisors

def factorAt (code i : ℕ) : ℕ := (code >>> (14*i)) % 16384

private def primeBits : ℕ := 0x200020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private def inTable (p : ℕ) : Bool := (primeBits >>> p) % 2 == 1

private def checkPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 94).all
    (fun d => decide (d < 2) || decide (p < d*d) || p % d != 0)

private def tableValid : Bool := (List.range 8598).all
  (fun p => !inTable p || checkPrime p)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
private theorem table_checked : tableValid = true := by decide

def primeTest (p : ℕ) : Bool := decide (p ≤ 8597) && inTable p

theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have t := List.all_eq_true.mp table_checked p (List.mem_range.mpr (by omega))
  have ht : checkPrime p = true := by simpa [h.2] using t
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq] at ht
  refine Nat.prime_def_le_sqrt.mpr ⟨ht.1, ?_⟩
  intro d hd hs hdiv
  have hs' : Nat.sqrt p < 94 := Nat.sqrt_lt.mpr (by omega)
  have hd' := Nat.le_sqrt.mp hs
  have htest := List.all_eq_true.mp ht.2 d (List.mem_range.mpr (by omega))
  simp [show ¬ d < 2 by omega, Nat.not_lt.mpr hd', Nat.mod_eq_zero_of_dvd hdiv] at htest

def blockCheck (x b start code : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    let p := factorAt code k
    (primeTest p && decide (p ≤ x ∧ (b + (start+k+1)) % p = 0)) &&
      blockCheck x b start code k

theorem block_sound {x b start code k : ℕ} (hc : blockCheck x b start code k = true)
    {i : ℕ} (hi : i < k) :
    ∃ p, p.Prime ∧ p ≤ x ∧ (b + (start+i+1)) % p = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [blockCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : i < k
    · exact ih hc.2 h
    · have he : i = k := by omega
      subst i
      exact ⟨_, primeTest_sound hc.1.1, hc.1.2⟩

def total : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,_) :: bs => k + total bs

def valid (x b start : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k,code) :: bs => blockCheck x b start code k && valid x b (start+k) bs

theorem valid_sound {x b : ℕ} {bs : List (ℕ × ℕ)} {start i : ℕ}
    (hc : valid x b start bs = true) (hi : i < total bs) :
    ∃ p, p.Prime ∧ p ≤ x ∧ (b + (start+i+1)) % p = 0 := by
  induction bs generalizing start i with
  | nil => simp [total] at hi
  | cons head bs ih =>
    rcases head with ⟨k, code⟩
    simp only [valid, Bool.and_eq_true] at hc
    simp only [total] at hi
    by_cases h : i < k
    · exact block_sound hc.1 h
    · have hj : i-k < total bs := by omega
      have ht := ih hc.2 hj
      rwa [show start+k+(i-k)+1 = start+i+1 by omega] at ht

theorem lower_bound {x b y : ℕ} {bs : List (ℕ × ℕ)}
    (hy : total bs = y) (hc : valid x b 0 bs = true) : y ≤ Erdos687.Y x := by
  apply le_csSup (show BddAbove {n : ℕ | Green46.IsCoveredByResidues x n} from
    ⟨primorial x, fun _ hn => (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩)
  refine ⟨fun p => p - b % p, fun m hm => ?_⟩
  obtain ⟨hm1,hmy⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p,hp,hpx,hd⟩ := valid_sound hc (show m-1 < total bs by omega)
  rw [show 0+(m-1)+1=m by omega] at hd
  refine ⟨p,hpx,hp,?_⟩
  apply Nat.ModEq.add_left_cancel' (b % p)
  have he : b % p + m ≡ 0 [MOD p] :=
    ((Nat.mod_modEq b p).add_right m).trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hd))
  rw [Nat.add_sub_of_le (Nat.mod_lt b hp.pos).le]
  exact he.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm

end Fredrickson687.TransferDivisors
