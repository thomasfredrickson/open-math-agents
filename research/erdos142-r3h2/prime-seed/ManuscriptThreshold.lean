import PrimeTerminal
/-!
# The interval threshold in the published manuscript implies the full prime seed

OpenAI, *Quasipolynomial Bounds for Arithmetic Progressions*, Theorem 1.1,
threshold (1.2), at revision 3344da59991ed94f9ba711217b29c1d760badfa6.
Threshold transfer for Lean 4.33.1 by Thomas Fredrickson (@thomasfredrickson) with Codex.
-/
namespace Erdos142PrimeSeed
open OAI.Erdos3
open scoped BigOperators Classical

/-- The ordinary one-based interval formulation of manuscript (1.2). -/
def ManuscriptThreshold (k : ℕ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
    B*(2+Real.log (1/δ))^B ≤ Real.log (m:ℝ) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 m → δ*m ≤ A.card → HasAP (A : Set ℕ) k

theorem prime_seed_of_manuscript_threshold {k : ℕ} (h : ManuscriptThreshold k) :
    PrimeBoxPatch (Fin 1) k := by
  obtain ⟨B,hB,ht⟩ := h
  obtain ⟨D,hD⟩ := exists_nat_ge B
  let C := 2*D+2
  refine ⟨C,by dsimp [C]; omega,1,zero_lt_one,?_⟩
  intro N _ _ _ _ f α p hα hp hl hn hf hm hfree
  let S := supportSet N f
  let A := S.map ⟨Nat.succ,Nat.succ_injective⟩
  have hcard : A.card = S.card := Finset.card_map _
  have hmass : α*(N 0:ℝ) ≤ A.card := by
    rw [hcard,← hm]
    exact mass_le_support_card N f (fun x => (hf x).2)
  have hsub : A ⊆ Finset.Icc 1 (N 0) := by
    intro x hx
    obtain ⟨n,hn',rfl⟩ := Finset.mem_map.mp hx
    have h := Finset.mem_range.mp (supportSet_subset N f hn')
    exact Finset.mem_Icc.mpr ⟨by simp,by simpa using h⟩
  have ha₁ : α ≤ 1 := by
    rw [← hm,← Fintype.expect_const (ι := (i : Fin 1) → ZMod (N i)) (1:ℝ)]
    exact Finset.expect_le_expect (fun x _ => (hf x).2)
  have hbase : 1 ≤ p+2 := by linarith
  have hpow : B ≤ (p+2)^D :=
    (hD.trans (show (D:ℝ) ≤ (2:ℝ)^D by exact_mod_cast Nat.lt_two_pow_self.le)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have hlog : 0 ≤ Real.log (1/α) := Real.log_nonneg ((one_le_div hα).mpr ha₁)
  have hBpow : (2+Real.log (1/α))^B ≤ (p+2)^D := calc
    _ ≤ (p+2)^B := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    _ ≤ (p+2)^(D:ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hD
    _ = _ := Real.rpow_natCast _ _
  have hbudget : B*(2+Real.log (1/α))^B ≤ (p+2)^C := calc
    _ ≤ (p+2)^D*(p+2)^D := mul_le_mul hpow hBpow (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = (p+2)^(D+D) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hbase (by dsimp [C]; omega)
  have hlogN : (p+2)^C ≤ Real.log (N 0:ℝ) := (Real.le_log_iff_exp_le (by exact_mod_cast NeZero.pos (N 0))).mpr (hn 0)
  have hN₂ : 2 ≤ N 0 := by
    have hN := (Real.add_one_le_exp ((p+2)^C)).trans (hn 0)
    exact_mod_cast (show (2:ℝ) ≤ N 0 by linarith [show 1 ≤ (p+2)^C from one_le_pow₀ hbase])
  obtain ⟨a,d,hd,hall⟩ := ht (N 0) hN₂ α hα ha₁ (hbudget.trans hlogN) A hsub hmass
  apply False.elim
  apply supportSet_free N f hfree
  by_cases hk : k = 0
  · exact ⟨0,1,by decide,by simp [hk]⟩
  have ha : 0 < a := by
    have ha' := hsub (by simpa using hall 0 (Nat.pos_of_ne_zero hk))
    exact (Finset.mem_Icc.mp ha').1
  refine ⟨a-1,d,hd,?_⟩
  intro i hi
  obtain ⟨n,hn',he⟩ := Finset.mem_map.mp (hall i hi)
  change n+1 = a+i*d at he
  exact (show a-1+i*d=n by omega) ▸ hn'

end Erdos142PrimeSeed
