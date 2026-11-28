import RadixPatch
/-!
# One-dimensional density increments on unions of residue classes

Thomas Fredrickson (@thomasfredrickson) with Codex. This module converts an
ordinary average over a union of residue classes into an OpenAI polynomial patch.
-/
namespace Erdos142PrimeSeed
open OAI.Erdos3
open scoped BigOperators Classical

theorem patch_of_residue_average {Ω : Type*} [Fintype Ω] {d s q : ℕ}
    (hs : 1 ≤ s) (hq : 8 ≤ q) (u : Ω → ℕ) (w : Ω → ℝ) (R : Finset (ZMod (q^d)))
    {σ : ℝ} (hσ : 0 < σ)
    (hR : σ ≤ 𝔼 x, if (u x : ZMod (q^d)) ∈ R then w x else 0) :
    ∃ A : PolynomialPatch (Fin 1) s d, (A.kernel.lip:ℝ) = q ∧
      σ/(8:ℝ)^d ≤ 𝔼 x, w x * A.value (fun _ => (u x:ℝ)) := by
  classical
  let m := q^d
  have hm : 0 < m := pow_pos (by omega) _
  let rem (x : Ω) : Fin m := ⟨u x % m,Nat.mod_lt _ hm⟩
  let mass (r : Fin m) := (m:ℝ) * 𝔼 x, if rem x = r then w x else 0
  have transfer (g : Fin m → ℝ) : (𝔼 r, mass r * g r) = 𝔼 x, w x * g (rem x) := by
    have he (r : Fin m) : mass r * g r = m *
        (𝔼 x, if rem x = r then w x * g r else 0) := by
      dsimp only [mass]
      rw [mul_assoc,Finset.expect_mul]
      congr 1
      apply Finset.expect_congr rfl
      intro x _
      split_ifs <;> simp
    simp only [he,Fintype.expect_eq_sum_div_card (fun r : Fin m => _),Fintype.card_fin,
      ← Finset.mul_sum,← Finset.expect_sum_comm]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne')]
    simp
  let g := fun r : Fin m => if (r.val : ZMod m) ∈ R then (1:ℝ) else 0
  have hcast (x : Ω) : ((rem x).val : ZMod m) = (u x : ZMod m) := by simp [rem]
  have hgain : σ ≤ 𝔼 r, max 0 (mass r) := calc
    _ ≤ 𝔼 x, w x * g (rem x) := by
      simpa only [g,hcast,mul_ite,mul_one,mul_zero] using hR
    _ = _ := (transfer g).symm
    _ ≤ _ := Finset.expect_le_expect (fun r _ => by
      dsimp only [g]
      split_ifs <;> simp)
  obtain ⟨A,hL,period,hscore⟩ := exists_periodic_radix_patch hs hq (le_refl m) mass hσ hgain
  refine ⟨A,hL,hscore.trans_eq ((transfer (fun r => A.value (fun _ => (r.val:ℝ)))).trans ?_)⟩
  apply Finset.expect_congr rfl
  intro x _
  congr 1
  have hp := period (u x % m) (u x / m)
  rw [show u x % m + q^d*(u x/m) = u x from Nat.mod_add_div _ _] at hp
  exact hp.symm

/-- A density excess on a periodic set is sufficient at the exact seed budget.
No upper bound on the input modulus occurs in this implication. -/
theorem prime_patch_of_residue_average {k d q : ℕ} (hk : 3 ≤ k) (hq : 8 ≤ q)
    (N : Fin 1 → ℕ) [∀ i, NeZero (N i)] (f : ((i : Fin 1) → ZMod (N i)) → ℝ)
    (R : Finset (ZMod (q^d))) {α ξ b : ℝ}
    (hcost : (d:ℝ)+Real.log (2+(q:ℝ)) ≤ b)
    (hmass : Real.exp (-b)*(8:ℝ)^d ≤ 𝔼 x, if ((x 0).val : ZMod (q^d)) ∈ R
      then f x-(1+ξ)*α else 0) :
    ∃ A : PolynomialPatch (Fin 1) (k-2) d,
      (d:ℝ)+Real.log (2+(A.kernel.lip:ℝ)) ≤ b ∧
      Real.exp (-b) ≤ 𝔼 x, (f x-(1+ξ)*α)*A.value (fun i => ((x i).val:ℝ)) := by
  obtain ⟨A,hL,ha⟩ := patch_of_residue_average (by omega : 1 ≤ k-2) hq
    (fun x : (i : Fin 1) → ZMod (N i) => (x 0).val) (fun x => f x-(1+ξ)*α) R
    (by positivity : 0 < Real.exp (-b)*(8:ℝ)^d) hmass
  rw [mul_div_cancel_right₀ _ (by positivity : (8:ℝ)^d ≠ 0)] at ha
  refine ⟨A,hL ▸ hcost,ha.trans_eq ?_⟩
  apply Finset.expect_congr rfl
  intro x _
  congr 2
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

end Erdos142PrimeSeed
