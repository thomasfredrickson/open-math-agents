import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1

/-! The representatives 1 + x.val send a cyclic AP-free set of any nonzero
modulus into an interval AP-free set of exactly the same cardinality.
Thomas Fredrickson with Codex. -/

open Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1.H2 := by
  intro k p hk hp E hE
  let : NeZero p := ⟨hp.ne'⟩
  let shift : ZMod p ↪ ℕ :=
    ⟨fun x => x.val + 1, fun x y h => ZMod.val_injective p (Nat.add_right_cancel h)⟩
  let S := E.map shift
  have hS : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hn
    change x.val + 1 ∈ Finset.Icc 1 p
    exact Finset.mem_Icc.mpr ⟨by omega, x.val_lt⟩
  have hdecode {n : ℕ} (hn : n ∈ S) : (n : ZMod p) - 1 ∈ E := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hn
    change ((x.val + 1 : ℕ) : ZMod p) - 1 ∈ E
    simpa using hx
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a, d, hd, hmem⟩
    have ha : 1 ≤ a := by simpa using (Finset.mem_Icc.mp (hS (hmem 0 (by omega)))).1
    have had : a + d ≤ p := by simpa using (Finset.mem_Icc.mp (hS (hmem 1 (by omega)))).2
    have hdp : d < p := by omega
    have hne : (d : ZMod p) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hv
      omega
    refine hE ⟨(a : ZMod p) - 1, d, hne, fun i hi => ?_⟩
    rw [show (a : ZMod p) - 1 + (i : ZMod p) * d = ((a + i * d : ℕ) : ZMod p) - 1 by
      push_cast
      ring]
    exact hdecode (hmem i hi)
  simpa [S] using card_le_r hS hfree
