import OMAStatements.S_oeis_a140427
import Mathlib

/-!
# Partial sums of the earliest order-three binary de Bruijn cycle

The least word with eight distinct cyclic triples is 00010111 (decimal 23).
The first eight dimension increments give these bits, including the increment
from length seven to eight. Adding eight to the length adds four to both
dimensions in an increment, so the comparison repeats at every length.
-/

namespace A140427Proof
open OMA.S_oeis_a140427

private theorem first_word : (List.range 256).find? isDeBruijn = some 23 := by
  decide

private theorem increment : ∀ n : ℕ, kappa (n+1) = kappa n + digit 23 n
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | n + 8 => by
    have previous := increment n
    have periodic : digit 23 (n+8) = digit 23 n := by simp [digit]
    change kappa (n+1) + 4 = (kappa n + 4) + digit 23 (n+8)
    rw [previous, periodic]
    omega

end A140427Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a140427.main := by
  refine ⟨23, A140427Proof.first_word, ?_⟩
  intro n
  induction n with
  | zero => simp [OMA.S_oeis_a140427.kappa]
  | succ n ih => rw [Finset.sum_range_succ, A140427Proof.increment, ih]
