import Mathlib
/-! Integral additive energy in the published R1 inverse proof. OpenAI, integrated by Thomas Fredrickson with Codex. -/
namespace Erdos142Energy
open scoped Pointwise Finset Classical
def Input : Prop :=
 ∀ (G : Type) [Fintype G] [AddCommGroup G] (A : Finset G), let a := #A
 let E := A.addEnergy A
 ∃ S ⊆ A, E ≤ 16*#S*a^2 ∧ #(S-S)*E^6 ≤ 16384*a^18*#S
end Erdos142Energy
