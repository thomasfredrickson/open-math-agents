import Mathlib.LinearAlgebra.TensorProduct.Defs

/- Mathlib d13f23b723b8, LinearAlgebra/TensorProduct/Defs.lean.
The tmul-zero case in the published induction principle follows from the
zero tensor identity. Apply the registry induction principle to the remaining cases.
Released under the Apache License 2.0. -/

open scoped TensorProduct

namespace TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

@[elab_as_elim]
protected theorem inductionOn {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa only [zero_tmul] using tmul (0 : M) (0 : N)) tmul add

end TensorProduct
