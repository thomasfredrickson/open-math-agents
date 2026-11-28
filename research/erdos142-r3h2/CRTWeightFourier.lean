import Mathlib
/-!
Uniform finite Fourier approximation of the CRT progression weight.
The CRT definitions and theorem statement are from OpenAI Progressions,
revision 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
Thomas Fredrickson with Codex adapted the proof using David Loeffler's
torus Fourier density theorem in Mathlib.
-/

/- Fourier/RectangularGridCharacter.lean -/
namespace OAI
section
open scoped BigOperators ComplexConjugate ENNReal Real
open Finset Function MeasureTheory Set
namespace Erdos3.CircleFourier
noncomputable section
abbrev Circle := UnitAddCircle

def character (x : Circle) : ℂ := AddCircle.toCircle x

@[simp]
theorem character_zero : character 0 = 1 := by
  simp [character]

@[simp]
theorem character_add (x y : Circle) : character (x + y) = character x * character y := by
  unfold character
  rw [AddCircle.toCircle_add]
  rfl

end
end Erdos3.CircleFourier
end
end OAI

/- Fourier/CRTConfigurationTorus.lean -/
namespace OAI
section
namespace Erdos3
open scoped BigOperators
noncomputable def crtConfigurationEquiv {J : Type*} [Fintype J] (N : J → ℕ)
    (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) :
    (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ≃+ ((t : J × Bool) → ZMod (N t.1)) where
  toFun z t := if t.2 then ZMod.prodEquivPi N hN z.2 t.1 else ZMod.prodEquivPi N hN z.1 t.1
  invFun w := ((ZMod.prodEquivPi N hN).symm (fun j => w (j, false)),
    (ZMod.prodEquivPi N hN).symm (fun j => w (j, true)))
  left_inv z := by
    apply Prod.ext
    · change (ZMod.prodEquivPi N hN).symm (ZMod.prodEquivPi N hN z.1) = z.1
      exact (ZMod.prodEquivPi N hN).symm_apply_apply z.1
    · change (ZMod.prodEquivPi N hN).symm (ZMod.prodEquivPi N hN z.2) = z.2
      exact (ZMod.prodEquivPi N hN).symm_apply_apply z.2
  right_inv w := by
    funext ⟨j, b⟩
    cases b
    · change ZMod.prodEquivPi N hN ((ZMod.prodEquivPi N hN).symm (fun j => w (j, false))) j = _
      exact congrFun ((ZMod.prodEquivPi N hN).apply_symm_apply _) j
    · change ZMod.prodEquivPi N hN ((ZMod.prodEquivPi N hN).symm (fun j => w (j, true))) j = _
      exact congrFun ((ZMod.prodEquivPi N hN).apply_symm_apply _) j
  map_add' z v := by
    funext ⟨j, b⟩
    cases b
    · change ZMod.prodEquivPi N hN (z.1 + v.1) j = _
      exact congrFun (map_add (ZMod.prodEquivPi N hN) z.1 v.1) j
    · change ZMod.prodEquivPi N hN (z.2 + v.2) j = _
      exact congrFun (map_add (ZMod.prodEquivPi N hN) z.2 v.2) j

noncomputable def crtConfigurationTorus {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) :
    (ZMod (∏ j, N j) × ZMod (∏ j, N j)) →+ ((J × Bool) → UnitAddCircle) where
  toFun z t := ZMod.toAddCircle (crtConfigurationEquiv N hN z t)
  map_zero' := by ext t; simp
  map_add' z v := by ext t; simp

noncomputable def crtConfigurationCharacter {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (frequency : J × Bool → ℤ) :
    AddChar (ZMod (∏ j, N j) × ZMod (∏ j, N j)) ℂ where
  toFun z := ∏ t, CircleFourier.character (frequency t • crtConfigurationTorus N hN z t)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z v := by
    simp only [map_add, Pi.add_apply, smul_add, CircleFourier.character_add, Finset.prod_mul_distrib]

end Erdos3
end
end OAI

/- Fourier/TorusCellBudget.lean -/
namespace OAI
section
namespace Erdos3
open CircleFourier
open scoped NNReal
noncomputable def ambientTorusTent {J : Type*} [Fintype J] (q : ℕ) (x : J → UnitAddCircle) : ℝ :=
  max 0 (1 - (q : ℝ) / 4 * ‖x‖)

theorem ambientTorusTent_lipschitz {J : Type*} [Fintype J] (q : ℕ) :
    LipschitzWith ((q : ℝ≥0) / 4) (ambientTorusTent (J := J) q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |max 0 (1 - (q : ℝ) / 4 * ‖x‖) - max 0 (1 - (q : ℝ) / 4 * ‖y‖)| ≤ _
  calc
    _ ≤ |(1 - (q : ℝ) / 4 * ‖x‖) - (1 - (q : ℝ) / 4 * ‖y‖)| := by
      rw [max_comm 0 _, max_comm 0 _]
      exact abs_max_sub_max_le_abs _ _ _
    _ = (q : ℝ) / 4 * |‖x‖ - ‖y‖| := by
      rw [show (1 - (q : ℝ) / 4 * ‖x‖) - (1 - (q : ℝ) / 4 * ‖y‖) =
        -((q : ℝ) / 4) * (‖x‖ - ‖y‖) by ring, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) / 4)]
    _ ≤ _ := by
      simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, dist_eq_norm] using
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity : 0 ≤ (q : ℝ) / 4)

end Erdos3
namespace Erdos3
open scoped BigOperators NNReal
noncomputable def centeredTorusTent {J : Type*} [Fintype J] (q : ℕ)
    (c x : J → UnitAddCircle) : ℝ := ambientTorusTent q (x - c)

theorem centeredTorusTent_lipschitz {J : Type*} [Fintype J] (q : ℕ)
    (c : J → UnitAddCircle) : LipschitzWith ((q : ℝ≥0) / 4) (centeredTorusTent q c) := by
  unfold centeredTorusTent
  simpa only [mul_one, Function.comp_def, sub_eq_add_neg] using
    (ambientTorusTent_lipschitz (J := J) q).comp (isometry_add_right (-c)).lipschitz

end Erdos3
end
end OAI

/- Lattices/CRTProgressionVanishing.lean -/
namespace OAI
section
namespace Erdos3
open scoped BigOperators NNReal
noncomputable def progressionTorusCenter {J : Type*} (k : ℕ) : J × Bool → UnitAddCircle :=
  fun t => if t.2 then ((1 / (4 * (k : ℝ)) : ℝ) : UnitAddCircle) else ((1 / 4 : ℝ) : UnitAddCircle)

noncomputable def progressionTorusCutoff {J : Type*} [Fintype J] (k : ℕ)
    (w : J × Bool → UnitAddCircle) : ℝ :=
  centeredTorusTent (64 * k) (progressionTorusCenter k) w

theorem progressionTorusCutoff_lipschitz {J : Type*} [Fintype J] (k : ℕ) :
    LipschitzWith (((64 * k : ℕ) : ℝ≥0) / 4) (progressionTorusCutoff (J := J) k) :=
  centeredTorusTent_lipschitz _ _

noncomputable def crtProgressionWeight {J : Type*} [Fintype J] (N : J → ℕ)
    [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j))) (k : ℕ)
    (z : ZMod (∏ j, N j) × ZMod (∏ j, N j)) : ℝ :=
  progressionTorusCutoff k (crtConfigurationTorus N hN z)

end Erdos3
end
end OAI

namespace OAI.Erdos3
open scoped BigOperators NNReal

/-- For the CRT weight it suffices that torus characters span a dense subspace
in the uniform norm. The same finite coefficients work for all modulus tuples. -/
theorem exists_crtProgressionWeight_fourier {J : Type*} [Fintype J]
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → J × Bool → ℤ) (c : F → ℂ),
      ∀ (N : J → ℕ) [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
        (z : ZMod (∏ j, N j) × ZMod (∏ j, N j)),
        ‖(crtProgressionWeight N hN k z : ℂ) -
          ∑ a, c a * crtConfigurationCharacter N hN (frequency a) z‖ ≤ δ := by
  classical
  let f : C(UnitAddTorus (J × Bool), ℂ) :=
    ⟨fun x => (progressionTorusCutoff k x : ℂ),
      Complex.continuous_ofReal.comp (progressionTorusCutoff_lipschitz k).continuous⟩
  let V := Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := J × Bool)))
  have hf : f ∈ closure (V : Set C(UnitAddTorus (J × Bool), ℂ)) := by
    change f ∈ V.topologicalClosure
    rw [show V.topologicalClosure = ⊤ from UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf δ hδ
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  let e := (Fintype.equivFin ↥a.support).symm
  refine ⟨Fin (Fintype.card ↥a.support), inferInstance, fun i => (e i).1, fun i => a (e i).1, ?_⟩
  intro N _ hN z
  let x := crtConfigurationTorus N hN z
  have h := (ContinuousMap.dist_lt_iff hδ).mp hfg x
  rw [dist_eq_norm] at h
  change ‖f x - _‖ ≤ δ
  have he : (∑ i : Fin (Fintype.card ↥a.support), a (e i).1 * crtConfigurationCharacter N hN (e i).1 z) =
      (a.sum fun i b => b • UnitAddTorus.mFourier i) x := by
    calc
      _ = ∑ l : ↥a.support, a l.1 * crtConfigurationCharacter N hN l.1 z :=
        Fintype.sum_equiv e _ _ (fun i => rfl)
      _ = ∑ l ∈ a.support, a l * crtConfigurationCharacter N hN l z :=
        Finset.sum_coe_sort a.support (fun l => a l * crtConfigurationCharacter N hN l z)
      _ = (a.sum fun i b => b • UnitAddTorus.mFourier i) x := by
        simp only [Finsupp.sum, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
          smul_eq_mul]
        rfl
  rw [he]
  exact h.le

end OAI.Erdos3
