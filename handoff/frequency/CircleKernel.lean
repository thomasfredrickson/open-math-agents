import OAI.Combinatorics.Progressions.Fourier.TorusCellBudget
import OAI.Combinatorics.Progressions.Fourier.CyclicAffineCharacterPhase
import OAI.Combinatorics.Progressions.Estimates.ComplexPositiveMasks

/-! The published torus-grid partition, localized against the four positive character masks for the degree-one R1 inverse. OpenAI mathematics; extraction and registry integration by Thomas Fredrickson with Codex. -/
namespace Erdos142Circle
open Real Set OAI.Erdos3
open scoped BigOperators NNReal
open CircleFourier (character characterLipConstant)
abbrev Index := Fin 1 → Fin 8
abbrev Space := Fin 1 → ℝ
noncomputable def center (a : Index) : Space := torusGridCenter 8 a
noncomputable def cell (a : Index) : PatchKernel 1 := torusGridKernel 1 8 (by decide) a
noncomputable def weight (t : Bool × Bool) (a : Index) (z : Space) : ℝ :=
  complexPositiveMask t (character (((center a 0-z 0 : ℝ) : CircleFourier.Circle)))
theorem weight_bounds (t : Bool × Bool) (a : Index) (z : Space) :
    weight t a z ∈ Icc 0 1 := complexPositiveMask_bounds t (CircleFourier.norm_character _).le
theorem weight_lip (t : Bool × Bool) (a : Index) :
    LipschitzWith characterLipConstant (weight t a) := by
  have quot : LipschitzWith 1 (fun x : ℝ => (x : CircleFourier.Circle)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← AddCircle.coe_sub,NNReal.coe_one,one_mul,dist_eq_norm]
    exact QuotientAddGroup.norm_mk_le_norm
  have lin : LipschitzWith 1 (fun z : Space => center a 0 - z 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_left,NNReal.coe_one,one_mul] using dist_le_pi_dist x y 0
  unfold Erdos142Circle.weight
  simpa only [Function.comp_def,one_mul,mul_one,weight] using
    (complexPositiveMask_lipschitz t).comp (CircleFourier.character_lipschitz.comp (quot.comp lin))

noncomputable def localized (t : Bool × Bool) (a : Index) : PatchKernel 1 where
  value z := (cell a).value z * weight t a z
  nonneg z := mul_nonneg ((cell a).nonneg z) (weight_bounds t a z).1
  le_one z := by simpa using mul_le_mul ((cell a).le_one z) (weight_bounds t a z).2 (weight_bounds t a z).1 zero_le_one
  support z h := (cell a).support z (left_ne_zero_of_mul h)
  lip := (cell a).lip + characterLipConstant
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let b := (cell a).value
    let v := weight t a
    change |b x*v x-b y*v y| ≤ _ 
    calc
      _ = |(b x-b y)*v x+b y*(v x-v y)| := by congr 1;ring
      _ ≤ |(b x-b y)*v x|+|b y*(v x-v y)| := abs_add_le _ _
      _ ≤ |b x-b y|+|v x-v y| := by
        simp only [abs_mul,abs_of_nonneg (weight_bounds t a x).1,abs_of_nonneg ((cell a).nonneg y),b,v]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (weight_bounds t a x).2)
          (mul_le_of_le_one_left (abs_nonneg _) ((cell a).le_one y))
      _ ≤ _ := by
        rw [NNReal.coe_add,add_mul]
        exact add_le_add ((cell a).lipschitz.dist_le_mul x y) ((weight_lip t a).dist_le_mul x y)

theorem int_zero (z : ℤ) : (((z:ℝ):CircleFourier.Circle))=0 := by
  have h := AddCircle.coe_zsmul (p := (1:ℝ)) (n := z) (x := (1:ℝ))
  simpa only [zsmul_eq_mul,mul_one,AddCircle.coe_period,smul_zero] using h

theorem localized_value (t : Bool × Bool) (a : Index) (v : ℝ) :
    (localized t a).periodicValue ((fun _ => v) - center a) =
    (cell a).periodicValue ((fun _ => v) - center a) * complexPositiveMask t (character (v : CircleFourier.Circle)) := by
  change (∑' z : Fin 1 → ℤ, (cell a).value (fun i => (z i:ℝ)-(v-center a i)) *
    weight t a (fun i => (z i:ℝ)-(v-center a i))) = (∑' z : Fin 1 → ℤ, (cell a).value (fun i => (z i:ℝ)-(v-center a i))) * _
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  have eq : center a 0 - ((z 0:ℝ)-(v-center a 0)) = v-(z 0:ℝ) := by ring
  simp only [weight,eq,AddCircle.coe_sub,int_zero,sub_zero]

theorem partition (t : Bool × Bool) (v : ℝ) :
    ∑ a : Index, (localized t a).periodicValue ((fun _ => v) - center a) =
    complexPositiveMask t (character (v : CircleFourier.Circle)) := by
  simp_rw [localized_value]
  rw [← Finset.sum_mul]
  exact congrArg (· * complexPositiveMask t (character (v:CircleFourier.Circle)))
    (sum_torusGridKernel_periodicValue 1 8 (by decide) (fun _ => v)) |>.trans (one_mul _)
end Erdos142Circle
#print axioms Erdos142Circle.partition
