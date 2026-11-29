import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import OAI.Combinatorics.Progressions.Lattices.NativeProperAffineRecovery

/-! The published cyclic model of a small-doubling set, at its actual difference ratio. OpenAI source, Thomas Fredrickson with Codex integration. -/
namespace Erdos142Freiman
open Set OAI.Erdos3
open scoped Finset Classical Pointwise
theorem supplied : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro r s A hA hs
  let K := (#(A-A):ℝ)/#A
  have ha : 0 < (#A:ℝ) := by exact_mod_cast hA.card_pos
  have hd : 0 < (#(A-A):ℝ) := by exact_mod_cast (hA.sub hA).card_pos
  obtain ⟨n,J,B,f,hn,hJ,hJA,size,_,rfl,_,iso,bound,_⟩ := FreimanModel.exists_dense_cyclic_model_of_integer_vectors
    A hA (div_pos hd ha) (show (#(A-A):ℝ) ≤ K*#A by dsimp [K];rw [div_mul_cancel₀ _ ha.ne']) s hs
  exact ⟨⟨n,hn⟩,J,f,hJA,size,iso,bound⟩

theorem pointFin (input : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1) {r : ℕ}
    (A : Finset (Fin r → ℤ)) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) (s : ℕ) (hs : 0 < s) :
    ∃ (N : ℕ) (J : Finset (Fin r → ℤ)) (B : Finset (ZMod N)) (f : (Fin r → ℤ) → ZMod N),
      0 < N ∧ J.Nonempty ∧ J ⊆ A ∧ A.card ≤ (2 * s) * J.card ∧
      B.Nonempty ∧ B = J.image f ∧ B.card = J.card ∧
      IsAddFreimanIso s (J : Set _) (B : Set _) f ∧
      (N : ℝ) ≤ 2 * K ^ (2 * s) * A.card ∧
      (4 * (s : ℝ) * K ^ (2 * s))⁻¹ ≤ (B.card : ℝ) / N := by
  classical
  obtain ⟨n,J,f,hsub,hsize,iso,hbound⟩ := input r s A hA hs
  have ha : 0 < (#A:ℝ) := by exact_mod_cast hA.card_pos
  have hratio : (#(A-A):ℝ)/#A ≤ K := (div_le_iff₀ ha).mpr hsmall
  have bound : (n:ℝ) ≤ 2*K^(2*s)*#A := hbound.trans (by
    gcongr)
  have hJ : J.Nonempty := by
    by_contra! no
    simp [no] at hsize
    exact hA.ne_empty hsize
  have card : #(J.image f) = #J := Finset.card_image_of_injOn iso.bijOn.injOn
  refine ⟨n,J,J.image f,f,n.property,hJ,hsub,hsize,hJ.image f,rfl,card,iso,bound,?_⟩
  rw [card,← one_div]
  have hKp : 0 < K^(2*s) := pow_pos hK _
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hn : (0:ℝ)<n := by exact_mod_cast n.property
  apply (div_le_div_iff₀ (by positivity) hn).mpr
  have size : (#A:ℝ) ≤ 2*s*#J := by exact_mod_cast hsize
  calc
    1*(n:ℝ) = (n:ℝ) := one_mul _
    _ ≤ _ := bound
    _ ≤ _ := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 2*K^(2*s))
    _ = _ := by ring

theorem point (input : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1) {I : Type*} [Fintype I]
    (A : Finset (I → ℤ)) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) (s : ℕ) (hs : 0 < s) :
    ∃ (N : ℕ) (J : Finset (I → ℤ)) (B : Finset (ZMod N)) (f : (I → ℤ) → ZMod N),
      0 < N ∧ J.Nonempty ∧ J ⊆ A ∧ A.card ≤ (2 * s) * J.card ∧
      B.Nonempty ∧ B = J.image f ∧ B.card = J.card ∧
      IsAddFreimanIso s (J : Set _) (B : Set _) f ∧
      (N : ℝ) ≤ 2 * K ^ (2 * s) * A.card ∧
      (4 * (s : ℝ) * K ^ (2 * s))⁻¹ ≤ (B.card : ℝ) / N := by
  classical
  let e : (I → ℤ) ≃+ (Fin (Fintype.card I) → ℤ) := AddEquiv.arrowCongr (Fintype.equivFin I) (AddEquiv.refl ℤ)
  have he : IsAddFreimanIso s (A:Set _) (A.image e:Set _) e := AddEquivClass.isAddFreimanIso e (by
    rw [Finset.coe_image];exact e.injective.bijOn_image)
  let X := A.image e
  have hX : X.Nonempty := hA.image e
  have hXcard : X.card = A.card := Finset.card_image_of_injOn he.bijOn.injOn
  have hXsmall : ((X - X).card : ℝ) ≤ K * X.card := by
    have hdiff : X - X = (A - A).image e := by
      ext z
      simp only [X, Finset.mem_sub, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, e.map_sub x y⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (e.map_sub x y).symm⟩
    rw [hdiff, hXcard]
    exact (show (((A - A).image e).card : ℝ) ≤ (A - A).card by
      exact_mod_cast Finset.card_image_le).trans hsmall
  obtain ⟨N, X', B, g, hN, hX'ne, hX'sub, hsize, hBne, hB, hBcard,
      hg, hNsize, hdensity⟩ := pointFin input X hX hK hXsmall s hs
  let J := A.filter fun x => e x ∈ X'
  have hJA : J ⊆ A := Finset.filter_subset _ _
  have hJimage : J.image e = X' := by
    ext z
    constructor
    · rintro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hX'sub hz)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩, rfl⟩
  have heJ : IsAddFreimanIso s (J : Set _) (X' : Set _) e := by
    apply he.subset hJA
    refine ⟨?_, he.bijOn.injOn.mono hJA, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro z hz
      rw [← hJimage] at hz
      exact Finset.mem_image.mp hz
  have hJcard : X'.card = J.card := by
    rw [← hJimage]
    exact Finset.card_image_of_injOn heJ.bijOn.injOn
  have hJne : J.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hJcard]
    exact hX'ne.card_pos
  have hJsize : A.card ≤ (2 * s) * J.card := by
    simpa only [hXcard, hJcard] using hsize
  have hBimage : B = J.image (g ∘ e) := by
    rw [hB, ← hJimage, Finset.image_image]
  have hNsize' : (N : ℝ) ≤ 2 * K ^ (2 * s) * A.card := by
    simpa only [hXcard] using hNsize
  exact ⟨N, J, B, g ∘ e, hN, hJne, hJA, hJsize, hBne, hBimage,
    hBcard.trans hJcard, hg.comp heJ, hNsize', hdensity⟩

end Erdos142Freiman
#print axioms Erdos142Freiman.point
#print axioms Erdos142Freiman.supplied
