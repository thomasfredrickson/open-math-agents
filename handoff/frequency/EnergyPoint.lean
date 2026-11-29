import EnergyBound
namespace Erdos142Energy
open scoped Pointwise Finset Classical
theorem map_energy {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (A : Finset G) : (A.map e.toEquiv.toEmbedding).addEnergy (A.map e.toEquiv.toEmbedding) = A.addEnergy A := by
  classical
  let q := (e.toEquiv.prodCongr e.toEquiv).prodCongr (e.toEquiv.prodCongr e.toEquiv)
  unfold Finset.addEnergy
  symm
  apply Finset.card_bij (fun a _ => q a)
  · intro a ha
    rcases a with ⟨⟨x,y⟩,z,t⟩
    simp only [Finset.mem_filter, Finset.mem_product] at ha ⊢
    obtain ⟨⟨⟨hx,hy⟩,hz,ht⟩,he⟩ := ha
    exact ⟨⟨⟨Finset.mem_map_of_mem _ hx,Finset.mem_map_of_mem _ hy⟩,
      Finset.mem_map_of_mem _ hz,Finset.mem_map_of_mem _ ht⟩,by
        change e x+e z=e y+e t
        simpa only [map_add] using congrArg e he⟩
  · intro a _ b _ h
    exact q.injective h
  · intro b hb
    rcases b with ⟨⟨x,y⟩,z,t⟩
    simp only [Finset.mem_filter,Finset.mem_product] at hb
    obtain ⟨⟨⟨hx,hy⟩,hz,ht⟩,he⟩ := hb
    obtain ⟨x₀,hx₀,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨z₀,hz₀,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨t₀,ht₀,rfl⟩ := Finset.mem_map.mp ht
    refine ⟨((x₀,y₀),z₀,t₀),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hx₀,hy₀⟩,Finset.mem_product.mpr ⟨hz₀,ht₀⟩⟩,?_⟩,rfl⟩
    change e x₀+e z₀=e y₀+e t₀ at he
    exact e.injective (by simpa only [map_add] using he)

theorem map_difference {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (A : Finset G) : (A-A).map e.toEquiv.toEmbedding =
      A.map e.toEquiv.toEmbedding - A.map e.toEquiv.toEmbedding := by
  ext b
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp ha
    exact Finset.mem_sub.mpr ⟨_,Finset.mem_map_of_mem _ hx,_,Finset.mem_map_of_mem _ hy,(map_sub e x y).symm⟩
  · rintro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp h
    obtain ⟨x₀,hx₀,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_map.mpr ⟨x₀-y₀,Finset.mem_sub.mpr ⟨x₀,hx₀,y₀,hy₀,rfl⟩,map_sub e x₀ y₀⟩

theorem point (input : Input) {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (henergy : K⁻¹ * (#A : ℝ)^3 ≤ (A.addEnergy A : ℝ)) :
    ∃ S ⊆ A, S.Nonempty ∧ (2^4:ℝ)⁻¹*K⁻¹*#A ≤ (#S:ℝ) ∧
      (#(S-S):ℝ) ≤ (2^14:ℝ)*K^6*#S := by
  classical
  let e : G ≃+ Shrink.{0} G := Shrink.addEquiv.symm
  let A' := A.map e.toEquiv.toEmbedding
  have hE : A'.addEnergy A' = A.addEnergy A := map_energy e A
  have ha : #A' = #A := Finset.card_map _
  obtain ⟨S,hS,hSn,hs,hd⟩ := bounded input A' hA.map hK (by simpa only [ha,hE] using henergy)
  refine ⟨S.map e.symm.toEquiv.toEmbedding,?_,hSn.map,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp (hS hx)
    exact (show e.symm x = a by rw [← eq]; exact e.symm_apply_apply a) ▸ ha
  · simpa only [Finset.card_map,ha] using hs
  · rw [← map_difference,Finset.card_map,Finset.card_map]
    exact hd
end Erdos142Energy
#print axioms Erdos142Energy.point
