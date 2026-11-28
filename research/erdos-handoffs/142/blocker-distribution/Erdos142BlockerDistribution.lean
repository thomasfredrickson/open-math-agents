import Erdos142InteriorPacking

/-! Triple-weighted blocker tails in finite arithmetic-progression packings.
    Thomas Fredrickson with Codex, November 2026. -/
open Finset Erdos142 ShortTriples SharedBlocker
open OMA.R_Erdos142_erdos_142_variants_lower_R3
namespace BlockerDistribution

variable {ι : Type} [DecidableEq ι]

def load (P : Finset ι) (f : ι → ℕ) (x : ℕ) : ℕ := (P.filter (fun p => f p=x)).card

def heavy (P : Finset ι) (f : ι → ℕ) (T : ℕ) : Finset ι :=
  P.filter (fun p => T < load P f (f p))

/-- At most T times the number of available holes can be charged to holes of load at most T. -/
theorem light_capacity (P : Finset ι) (f : ι → ℕ) (H : Finset ℕ) (T : ℕ)
    (into : ∀ p ∈ P, f p ∈ H) :
    P.card ≤ (heavy P f T).card + H.card*T := by
  classical
  let Q := P \ heavy P f T
  have intoQ : ∀ p ∈ Q, f p ∈ H := fun p hp => into p (mem_sdiff.mp hp).1
  have small (x : ℕ) : (Q.filter (fun p => f p=x)).card ≤ T := by
    by_cases h : (Q.filter (fun p => f p=x)).Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have hq := mem_sdiff.mp hp
      have hn : load P f x ≤ T := by
        by_contra! ht
        exact hq.2 (mem_filter.mpr ⟨hq.1,he ▸ ht⟩)
      exact (card_le_card (filter_subset_filter _ (sdiff_subset : Q ⊆ P))).trans hn
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; omega
  have bound : Q.card ≤ H.card*T := by
    calc
      Q.card = ∑ x ∈ H, (Q.filter (fun p => f p=x)).card := by
        rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr intoQ]
      _ ≤ ∑ _x ∈ H, T := sum_le_sum fun x _ => small x
      _ = _ := by simp
  have hc := card_sdiff_add_card_eq_card (show heavy P f T ⊆ P from filter_subset ..)
  dsimp [Q] at bound
  omega

/-- All occupied points may serve as padding. The indexed triples are the disjoint
    points being counted. Distinct indices therefore describe distinct physical triples. -/
structure Pack (k N L : ℕ) (P : Finset ι) (S : Finset ℕ) (s d : ι → ℕ) : Prop where
  interior : S ⊆ Icc (k*L+1) (N-k*L)
  free : (S : Set ℕ).IsAPOfLengthFree k
  steps : ∀ p ∈ P, 0 < d p ∧ d p ≤ L
  occupied : ∀ p ∈ P, triple (s p) (d p) ⊆ S
  disjoint : (P : Set ι).PairwiseDisjoint (fun p => triple (s p) (d p))

def Legal (k N : ℕ) (P : Finset ι) (S : Finset ℕ) (s d f : ι → ℕ) : Prop :=
  ∀ p ∈ P, f p ∈ Icc 1 N ∧ f p ∉ S ∧ CanBlock k (f p) (s p,d p)

theorem legal_exists {k N L : ℕ} {P : Finset ι} {S : Finset ℕ} {s d : ι → ℕ}
    (hk : 4≤k) (pack : Pack k N L P S s d) : ∃ f, Legal k N P S s d f := by
  classical
  have ex (p) (hp : p∈P) : ∃ x ∈ Icc 1 N, x∉S ∧ CanBlock k x (s p,d p) := by
    have hb := mem_Icc.mp (pack.interior (pack.occupied p hp (show s p∈triple (s p) (d p) by simp [triple])))
    have hhole : ∃ i < k, s p+i*d p ∉ S := by
      by_contra! h
      exact (apFree_iff (by omega)).mp pack.free ⟨s p,d p,(pack.steps p hp).1,h⟩
    obtain ⟨i,hi,hm⟩ := hhole
    have hle := Nat.mul_le_mul hi.le (pack.steps p hp).2
    refine ⟨_,mem_Icc.mpr ⟨by omega,by omega⟩,hm, s p,0,i,by omega,hi,by simp,rfl⟩
  refine ⟨fun p => if hp : p∈P then (ex p hp).choose else 0,?_⟩
  intro p hp
  simpa only [dif_pos hp] using (ex p hp).choose_spec

theorem card_le_extremal {k N L : ℕ} {P : Finset ι} {S : Finset ℕ} {s d : ι → ℕ}
    (pack : Pack k N L P S s d) : P.card ≤ r k N := by
  have hinj : Set.InjOn s (P:Set ι) := by
    intro p hp q hq he
    by_contra hn
    apply disjoint_left.mp (pack.disjoint hp hq hn) (show s p ∈ triple (s p) (d p) by simp [triple])
    simp [he,triple]
  calc
    P.card = (P.image s).card := (card_image_of_injOn hinj).symm
    _ ≤ S.card := card_le_card (by
      intro x hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact pack.occupied p hp (by simp [triple]))
    _ ≤ _ := card_le_r (pack.interior.trans (Icc_subset_Icc (by omega) (Nat.sub_le ..))) pack.free

end BlockerDistribution
