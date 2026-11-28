import FormalConjectures.ErdosProblems.«687»

/-!
# Distinct reserve primes shared by pairs of survivors

Thomas Fredrickson (@thomasfredrickson), with Codex.
Finite calculations use Alben Weeks's published 150-prime witness.
The separate paper proof uses analytic estimates for the September sieve.
-/
namespace Fredrickson687.ReservePairs

/-- One residue covers both positions of a pair separated by twice its prime. -/
theorem covers_both (n p : ℕ) : n + 2*p ≡ n [MOD p] := by
  simp [Nat.ModEq]

/-- Keep the classes already chosen for P, then give each survivor outside T
its own unused modulus. S is the initial survivor set and R the reserve. -/
theorem finish_with_singletons {S T R P : Finset ℕ} (a : ℕ → ℕ)
    (hP : P ⊆ R) (hit : ∀ n ∈ T, ∃ p ∈ P, n ≡ a p [MOD p])
    (room : (S \ T).card ≤ (R \ P).card) :
    ∃ b : ℕ → ℕ, (∀ p ∈ P, b p = a p) ∧
      ∀ n ∈ S, ∃ p ∈ R, n ≡ b p [MOD p] := by
  classical
  let U := S \ T
  have hc : Fintype.card ↥U ≤ (R \ P).card := by simpa [U] using room
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hc
  let value (p : ℕ) := if h : ∃ u : U, f u = p then (h.choose : ℕ) else 0
  refine ⟨fun p => if p ∈ P then a p else value p, ?_, ?_⟩
  · intro p hp
    exact if_pos hp
  intro n hn
  by_cases ht : n ∈ T
  · obtain ⟨p, hp, hnp⟩ := hit n ht
    exact ⟨p, hP hp, by simpa [hp] using hnp⟩
  · let u : U := ⟨n, Finset.mem_sdiff.mpr ⟨hn, ht⟩⟩
    have hp := Finset.mem_sdiff.mp (hf ⟨u, rfl⟩)
    have hu : ∃ v : U, f v = f u := ⟨u, rfl⟩
    have he : hu.choose = u := f.injective hu.choose_spec
    refine ⟨f u, hp.1, ?_⟩
    change n ≡ (if f u ∈ P then a (f u) else value (f u)) [MOD f u]
    rw [if_neg hp.2]
    change n ≡ (if h : ∃ v : U, f v = f u then (h.choose : ℕ) else 0) [MOD f u]
    rw [dif_pos hu, he]

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

def weeksStart : ℕ := 43245677261268386062361008587320800992903387680843559185366594455513263656147804980229095827208129889519132397750203809166075042913070238047458867850856282669640020996485865766433883465577000165114960306072383728548419379265154065560885021437195775424418915391033493967370978383323332817383143929922495935686302827410665280924133330134192192406671544549220171989

/-- No integer divisor from 2 through 431 divides the translated position. -/
def survives (n : ℕ) : Bool :=
  (List.range' 2 430).all (fun d => (weeksStart + n) % d != 0)

/-- Each entry contains the reserve prime and the smaller of the two positions. -/
def packing : List (ℕ × ℕ) := [
  (433, 652), (439, 250), (443, 2328), (449, 2160), (457, 2170),
  (461, 1560), (463, 1804), (467, 2094), (479, 414), (487, 118),
  (491, 1938), (499, 1930), (503, 564), (509, 2022), (521, 1548),
  (523, 1192), (541, 2242), (547, 838), (557, 2280), (563, 1962),
  (571, 832), (577, 988), (587, 1140), (593, 2118), (599, 1050),
  (601, 190), (607, 1180), (613, 1744), (617, 1614), (619, 604),
  (631, 1120), (641, 1110), (643, 742), (647, 1500), (659, 942),
  (661, 1492), (673, 1162), (677, 1698), (683, 2064), (691, 1390),
  (701, 228), (709, 922), (719, 222), (727, 2044), (733, 1132),
  (739, 1432), (743, 384), (751, 1792), (757, 1624), (761, 468),
  (769, 874), (773, 762), (787, 1360), (797, 1488), (809, 750),
  (811, 1600), (821, 378), (823, 154), (827, 324), (829, 880),
  (839, 1224), (857, 930), (859, 982)]

def endpoints (e : ℕ × ℕ) : List ℕ := [e.2, e.2 + 2*e.1]

theorem packing_verified :
    packing.length = 63 ∧ (packing.map Prod.fst).Nodup ∧
    (packing.flatMap endpoints).Nodup ∧
    (∀ e ∈ packing, 431 < e.1 ∧ e.1 ≤ 863 ∧ Nat.Prime e.1 ∧
      1 ≤ e.2 ∧ e.2 + 2*e.1 ≤ 3557 ∧ survives e.2 = true ∧
      survives (e.2 + 2*e.1) = true) := by
  decide


/-- A full assignment of the survivors after the original classes through 431. -/
def repaired : List (ℕ × List ℕ) := [
  (433, [832, 1698, 3430]), (439, [1660, 2538]), (443, [190, 1962, 2848]),
  (449, [228]), (457, [604, 1518]), (461, [2160, 3082]),
  (463, [1804, 2730]), (467, [250, 2118, 3052]), (479, [414, 1372]),
  (487, [1120, 2094]), (491, [2412, 3394]), (499, [1930, 2928]),
  (503, [384, 1390]), (509, [2022, 3040]), (521, [730, 2814]),
  (523, [1192, 2238]), (541, [1140, 3304]), (547, [1990, 3084]),
  (557, [2028, 3142]), (563, [1932, 3058]), (569, [1048, 3324]),
  (571, [1630, 2772]), (577, [988, 2142]), (587, [1548, 2722]),
  (593, [1842, 3028]), (599, [1392, 2590]), (601, [1180, 2382]),
  (607, [2170]), (613, [838, 2064]), (617, [1560, 2794]),
  (619, [2260, 3498]), (631, [564, 3088]), (641, [1110, 2392]),
  (643, [1624, 2910]), (647, [750, 2044]), (653, [1614, 2920]),
  (659, [1050, 2368]), (661, [652, 1974]), (673, [1162, 2508]),
  (677, [1128, 2482]), (683, [942, 2308]), (691, [118, 1500]),
  (701, [468, 1870]), (709, [922, 2340]), (719, [132, 1570]),
  (727, [874, 2328]), (733, [1132, 2598]), (739, [1492, 2970]),
  (743, [762, 2248]), (751, [1792, 3294]), (757, [880, 2394]),
  (761, [222, 1744]), (769, [742, 2280]), (773, [1938, 3484]),
  (787, [1360, 2934]), (797, [720, 2314]), (809, [1092, 2710]),
  (811, [1600, 3222]), (821, [378, 2020]), (823, [154, 1800]),
  (827, [324, 1978]), (829, [2242]), (839, [1224, 2902]),
  (853, [1432, 3138]), (857, [930, 2644]), (859, [982, 2700]),
  (863, [1488, 3214])]

private def oneResidue (e : ℕ × List ℕ) : Bool :=
  match e.2 with
  | [] => false
  | a :: rest => rest.all (fun n => n % e.1 == a % e.1)

/-- This partition covers every survivor once and uses only three triples. -/
theorem three_triples_suffice :
    (repaired.map Prod.fst).Nodup ∧
    (∀ e ∈ repaired, 431 < e.1 ∧ e.1 ≤ 863 ∧ Nat.Prime e.1 ∧ oneResidue e = true) ∧
    (repaired.flatMap Prod.snd).Nodup ∧
    (repaired.flatMap Prod.snd).all (fun n => 1 ≤ n && n ≤ 3557 && survives n) = true ∧
    (List.range' 1 3557).all
      (fun n => !survives n || (repaired.flatMap Prod.snd).contains n) = true ∧
    (repaired.filter (fun e => e.2.length == 1)).length = 3 ∧
    (repaired.filter (fun e => e.2.length == 2)).length = 61 ∧
    (repaired.filter (fun e => e.2.length == 3)).length = 3 := by
  decide

#print axioms three_triples_suffice

#print axioms packing_verified
#print axioms finish_with_singletons
end Fredrickson687.ReservePairs
