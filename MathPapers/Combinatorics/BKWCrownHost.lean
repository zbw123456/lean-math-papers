import MathPapers.Combinatorics.BKWCrownHostRegular
import MathPapers.Combinatorics.BKWCrownPlusLists
import MathPapers.Combinatorics.BKWCrownBoundary

/-! Transfer the crown bounds to arbitrary oriented endpoint tables.
The complementary perfect matching is an explicit hypothesis only for
the nonregular theorem. -/
namespace MathPapers.Combinatorics.BKWCrownHost

open Finset BKWCut BKWBalancedOrder BKWVertexGraph BKWCrownHostEmbedding
  BKWRectangleSubgraphs BKWSectionSevenQuestions BKWShannon BKWSevenChoice
  BKWCrownHostRegular BKWForestBundles
variable {n m d : ℕ}

def Covered (d : ℕ) := d ≤ 1 ∨ d.Prime ∨ (d+1).Prime

def budget (d : ℕ) := if d=1 then 3 else d+1

theorem host (ok : Covered d) :
    mixedChoosable (BKWCrownGeneralGraph.graph d) (budget d) (budget d) := by
  by_cases low : d ≤ 1
  · exact (BKWCrownBoundary.small (n := d) (by omega)).1
  unfold budget
  rw [if_neg (by omega : d ≠ 1)]
  rcases ok with h|h|h
  · omega
  · by_cases eq : d=2
    · subst d
      exact BKWCrownGeneralLists.six_cycle.1
    letI : Fact d.Prime := ⟨h⟩
    exact BKWCrownPlusLists.lists (by omega)
  · letI : Fact (d+1).Prime := ⟨h⟩
    exact BKWCrownGeneralLists.lists (by omega)

theorem upper (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (size : (shoreSet s false).card = d+1) (matchable : MissingMatching G s)
    (ok : Covered d) : mixedChoosable G (budget d) (budget d) :=
  restrict G hs s bp size matchable (host ok)

theorem upper_of_excess (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (size : (shoreSet s false).card = d+1)
    (matchable : MissingMatching G s) (nz : BKWCrownGeneralCoefficient.excess d ≠ 0) :
    mixedChoosable G (d+1) (d+1) :=
  restrict G hs s bp size matchable (BKWCrownGeneralLists.lists_of_excess nz)

theorem one_lower (G : Multi n m) (max : maxDegree G = 1) {k : ℕ}
    (h : totalChoosable G k) : 3 ≤ k := by
  have nonempty : 0 < m := by
    by_contra! no
    have cap : maxDegree G ≤ 0 := Finset.sup_le fun x _ =>
      ((star G x).card_le_univ.trans (by simpa using no))
    omega
  let e : Fin m := ⟨0,nonempty⟩
  have inc : e ∈ bundle G (G.first.get e) (G.second.get e) :=
    (mem_bundle _).mpr ⟨Or.inl rfl,Or.inr rfl⟩
  exact (Nat.add_le_add_right (card_pos.mpr ⟨e,inc⟩) 2).trans
    (bundle_lower G (ordinary_of_lists G h) ⟨e,Or.inl ⟨rfl,rfl⟩⟩)

theorem lower (G : Multi n m) (max : maxDegree G = d) (x : Fin n) {k : ℕ}
    (h : totalChoosable G k) : budget d ≤ k := by
  unfold budget
  split_ifs with one
  · exact one_lower G (max.trans one) h
  by_cases pos : 0 < d
  · rw [←max]
    exact total_lower G (max ▸ pos) h
  have z := star_lower G (ordinary_of_lists G h) x
  omega

theorem exact_matching (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (size : (shoreSet s false).card = d+1)
    (matchable : MissingMatching G s) (max : maxDegree G = d) (ok : Covered d) :
    IsLeast {k | totalChoosable G k} (budget d) := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < (shoreSet s false).card by omega)
  exact ⟨upper G hs s bp size matchable ok,fun _ => lower G max x⟩

theorem mixed_matching (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (size : (shoreSet s false).card = d+1)
    (matchable : MissingMatching G s) (max : maxDegree G = d) (ok : Covered d) :
    mixedChoosable G (maxDegree G + 2) (maxDegree G + 1) := by
  rw [max]
  by_cases one : d=1
  · have mixed := BKWCrownBoundary.small_conjecture_C (n := d) (by omega)
    rw [BKWCrownGeneralGraph.maximum] at mixed
    exact restrict G hs s bp size matchable mixed
  have uniform := upper G hs s bp size matchable ok
  rw [budget,if_neg one] at uniform
  intro V E hv he
  exact uniform V E (fun i => (Nat.le_succ _).trans (hv i)) he

theorem exact_regular (G : Multi n m) (hs : simple G) (bp : ∃ s, twoColor G univ s)
    (reg : Regular G d) (size : n=2*(d+1)) (ok : Covered d) :
    IsLeast {k | totalChoosable G k} (budget d) := by
  obtain ⟨s,h,sizes⟩ := BKWCrownHostRegular.partition G bp reg size
  exact exact_matching G hs s h (sizes false) (matching G hs s h reg sizes)
    (maximum G reg size) ok

theorem regular_conjecture_C (G : Multi n m) (hs : simple G) (bp : ∃ s, twoColor G univ s)
    (reg : Regular G d) (size : n=2*(d+1)) (ok : Covered d) :
    mixedChoosable G (maxDegree G + 2) (maxDegree G + 1) := by
  obtain ⟨s,h,sizes⟩ := BKWCrownHostRegular.partition G bp reg size
  exact mixed_matching G hs s h (sizes false) (matching G hs s h reg sizes)
    (maximum G reg size) ok

end MathPapers.Combinatorics.BKWCrownHost
