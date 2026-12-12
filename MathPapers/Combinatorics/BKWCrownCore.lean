import MathPapers.Combinatorics.BKWCrownCoreTransfer
import MathPapers.Combinatorics.BKWCrownHall

/-! Exact list-total thresholds for multigraphs with crown-embeddable cores. -/
namespace MathPapers.Combinatorics.BKWCrownCore
open Finset BKWCut BKWBalancedOrder BKWVertexGraph BKWCrownHostEmbedding
  BKWRectangleSubgraphs BKWSectionSevenQuestions BKWShannon BKWSevenChoice
  BKWCrownHost BKWCrownHostRegular BKWForestBundles BKWCoreTransfer
  BKWCrownCoreTransfer BKWCrownCoreLeaf BKWNineRestriction
variable {n m d D : ℕ}

theorem simple_room (G : Multi n m) (hs : simple G) (high : 2 ≤ D) : Reserve G D := by
  intro x y h
  have ne : x ≠ y := by rintro rfl; exact no_self G x h
  have key (e) (he : e ∈ bundle G x y) : s(G.first.get e,G.second.get e) = s(x,y) := by
    obtain ⟨a,b⟩ := (mem_bundle G).mp he
    rcases a with a | a <;> rcases b with b | b
    · exact (ne (a.trans b.symm)).elim
    · rw [a,b]
    · rw [a,b,Sym2.eq_swap]
    · exact (ne (a.trans b.symm)).elim
  have one : (bundle G x y).card ≤ 1 :=
    card_le_one.mpr fun e he f hf => hs ((key e he).trans (key f hf).symm)
  omega

theorem upper (G : Multi n m) (cap : maxDegree G ≤ D) (room : Reserve G D)
    (bound : budget d ≤ D+1) (ok : totalChoosable (graph G) (budget d)) :
    totalChoosable G (D+1) := by
  apply lift_uniform G cap room
  exact fun V E hv he => ok V E (fun x => bound.trans (hv x)) (fun e => bound.trans (he e))

def threshold (G : Multi n m) := if MaxBundle G then maxDegree G+2 else maxDegree G+1

theorem exact_core (G : Multi n m) (edges : 0 < m)
    (bound : budget d ≤ maxDegree G+1) (ok : totalChoosable (graph G) (budget d)) :
    IsLeast {k | totalChoosable G k} (threshold G) := by
  have pos := positive_degree G edges
  unfold threshold
  split
  next big =>
    constructor
    · apply upper G (Nat.le_succ _) _ (d := d) (by omega) ok
      intro x y _
      exact Nat.lt_succ_of_le (bundle_le G x y)
    · intro k h
      obtain ⟨x,y,ne,eq⟩ := big
      have low := bundle_lower G (ordinary_of_lists G h) (isolated_pair G ne eq edges).1
      omega
  next small =>
    refine ⟨(max_iff G edges).mpr ⟨?_,small⟩,fun _ h => total_lower G pos h⟩
    exact fun V E hv he => ok V E (fun x => bound.trans (hv x)) (fun e => bound.trans (he e))

theorem exact_hall (G : Multi n m) (edges : 0 < m) (bound : budget d ≤ maxDegree G+1)
    (hs : simple (graph G)) (s : Fin (size (BKWCoreSets.core G)) → Bool)
    (bp : twoColor (graph G) univ s) (left : (shoreSet s false).card = d+1)
    (right : (shoreSet s true).card = d+1) (small : BKWCrownHall.NoLarge (graph G) s (d+1))
    (ok : Covered d) : IsLeast {k | totalChoosable G k} (threshold G) :=
  exact_core G edges bound (BKWCrownHost.upper (graph G) hs s bp left
    (BKWCrownHall.matching (graph G) s left right small) ok)

theorem exact_regular_core (G : Multi n m) (edges : 0 < m) (bound : budget d ≤ maxDegree G+1)
    (hs : simple (graph G)) (bp : ∃ s, twoColor (graph G) univ s)
    (reg : Regular (graph G) d) (sz : size (BKWCoreSets.core G)=2*(d+1)) (ok : Covered d) :
    IsLeast {k | totalChoosable G k} (threshold G) :=
  exact_core G edges bound (exact_regular (graph G) hs bp reg sz ok).1

theorem simple_iff (G : Multi n m) (hs : simple G) (high : 2 ≤ D) (cap : maxDegree G ≤ D) :
    totalChoosable G (D+1) ↔ totalChoosable (graph G) (D+1) := by
  rw [uniform_iff G cap,and_iff_left (simple_room G hs high)]

end MathPapers.Combinatorics.BKWCrownCore
