import MathPapers.Combinatorics.BKWShannon

namespace MathPapers.Examples.BKWShannon

open MathPapers.Combinatorics.BKWCut MathPapers.Combinatorics.BKWVariableLists
open MathPapers.Combinatorics.BKWDecomposition MathPapers.Combinatorics.BKWShannon

/-- A doubled side of a triangle, an independent edge and an isolated vertex.
The parallel edges are intentionally presented in opposite endpoint orders. -/
def doubledTriangle : Multi 6 5 :=
  ⟨#v[0,1,1,2,3],#v[1,0,2,0,4],by decide⟩

def lists : Input 5 ℕ := #v[[0,1,2,3,0],[1,3,2,0],[2,1,0,3],[3,2,1,0],[8,8]]

def check {n m} (G : Multi n m) (L : Input m ℕ) (answer : Option (Vector ℕ m)) : Bool :=
  match answer with
  | none => false
  | some w => (List.finRange m).all fun e => (L.get e).contains (w.get e) &&
      (List.finRange m).all fun f => decide (e = f ∨ ¬touch G e f ∨ w.get e ≠ w.get f)

theorem local_lists_work : ∃ w, solve doubledTriangle lists = some w ∧ coloring doubledTriangle lists w :=
  theorem_4 _ _ (by decide)

#guard maxDegree doubledTriangle == 3
#guard (List.finRange 5).map (edgeBound doubledTriangle) == [4,4,4,4,1]
#guard check doubledTriangle lists (solve doubledTriangle lists)
#guard !(check doubledTriangle lists (some #v[0,0,2,3,8]))
#guard let L := Vector.replicate 5 [0,1,2,3]
       check doubledTriangle L (solve doubledTriangle L)
#guard let G : Multi 0 0 := ⟨#v[],#v[],by decide⟩
       (solve G (#v[] : Input 0 Empty)).isSome
#guard let G : Multi 3 0 := ⟨#v[],#v[],by decide⟩
       maxDegree G == 0 && (solve G (#v[] : Input 0 Empty)).isSome

/-- F contains just one of two parallel edges. H contains every edge, including the edge of F. -/
theorem overlapping_cover :
    let F := #v[true,false,false,false,false]
    let s := #v[false,true,false,false,false,false]
    let L := Vector.replicate 5 [0,1,2,3,4,5]
    ∃ w, (decompose doubledTriangle F s L).value = some w ∧ coloring doubledTriangle L w := by
  apply lemma_4_1_cover doubledTriangle _ (Vector.replicate 5 true)
  · unfold MathPapers.Combinatorics.BKWBipartitePart.separated
    decide
  · decide
  · decide

end MathPapers.Examples.BKWShannon
