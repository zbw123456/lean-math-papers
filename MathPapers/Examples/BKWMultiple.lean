import MathPapers.Combinatorics.BKWMultiple

namespace MathPapers.Examples.BKWMultiple

open MathPapers.Combinatorics.BKWReference MathPapers.Combinatorics.BKWVariableLists
open MathPapers.Combinatorics.BKWMultiple MathPapers.Combinatorics.BKWMultipleRounds
open MathPapers.Combinatorics.BKWListColoring

/-- Two parallel edges and one independent edge with a smaller local list. -/
def graph : Graph 3 := ⟨#v[0,0,1],#v[2,2,3]⟩
def lists : Input 3 ℕ := #v[[0,1,2,3,0],[3,2,1,0],[1,1,4]]

/-- Read the computed rows independently of the rank, matching and budget proofs. -/
def check {m : ℕ} (G : Graph m) (L : Input m ℕ) (g : Vector ℕ m) (v : Vector (List ℕ) m) : Bool :=
  (List.finRange m).all fun e =>
    (v.get e).length == g.get e && (v.get e).dedup.length == g.get e &&
    (v.get e).all (L.get e).contains &&
    (List.finRange m).all fun f => decide (e = f ∨ ¬adjacent G e f) ||
      (v.get e).all fun k => !(v.get f).contains k

#guard check graph lists #v[2,2,2] (solve graph lists 2)
#guard check graph lists #v[1,1,1] (solve graph lists 1)
#guard !(check graph lists #v[2,2,2] #v[[0,1],[1,2],[1,4]])
#guard !(check graph lists #v[2,2,2] #v[[0,0],[1,2],[1,4]])

-- Unequal demands, with zero demand on an edge that still offers colours.
#guard check graph lists #v[1,3,0] (paint graph #v[0,1,0] lists (schedule lists) #v[1,3,0]).value
#guard (solve graph (Vector.replicate 3 ([] : List Empty)) 0).toList.map List.length == [0,0,0]
#guard (solve (⟨#v[],#v[]⟩ : Graph 0) (#v[] : Input 0 Empty) 1000000).toList.isEmpty

theorem parallel_sets_disjoint :
    Disjoint ((solve graph lists 2).get 0).toFinset ((solve graph lists 2).get 1).toFinset :=
  (theorem_3_multiple graph lists 2 (by decide)).2 0 1 (by decide) (by decide)

end MathPapers.Examples.BKWMultiple
