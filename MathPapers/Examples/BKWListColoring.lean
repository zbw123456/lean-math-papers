import MathPapers.Combinatorics.BKWAlgorithm

namespace MathPapers.Examples.BKWListColoring

open MathPapers.Combinatorics.BKWReference MathPapers.Combinatorics.BKWAlgorithm
open MathPapers.Combinatorics.BKWListColoring

/-- Three parallel edges with a different allowable triple on each edge. -/
def parallelGraph : Graph 3 := ⟨#v[0,0,0], #v[0,0,0]⟩

def parallelLists : Lists 3 ℕ := #v[#v[0,1,2],#v[1,2,3],#v[0,2,3]]

theorem parallel_colored :
    (∀ e, (solve parallelGraph parallelLists).get e ∈ palette parallelLists e) ∧
    proper parallelGraph Finset.univ (solve parallelGraph parallelLists).get := by
  apply solve_correct
  · unfold subcubic; decide
  · decide

/-- K₃,₃, with rows deliberately interleaved by endpoint. -/
def completeBipartite : Graph 9 :=
  ⟨#v[0,1,2,0,1,2,0,1,2], #v[0,1,0,1,2,1,2,0,2]⟩

def variedLists : Lists 9 ℕ := Vector.ofFn fun e => #v[e.val % 4, 4, 5]

theorem completeBipartite_is_cubic :
    ∀ e, (fibre completeBipartite.left Finset.univ e).card = 3 ∧
      (fibre completeBipartite.right Finset.univ e).card = 3 := by decide

theorem completeBipartite_colored :
    (∀ e, (solve completeBipartite variedLists).get e ∈ palette variedLists e) ∧
    proper completeBipartite Finset.univ (solve completeBipartite variedLists).get := by
  apply solve_correct
  · unfold subcubic; decide
  · decide

/-- Inspect the computed output independently of the general correctness proof. -/
def checkOutput {m : ℕ} (G : Graph m) (L : Lists m ℕ) (result : Vector ℕ m) : Bool :=
  (List.finRange m).all fun e => ((L.get e).toList.contains (result.get e)) &&
    (List.finRange m).all fun f => decide (e = f ∨ ¬ adjacent G e f ∨ result.get e ≠ result.get f)

#guard checkOutput parallelGraph parallelLists (solve parallelGraph parallelLists)
#guard checkOutput completeBipartite variedLists (solve completeBipartite variedLists)
#guard !(checkOutput parallelGraph parallelLists #v[1,1,2])
#guard (solve (⟨#v[],#v[]⟩ : Graph 0) (#v[] : Lists 0 ℕ)).toList.isEmpty

/- Changing the lists on the same multigraph changes the work of its actual scans. -/
#guard (execute parallelGraph parallelLists).clock () ≠
  (execute parallelGraph (Vector.replicate 3 #v[0,1,2])).clock ()

end MathPapers.Examples.BKWListColoring
