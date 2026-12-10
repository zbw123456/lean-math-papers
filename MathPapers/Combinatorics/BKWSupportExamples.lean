import MathPapers.Combinatorics.BKWEvenMulticircuit

namespace MathPapers.Combinatorics.BKWSupportExamples

open Finset BKWCut BKWVertexGraph BKWShannon BKWEvenMulticircuit BKWSevenChoice
open BKWSectionSevenQuestions

-- The two shores each have a vertex of multiplicity-degree four. All
-- four vertices have two distinct neighbours; several edge rows are reversed.
def circuit : Multi 4 7 :=
  ⟨#v[0,2,0,3,1,3,2],#v[2,0,2,0,3,1,1],by decide⟩

theorem rows : ∀ e, Ends (Equiv.swap (0 : Fin 2) 1) (circuit.first.get e) (circuit.second.get e) := by
  unfold Ends
  decide

theorem circuit_lists : mixedChoosable circuit 6 4 := by
  have h := even_multicircuit (n := 2) circuit (Equiv.swap 0 1) rows
  rwa [show maxDegree circuit = 4 by decide] at h

example : (star circuit 0).card = 4 ∧ (nbr circuit univ 0).card = 2 ∧
    (star circuit 2).card = 4 ∧ (nbr circuit univ 2).card = 2 := by decide

#guard (BKWSupportLists.solve circuit (palette 4 6) (palette 7 4)).isSome

end MathPapers.Combinatorics.BKWSupportExamples
