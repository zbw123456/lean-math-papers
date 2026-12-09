import MathPapers.Combinatorics.BKWTheoremThree

namespace MathPapers.Examples.BKWTheoremThree

open MathPapers.Combinatorics.BKWReference MathPapers.Combinatorics.BKWTightMatching
open MathPapers.Combinatorics.BKWHallBlock MathPapers.Combinatorics.BKWVariableLists
open MathPapers.Combinatorics.BKWTheoremThree

/-- A degree-four star and a separate edge. The final row has one distinct label. -/
def mixed : Graph 5 := ⟨#v[0,0,0,0,1], #v[0,1,2,3,4]⟩
def mixedLists : Input 5 ℕ := #v[[0,1,2,3],[2,4,0,1,2],[5,4,3,0],[1,5,4,2],[9,9]]

theorem mixed_colored : ∃ w, solve mixed mixedLists = some w ∧ finished mixed mixedLists w := by
  obtain ⟨w,eq,mem,hp⟩ := theorem_3 mixed mixedLists (by decide)
  exact ⟨w,eq,fun e => List.mem_toFinset.mpr (mem e),hp⟩

/-- Separate deficient components force a price gap with equally many incident vertices on each shore. -/
def unbalancedComponents : Graph 4 := ⟨#v[0,0,1,2],#v[0,1,2,2]⟩

theorem tight_block_computed :
    let M := hallMatching unbalancedComponents Finset.univ
    closed unbalancedComponents Finset.univ M ∧ minimalHall unbalancedComponents Finset.univ M := by
  exact lemma_3_1_minimal _ _ (by decide) (by decide)

/-- An independent executable checker inspects each list and each pair of edges. -/
def check {m : ℕ} (G : Graph m) (L : Input m ℕ) (answer : Option (Vector ℕ m)) : Bool :=
  match answer with
  | none => false
  | some v => (List.finRange m).all fun e => (L.get e).contains (v.get e) &&
      (List.finRange m).all fun f => decide (e = f ∨ ¬adjacent G e f ∨ v.get e ≠ v.get f)

#guard check mixed mixedLists (solve mixed mixedLists)
#guard !(check mixed mixedLists (some #v[0,0,0,0,9]))
#guard let a := auction unbalancedComponents Finset.univ 17 (initial 4)
       (List.finRange 4).any fun e => a.price.get e > 4
#guard (hallMatching unbalancedComponents Finset.univ).card = 1

def square : Graph 4 := ⟨#v[0,0,1,1],#v[0,1,0,1]⟩
#guard (hallMatching square Finset.univ).card = 2
#guard check square (Vector.replicate 4 [10,11]) (solve square (Vector.replicate 4 [10,11]))

def parallel : Graph 4 := ⟨#v[0,0,0,0],#v[7,7,7,7]⟩
#guard check parallel (Vector.replicate 4 [1,2,3,4]) (solve parallel (Vector.replicate 4 [1,2,3,4]))
#guard (solve parallel (Vector.replicate 4 [1,1,1,1])).isNone
#guard (solve (⟨#v[],#v[]⟩ : Graph 0) (#v[] : Input 0 Empty)).isSome

end MathPapers.Examples.BKWTheoremThree
