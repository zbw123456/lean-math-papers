import MathPapers.Combinatorics.BKWTotalTime

namespace MathPapers.Examples.BKWTotalColoring

open MathPapers.Combinatorics.BKWCut MathPapers.Combinatorics.BKWVertexGraph
open MathPapers.Combinatorics.BKWVertexTheorem MathPapers.Combinatorics.BKWVertexPaint
open MathPapers.Combinatorics.BKWVariableLists MathPapers.Combinatorics.BKWTotalColoring
open MathPapers.Combinatorics.BKWTotalTime

def check {n m} (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (out : Option (Vector ℕ n × Vector ℕ m)) : Bool :=
  match out with
  | none => false
  | some (v,w) =>
    (List.finRange n).all (fun x => (V.get x).contains (v.get x)) &&
    (List.finRange m).all fun e => (E.get e).contains (w.get e) &&
      decide (v.get (G.first.get e) ≠ v.get (G.second.get e) ∧ w.get e ≠ v.get (G.first.get e) ∧
        w.get e ≠ v.get (G.second.get e)) &&
      (List.finRange m).all (fun f => decide (e = f ∨ ¬touch G e f ∨ w.get e ≠ w.get f))

def square : Multi 4 4 := ⟨#v[0,1,2,3],#v[1,2,3,0],by decide⟩

-- All vertex lists have size exactly two. Each edge initially offers four distinct colours.
#guard let V := Vector.replicate 4 [0,1,1]
       let E := Vector.replicate 4 [0,1,2,3]
       check square V E ((execute true square V E).value)

-- For a tight square with a pendant edge, separate the block and extend through the cutvertex.
def pendantSquare : Multi 5 5 := ⟨#v[0,1,2,3,0],#v[1,2,3,0,4],by decide⟩
#guard let V := #v[[0,1,2],[0,1],[0,1],[0,1],[2]]
       valid pendantSquare Finset.univ V (table pendantSquare V)

-- Tight non-clique of degree three, with the same list at every vertex.
def bicubic : Multi 6 9 := ⟨#v[0,0,0,1,1,1,2,2,2],#v[3,4,5,3,4,5,3,4,5],by decide⟩
#guard let V := Vector.replicate 6 [0,1,2]
       valid bicubic Finset.univ V (table bicubic V)

def triangle : Multi 3 3 := ⟨#v[0,1,2],#v[1,2,0],by decide⟩
#guard let V := Vector.replicate 3 [0,1]
       !(decide (valid triangle Finset.univ V (table triangle V)))

-- An odd cycle can nevertheless be coloured when its actual palettes differ.
#guard let V := #v[[0,1],[1,2],[0,2]]
       valid triangle Finset.univ V (table triangle V)

-- A nonbipartite component with two oppositely entered parallel edges, plus an isolate.
def parallelTriangle : Multi 4 4 := ⟨#v[0,1,1,2],#v[1,0,2,0],by decide⟩
def vertexLists : Input 4 ℕ := #v[[0,1,2],[0,1],[0,1],[9,9]]
def edgeLists : Input 4 ℕ := Vector.replicate 4 [0,1,2,3,4,5,5]
theorem parallel_local : ∃ w, solve false parallelTriangle vertexLists edgeLists = some w ∧
    totalLegal parallelTriangle vertexLists edgeLists w := by
  apply corollary_5_2
  · unfold MathPapers.Combinatorics.BKWVertexPaint.sufficient
    decide
  · have slack : ∀ r : Fin 4, ∃ x ∈ component parallelTriangle Finset.univ r,
        (nbr parallelTriangle (component parallelTriangle Finset.univ r) x).card < (pal vertexLists x).card := by decide
    exact fun r => Or.inl (slack r)
  · decide

#guard check parallelTriangle vertexLists edgeLists ((execute false parallelTriangle vertexLists edgeLists).value)
#guard !(check parallelTriangle vertexLists edgeLists (some (#v[2,0,1,9],#v[2,3,4,5])))
#guard (nbr parallelTriangle Finset.univ 0).card == 2 && (star parallelTriangle 0).card == 3

#guard let G : Multi 0 0 := ⟨#v[],#v[],by decide⟩
       let E : Input 0 Empty := #v[]
       (solve false G E E).isSome && (solve true G E E).isSome

#guard let G : Multi 1 0 := ⟨#v[],#v[],by decide⟩
       let E : Input 0 ℕ := #v[]
       (solve false G #v[[7]] E).isSome && (solve false G #v[[]] E).isNone

end MathPapers.Examples.BKWTotalColoring
