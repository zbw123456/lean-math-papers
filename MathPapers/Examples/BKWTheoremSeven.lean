import MathPapers.Combinatorics.BKWSevenCorollaries
import MathPapers.Combinatorics.BKWSevenTime
import MathPapers.Combinatorics.BKWSevenFaceWalks
import Mathlib.Logic.Equiv.Fin.Rotate

namespace MathPapers.Examples.BKWTheoremSeven
open MathPapers.Combinatorics
open BKWCut BKWTheoremSeven BKWSevenThreshold BKWSevenPaint BKWSevenPeel BKWSevenSearch
open BKWSevenSurface BKWSevenFaceWalks BKWSevenIncidence BKWSevenGirth BKWSevenCorollaries
open BKWVariableLists
variable {n m : ℕ}

def checkEdges (G : Multi n m) (E : Input m ℕ) (w : Vector ℕ m) : Bool :=
  (List.finRange m).all fun e => (E.get e).contains (w.get e) &&
    (List.finRange m).all fun f => decide (e=f ∨ ¬touch G e f ∨ w.get e≠w.get f)

def checkTotal (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (w : Vector ℕ n × Vector ℕ m) : Bool :=
  checkEdges G E w.2 && (List.finRange n).all (fun x => (V.get x).contains (w.1.get x)) &&
    (List.finRange m).all (fun e => let a := w.1.get (G.first.get e); let b := w.1.get (G.second.get e)
                                    decide (a≠b ∧ w.2.get e ≠ a ∧ w.2.get e ≠ b))

def k23 : Multi 5 6 := ⟨#v[0,0,0,1,1,1],#v[2,3,4,2,3,4],by decide⟩
def k23Lists : Input 6 ℕ := #v[[0,1,1,2],[0,2,3],[2,3,4],[0,1,3],[1,2,3],[0,2,4]]
def triangle : Multi 3 3 := ⟨#v[0,1,2],#v[1,2,0],by decide⟩
def double : Multi 2 2 := ⟨#v[0,1],#v[1,0],by decide⟩
def four (n : ℕ) : Input n ℕ := Vector.replicate n [2,0,2,3,1]
def empty : Multi 0 0 := ⟨#v[],#v[],by decide⟩

#guard (first k23 (lists (Vector.replicate 5 []) k23Lists) (start 5 6 0)).isNone
#guard (search k23 (lists (Vector.replicate 5 []) k23Lists) (start 5 6 0) 4).isSome
#guard (edgeAlgorithm true k23 k23Lists 3 1).any (checkEdges k23 k23Lists)
#guard (totalAlgorithm false triangle (four 3) (four 3) 2 2).any (checkTotal triangle (four 3) (four 3))
#guard (totalAlgorithm false double (four 2) (four 2) 2 2).any (checkTotal double (four 2) (four 2))
#guard (totalAlgorithm true empty (#v[] : Input 0 ℕ) #v[] 4 1).isSome
#guard !(decide (totalAllowed 3 1 2)) && decide (totalAllowed 4 1 2)
#guard !(decide (totalAllowed 5 1 4)) && decide (totalAllowed 6 1 4)
#guard !(decide (totalAllowed 5 2 3)) && decide (totalAllowed 6 3 3)
#guard (List.range 7).map row == [(1,0),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)]
#guard surfaceT 0 == 6 && surfaceT 1 == 7 && surfaceT 8 == 10

#guard (BKWSevenTime.edgeRun true k23 k23Lists 3 1).value.any (checkEdges k23 k23Lists)
#guard (BKWSevenTime.totalRun false triangle (four 3) (four 3) 2 2).value.any (checkTotal triangle (four 3) (four 3))
#guard (BKWSevenTime.edgeRun true k23 k23Lists 3 1).clock () > (BKWSevenTime.edgeRun false k23 k23Lists 3 1).clock ()

def tree : Multi 5 4 := ⟨#v[0,0,0,0],#v[1,2,3,4],by decide⟩

def turn : Equiv.Perm (Side 4) where
  toFun a := if a.2 then (finRotate 4 a.1,false) else (a.1,true)
  invFun a := if a.2 then (a.1,false) else ((finRotate 4).symm a.1,true)
  left_inv := by rintro ⟨e,b⟩; cases b <;> simp
  right_inv := by rintro ⟨e,b⟩; cases b <;> simp

def sphereTree : WalkMap tree 1 2 where
  region _ := 0
  rev := Prod.snd
  next := turn
  same _ := rfl
  joins := by decide
  connected := by
    have eq (x : Fin 5) : cls tree.first.get tree.second.get x=cls tree.first.get tree.second.get 0 := by
      fin_cases x
      · rfl
      · exact (same_class tree.first.get tree.second.get 0).symm
      · exact (same_class tree.first.get tree.second.get 1).symm
      · exact (same_class tree.first.get tree.second.get 2).symm
      · exact (same_class tree.first.get tree.second.get 3).symm
    constructor
    intro x y
    induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact (eq a).trans (eq b).symm
  dualConnected := inferInstance
  euler := by decide

def drawing : Drawing tree 2 := ⟨5,4,1,tree,cells sphereTree,Function.Embedding.refl _,Function.Embedding.refl _,fun _ => rfl,fun _ => rfl⟩

theorem tree_girth (g : ℕ) : girthAtLeast tree g := by
  intro B ne cycle
  obtain ⟨e,he⟩ := ne
  obtain ⟨f,hf,inc⟩ := other_row tree cycle he (Or.inr rfl : incident tree (tree.second.get e) e)
  have leaf : ∀ i j, incident tree (tree.second.get i) j → i=j := by decide
  exact ((Finset.mem_erase.mp hf).1 (leaf e f inc).symm).elim

theorem sphere_tree_parameters :
    IsLeast {l | BKWSevenChoice.edgeChoosable tree l} 4 ∧ IsLeast {l | BKWSevenChoice.totalChoosable tree l} 5 :=
  ⟨(corollary_7_1 drawing (by decide) .ten (tree_girth _)).1 (by decide),
   (corollary_7_1 drawing (by decide) .ten (tree_girth _)).2 (by decide)⟩

end MathPapers.Examples.BKWTheoremSeven
