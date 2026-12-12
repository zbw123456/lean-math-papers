import MathPapers.Combinatorics.BKWComponentCoreClock

/-! Disconnected indexed input with repeated string labels and two
different local degrees; the empty graph permits the empty colour type. -/
namespace MathPapers.Combinatorics.BKWComponentExamples
open BKWCut BKWVariableLists
def separate : Multi 3 1 where
  first := #v[0]
  second := #v[1]
  distinct := by decide

def vertices : Input 3 String := #v[["red","red","blue","teal"],["blue","red","teal"],["ivory","ivory","blue"]]
def edges : Input 1 String := #v[["red","teal","teal"]]

example : (BKWComponentTables.solve separate vertices edges).1.isSome := by decide
example : (BKWComponentTables.solve separate (#v[["red"],["blue"],[]] : Input 3 String) edges).1=none := by decide
example : (BKWComponentCore.paint separate (Vector.replicate 3 ["red","teal","blue"]) edges).isSome := by decide

def empty : Multi 0 0 where
  first := #v[]
  second := #v[]
  distinct := fun e => Fin.elim0 e

example : (BKWComponentCore.paint empty (Vector.replicate 0 ([] : List Empty)) (Vector.replicate 0 [])).isSome := by decide

end MathPapers.Combinatorics.BKWComponentExamples
