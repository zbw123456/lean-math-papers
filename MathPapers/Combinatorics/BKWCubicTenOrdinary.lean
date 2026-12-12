import MathPapers.Combinatorics.BKWCubicTenHosts
import MathPapers.Combinatorics.BKWRegularShoreEquality
import MathPapers.Combinatorics.BKWForestBundles

/-! The two cubic equibipartite boards on ten vertices have different
ordinary total chromatic numbers. The five-colour lower bound follows
from the regular-shore count and the absence of an empty rectangle. -/
namespace MathPapers.Combinatorics.BKWCubicTenOrdinary
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenChoice
open CGMNReplacementBounds BKWCubicTenHosts

theorem four_impossible : ¬ordinaryColorable (graph false) 4 := by
  rintro ⟨w,ok⟩
  obtain ⟨i,j,k,l,ij,kl,A,B,C,D⟩ := BKWRegularShoreEquality.rectangle (d:=3) (graph false) ok
    (regular false) left right row (col false) (fun i e => (endpoints false i e).1)
    (fun i e => (endpoints false i e).2) (by decide)
  rcases no_rectangle i j k l ij kl with h|h|h|h
  · exact A h
  · exact B h
  · exact C h
  · exact D h

def cycleColors : Vector ℕ 10 × Vector ℕ 15 :=
  (Vector.ofFn (fun x => if x.val<5 then 0 else 1),
   Vector.ofFn (fun e => ((col false e).val+5-(row e).val)%5))

def splitColors : Vector ℕ 10 × Vector ℕ 15 :=
  (#v[0,0,1,3,2,0,0,1,3,2],#v[2,1,3,3,2,1,2,3,0,1,2,0,3,1,0])

theorem cycle_legal : totalLegal (graph false) (palette 10 5) (palette 15 5) cycleColors := by
  constructor
  · constructor <;> decide
  · constructor
    · constructor <;> decide
    · decide

theorem split_legal : totalLegal (graph true) (palette 10 4) (palette 15 4) splitColors := by
  constructor
  · constructor <;> decide
  · constructor
    · constructor <;> decide
    · decide

theorem cycle_exact : IsLeast {k | ordinaryColorable (graph false) k} 5 := by
  refine ⟨⟨cycleColors,cycle_legal⟩,?_⟩
  intro k hk
  have low := BKWForestBundles.star_lower (graph false) hk 0
  rw [regular] at low
  have ne : k≠4 := fun eq => four_impossible (eq ▸ hk)
  omega

theorem split_exact : IsLeast {k | ordinaryColorable (graph true) k} 4 := by
  refine ⟨⟨splitColors,split_legal⟩,?_⟩
  intro k hk
  simpa only [regular] using BKWForestBundles.star_lower (graph true) hk 0

end MathPapers.Combinatorics.BKWCubicTenOrdinary
