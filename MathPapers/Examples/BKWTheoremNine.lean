import MathPapers.Combinatorics.BKWNineTime
import MathPapers.Examples.BKWTheoremEight
import MathPapers.Examples.BKWTheoremSeven

namespace MathPapers.Examples.BKWTheoremNine
open MathPapers.Combinatorics BKWCut BKWVariableLists BKWNineSearch BKWTheoremNine
open MathPapers.Examples.BKWTheoremEight
open MathPapers.Examples.BKWTheoremSeven (checkEdges checkTotal tree drawing)

/-- Each row contains k distinct colours and repeats its first colour. -/
def palettes (n k : ℕ) : Input n ℕ := Vector.ofFn fun i =>
  let offset := i.val%3
  offset :: (List.range k).map (fun c => c+offset)

def edgeState (n m : ℕ) := BKWTheoremSeven.start n m 0

def kind (s : Step n m) : ℕ := match s with
  | .done => 0
  | .one (.inl _) => 1
  | .one (.inr _) => 2
  | .group B _ => 3+B.card

#guard (edgeAlgorithm empty (palettes 0 12)).isSome
#guard (totalAlgorithm empty (palettes 0 13) (palettes 0 13)).isSome
#guard kind (choose triangle (edgeState 3 3)) == 2
#guard (edgeAlgorithm triangle (palettes 3 12)).any (checkEdges triangle (palettes 3 12))
#guard (totalAlgorithm tree (palettes 5 13) (palettes 4 13)).any (checkTotal tree (palettes 5 13) (palettes 4 13))
#guard (BKWNineTime.totalRun triangle (palettes 3 13) (palettes 3 13)).value ==
  totalAlgorithm triangle (palettes 3 13) (palettes 3 13)
#guard kind (choose k212 (edgeState 14 24)) == 3+4
#guard (totalAlgorithm k212 (palettes 14 13) (palettes 24 13)).any (checkTotal k212 (palettes 14 13) (palettes 24 13))
#guard kind (choose k311 (edgeState 14 33)) == 3+33
#guard (edgeAlgorithm k311 (palettes 33 12)).any (checkEdges k311 (palettes 33 12))

/-- Keep the first two low stars for the batch. At high vertex zero the
other edge colours and the vertex colour are all distinct. -/
def remainingAtZero (a b : ℕ) (hb : 0<b) (e : Fin (a*b)) (U : Finset (Fin (a+b))) :=
  let G := completeBipartite a b hb
  let S : BKWSevenPaint.Active (a+b) (a*b) := (Finset.univ : BKWSevenPaint.Active (a+b) (a*b)).filter fun t => t.elim (fun v => decide (v.val<a)) (fun _ => true) = true
  let w := BKWSevenPaint.table (n := a+b) (m := a*b) fun t => some (t.elim (fun _ => 12) (fun f => f.val%b))
  let F := BKWEightConfigurations.rows G U
  (BKWSevenPaint.free G (fun _ => List.range 13) (S \ BKWSevenBatch.tags F) w (.inr e)).toFinset.card

#guard remainingAtZero 3 11 (by decide) 0 {3,4} == 3
#guard remainingAtZero 2 12 (by decide) 0 {2,3} == 2

theorem sphere_star_edges :
    ∃ c, edgeAlgorithm tree (BKWSevenChoice.palette 4 12)=some c ∧
      BKWDecomposition.coloring tree (BKWSevenChoice.palette 4 12) c := by
  have sg : BKWSevenSurface.simple tree := by
    unfold BKWSevenSurface.simple Set.InjOn
    decide
  exact theorem_9_edges tree drawing (by decide) sg (D := 12) (by decide) (by decide) _ (by simp [BKWSevenChoice.palette_get])

end MathPapers.Examples.BKWTheoremNine
