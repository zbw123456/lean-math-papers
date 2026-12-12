import MathPapers.Combinatorics.BKWCrownFour
import MathPapers.Combinatorics.BKWCubicCube

/-! The concrete endpoint vectors coincide. The two orientations give opposite
signed coefficients, both of absolute value 48. -/
namespace MathPapers.Combinatorics.BKWCrownFourComparison

open BKWCrownGeneralGraph BKWCrownGeneralPolynomial BKWSevenChoice

theorem graph_eq : graph 3 = BKWCubicCube.graph := by
  rfl

open BKWCrownGeneralGrid BKWCrownGeneralEndpoints

def position : Cell 3 → Fin 20 :=
  Sum.elim ![14,4,16,9] (fun ij =>
    ![![0,1,2,3],![13,12,15,10],![11,5,8,7],![18,6,19,17]] ij.1 ij.2)

theorem position_slot : ∀ o : Objects 3, position (slot o) = BKWCubicCube.position o := by
  decide

def indices : List (Fin 4) := [0,1,2,3]

def star (c : Fin 4 → Cell 3) : List (Fin 20 × Fin 20) :=
  indices.flatMap fun i => (indices.filter (fun j => i < j)).map fun j =>
    (position (c j),position (c i))

def oriented : List (Fin 20 × Fin 20) :=
  (indices.flatMap fun i => star (entry i)) ++
    (indices.flatMap fun j => star (column j)) ++
      (indices.flatMap fun i => (indices.filter (fun j => i ≠ j)).map fun j =>
        (position (right j),position (left i)))

def descending (uv : Fin 20 × Fin 20) : Fin 20 × Fin 20 :=
  if uv.1 < uv.2 then uv.swap else uv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem orientations :
    (oriented.map descending).Perm BKWCubicCube.pairs ∧
      (oriented.filter (fun uv => uv.1 < uv.2)).length = 21 := by decide

theorem coefficients : (poly 3).coeff (target 3) =
    -(BKWCubicGrid.poly BKWCubicCube.pairs).coeff (BKWCubicGrid.target BKWCubicCube.rank) := by
  rw [BKWCrownFour.coefficient,BKWCubicCube.coefficient_value]
  decide

theorem cube : IsLeast {k | totalChoosable BKWCubicCube.graph k} 4 := by
  rw [←graph_eq]
  exact BKWCrownFour.list_number

end MathPapers.Combinatorics.BKWCrownFourComparison
