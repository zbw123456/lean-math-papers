import MathPapers.Combinatorics.PlanarColorSigns

open MathPapers.Combinatorics.PlanarColorSigns MathPapers.Combinatorics.CubicEdgeColoring
open MathPapers.Combinatorics.CycleTriangleColoring MathPapers.Combinatorics.AlonTarsi
open MvPolynomial

namespace MathPapers.Examples.PlanarColorSigns

/-- The cyclic edge lists at the four vertices of the tetrahedron. -/
def tetraStar : Fin 4 → Fin 3 → Fin 6 :=
  ![![2,0,1], ![3,0,4], ![5,1,3], ![4,2,5]]

def tetraFace (d : Fin 4 × Fin 3) : Fin 4 :=
  (![![1,2,3], ![0,3,2], ![0,1,3], ![0,2,1]] : Fin 4 → Fin 3 → Fin 4) d.1 d.2

def tetraEnds (d : Fin 6 × Bool) : Fin 4 × Fin 3 :=
  if d.2 then (![(1,1),(2,1),(3,1),(2,2),(3,0),(3,2)] : Fin 6 → Fin 4 × Fin 3) d.1
  else (![(0,1),(0,2),(0,0),(1,0),(1,2),(2,0)] : Fin 6 → Fin 4 × Fin 3) d.1

def tetraDarts : Fin 6 × Bool ≃ Fin 4 × Fin 3 where
  toFun := tetraEnds
  invFun d := (tetraStar d.1 d.2, (tetraEnds (tetraStar d.1 d.2, true) == d))
  left_inv := by change ∀ i, _ = i; decide
  right_inv := by change ∀ i, _ = i; decide

/-- The rooted dual tree joins face zero to each other face, using edges 5, 4 and 3.
Its complementary primal tree is the three-edge star about vertex zero. -/
def tetraMap : TreeCotree tetraStar (Fin 4) where
  ends := tetraDarts
  edgeAt := by decide
  face := tetraFace
  reverseLeft := by decide
  reverseRight := by decide
  cotree := {3,4,5}
  path := ![[],[5],[4],[3]]
  extendPath := by decide
  order := fun _ => 0
  peel := by decide

theorem tetraStar_injective : ∀ v, Function.Injective (tetraStar v) := by
  change ∀ v, ∀ ⦃i j⦄, tetraStar v i = tetraStar v j → i = j
  decide

/-- The ordinary four face labels directly certify both list and ordinary edge chromatic numbers. -/
theorem tetra_list_chromatic :
    let G := underlying (lineOrientation tetraStar tetraStar_injective)
    IsLeast {k | WithPalette G k} 3 ∧ IsLeast {k | FromLists G k} 3 := by
  apply corollary_7_5_of_four_faces tetraMap tetraStar_injective (id : Fin 4 → Fin 4)
  change ∀ d, tetraFace d ≠ tetraFace (next d)
  decide

/-- Every Tait coloring of the tetrahedron gives the same signed value 16. -/
theorem tetra_evaluation (c : Fin 6 → Fin 3) (hc : Good tetraStar c) :
    eval (fun e => colorValue (c e)) (orientationPolynomial (lineOrientation tetraStar tetraStar_injective)) = 16 := by
  rw [planar_evaluation tetraMap tetraStar_injective c hc]
  decide

end MathPapers.Examples.PlanarColorSigns
