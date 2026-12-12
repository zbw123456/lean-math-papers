import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-! Seven coordinate polynomial obtained after identifying the five translates
of each left vertex, right vertex and edge of a fixed cyclic offset. -/
namespace MathPapers.Combinatorics.BKWFiveFolded

open Finset MvPolynomial
open scoped BigOperators

abbrev Slot := Fin 7

noncomputable def clique {R : Type*} [CommRing R] (v : Fin 6 → V) : MvPolynomial V R :=
  ∏ i, ∏ j ∈ Ioi i, ((X (v j) : MvPolynomial V R) - X (v i))

def row : Fin 6 → Slot := ![0,2,3,4,5,6]

def col : Fin 6 → Slot := ![1,2,6,5,4,3]

noncomputable def folded : MvPolynomial Slot (ZMod 5) :=
  clique row * clique col * (X 1-X 0)^5

def degreeAt : Slot → ℕ := ![5,6,4,5,5,5,5]

noncomputable def target : Slot →₀ ℕ := Finsupp.equivFunOnFinite.symm degreeAt

theorem target_apply (v : Slot) : target v = degreeAt v := Finsupp.equivFunOnFinite_symm_apply_toFun _ _

end MathPapers.Combinatorics.BKWFiveFolded
