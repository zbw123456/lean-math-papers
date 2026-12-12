import MathPapers.Combinatorics.BKWElevenFiveCut

/-! Three choices of the displaced edge. The cyclic sum of the three
polynomials restores the square Vandermonde and one extra difference.
A harmless monomial factor keeps the earlier target unchanged. -/
namespace MathPapers.Combinatorics.BKWElevenFiveTriangle
open Finset MvPolynomial BKWFiveOrbit BKWFiveFolded BKWFiveNorm BKWFiveGraph
open BKWElevenFiveSwap BKWElevenFiveDelta BKWElevenFiveCut

def pivot : Fin 3 → Cell := ![A,B,Cc]
def second : Fin 3 → Cell := ![B,Cc,A]
def third : Fin 3 → Cell := ![Cc,A,B]
def Y (i : Fin 2) := edge 0 (i.castLE (by decide : 2≤5))
def Z := edge 2 2

noncomputable def poly (i : Fin 2) (j : Fin 3) : Poly :=
  residual * (X (third j)-X (second j)) * (X (pivot j)-X (Y i)) *
    (X (pivot j)-X Z) * (X (Y i)-X Z) * X (edge 1 1)

theorem identity (i : Fin 2) :
    poly i 0 + poly i 1 + poly i 2 = polynomial * (X (Y i)-X Z) * X (edge 1 1) := by
  rw [decompose]
  simp [poly,third,second,pivot]
  ring

theorem some_test : ∃ (i : Fin 2) (j : Fin 3), (poly i j).coeff M ≠ 0 := by
  by_contra! no
  have eq (i : Fin 2) : (polynomial * X (Y i) * X (edge 1 1)).coeff M =
      (polynomial * X Z * X (edge 1 1)).coeff M := by
    have e := congrArg (coeff M) (identity i)
    simp only [coeff_add,no,zero_add,mul_sub,sub_mul,coeff_sub] at e
    exact sub_eq_zero.mp e.symm
  have same := (eq 0).trans (eq 1).symm
  change (polynomial * X (var (0,0)) * X (var (1,1))).coeff M =
    (polynomial * X (var (0,1)) * X (var (1,1))).coeff M at same
  rw [product,product] at same
  have neg : value (0,1) (1,1) = -value (0,1) (1,1) := negative _ _ _ _ perm sign (by decide)
  exact base (by omega)

theorem bound (i : Fin 2) (j : Fin 3) : (poly i j).totalDegree≤177 := by
  have one (u v : Cell) : (X u-X v : Poly).totalDegree≤1 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  unfold poly
  apply (totalDegree_mul _ _).trans
  apply add_le_add _ (le_of_eq (totalDegree_X (R:=ℤ) (edge 1 1)))
  apply (totalDegree_mul _ _).trans
  apply add_le_add _ (one _ _)
  apply (totalDegree_mul _ _).trans
  apply add_le_add _ (one _ _)
  apply (totalDegree_mul _ _).trans
  apply add_le_add _ (one _ _)
  exact (totalDegree_mul _ _).trans (add_le_add BKWElevenFiveCut.degree (one _ _))

end MathPapers.Combinatorics.BKWElevenFiveTriangle
