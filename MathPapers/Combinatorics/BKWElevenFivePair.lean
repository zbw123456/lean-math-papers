import MathPapers.Combinatorics.BKWElevenFiveDelta

/-! Six quadratic factors. At least one separates a designated cell
from two cells in a common column, on three distinct rows. -/
namespace MathPapers.Combinatorics.BKWElevenFivePair
open Finset MvPolynomial BKWFiveOrbit BKWFiveFolded BKWFiveNorm BKWFiveGraph BKWElevenFiveSwap BKWElevenFiveDelta

abbrev Test := Fin 6

def a : Test → Pos := ![(0,1),(0,0),(1,0),(1,3),(0,1),(1,3)]
def b : Test → Pos := ![(2,1),(3,0),(3,0),(2,3),(2,1),(3,3)]
def c : Test → Pos := ![(1,0),(2,1),(2,3),(0,0),(1,3),(2,1)]

noncomputable def poly (i : Test) : Poly :=
  polynomial * (X (var (a i))-X (var (c i))) * (X (var (b i))-X (var (c i)))

theorem expand (i : Test) : (poly i).coeff M = value (a i) (b i) - value (c i) (b i) -
    (value (a i) (c i) - value (c i) (c i)) := by
  simp only [poly,mul_sub,sub_mul,coeff_sub,product]

set_option maxHeartbeats 2400000 in
theorem some_test : ∃ i, (poly i).coeff M ≠ 0 := by
  by_contra! no
  have h0 : value (0,1) (2,1) - value (1,0) (2,1) - (value (0,1) (1,0) - value (1,0) (1,0)) = 0 := (expand 0).symm.trans (no 0)
  have h1 : value (0,0) (3,0) - value (2,1) (3,0) - (value (0,0) (2,1) - value (2,1) (2,1)) = 0 := (expand 1).symm.trans (no 1)
  have h2 : value (1,0) (3,0) - value (2,3) (3,0) - (value (1,0) (2,3) - value (2,3) (2,3)) = 0 := (expand 2).symm.trans (no 2)
  have h3 : value (1,3) (2,3) - value (0,0) (2,3) - (value (1,3) (0,0) - value (0,0) (0,0)) = 0 := (expand 3).symm.trans (no 3)
  have h4 : value (0,1) (2,1) - value (1,3) (2,1) - (value (0,1) (1,3) - value (1,3) (1,3)) = 0 := (expand 4).symm.trans (no 4)
  have h5 : value (1,3) (3,3) - value (2,1) (3,3) - (value (1,3) (2,1) - value (2,1) (2,1)) = 0 := (expand 5).symm.trans (no 5)
  have n3_0_0 : value (0,1) (1,0) = -value (0,0) (1,1) := negative _ _ _ _ perm sign (by decide)
  have n6_6_0 : value (2,1) (3,0) = -value (2,1) (3,0) := negative _ _ _ _ perm sign (by decide)
  have n7_2_0 : value (0,0) (2,1) = -value (1,0) (2,1) := negative _ _ _ _ perm sign (by decide)
  have n8_8_0 : value (2,1) (2,1) = -value (2,1) (2,1) := negative _ _ _ _ perm sign (by decide)
  have n9_5_0 : value (1,0) (3,0) = -value (0,0) (3,0) := negative _ _ _ _ perm sign (by decide)
  have n10_10_0 : value (2,3) (3,0) = -value (2,3) (3,0) := negative _ _ _ _ perm sign (by decide)
  have n12_12_0 : value (2,3) (2,3) = -value (2,3) (2,3) := negative _ _ _ _ perm sign (by decide)
  have n13_13_1 : value (1,3) (2,3) = -value (1,3) (2,3) := negative _ _ _ _ other other_sign (by decide)
  have n14_11_0 : value (0,0) (2,3) = -value (1,0) (2,3) := negative _ _ _ _ perm sign (by decide)
  have n15_15_1 : value (1,3) (0,0) = -value (1,3) (0,0) := negative _ _ _ _ other other_sign (by decide)
  have n16_4_0 : value (0,0) (0,0) = -value (1,0) (1,0) := negative _ _ _ _ perm sign (by decide)
  have n18_18_1 : value (1,3) (2,1) = -value (1,3) (2,1) := negative _ _ _ _ other other_sign (by decide)
  have n19_19_1 : value (0,1) (1,3) = -value (0,1) (1,3) := negative _ _ _ _ other other_sign (by decide)
  have n21_20_1 : value (1,3) (3,3) = -value (1,3) (1,3) := negative _ _ _ _ other other_sign (by decide)
  have n22_22_0 : value (2,1) (3,3) = -value (2,1) (3,3) := negative _ _ _ _ perm sign (by decide)
  have n23_23_1 : value (1,3) (2,1) = -value (1,3) (2,1) := negative _ _ _ _ other other_sign (by decide)
  have n24_24_0 : value (2,1) (2,1) = -value (2,1) (2,1) := negative _ _ _ _ perm sign (by decide)
  exact base (by omega)

end MathPapers.Combinatorics.BKWElevenFivePair
