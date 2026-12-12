import MathPapers.Combinatorics.BKWCrownHost
import MathPapers.Combinatorics.BKWCubicSplit

/-! A five-edge path with arbitrary edge orientations fits the host.
The split cubic host shows why the complement condition is separate. -/
namespace MathPapers.Combinatorics.BKWCrownHostExamples

open Finset BKWCut BKWBalancedOrder BKWVertexGraph BKWCrownHostEmbedding
  BKWRectangleSubgraphs BKWSectionSevenQuestions BKWShannon BKWSevenChoice
  BKWCrownHostRegular BKWCrownHost

def path : Multi 6 5 :=
  ⟨#v[0,5,1,3,2],#v[4,0,3,2,4],by decide⟩

def side (x : Fin 6) : Bool := decide (3 ≤ x.val)

theorem path_simple : simple path := by
  change ∀ x y, s(path.first.get x,path.second.get x) =
    s(path.first.get y,path.second.get y) → x=y
  decide

def pair : Side side false ≃ Side side true where
  toFun x := ⟨x.val+3,(show ∀ x : Side side false, x.val+3 ∈ shoreSet side true by decide) x⟩
  invFun x := ⟨x.val+3,(show ∀ x : Side side true, x.val+3 ∈ shoreSet side false by decide) x⟩
  left_inv x := Subtype.ext ((show ∀ i : Fin 6, i+3+3=i by decide) x.val)
  right_inv x := Subtype.ext ((show ∀ i : Fin 6, i+3+3=i by decide) x.val)

theorem path_matching : MissingMatching path side :=
  ⟨pair,by decide⟩

theorem path_nonregular : ¬ Regular path 2 := by
  intro h
  exact (by decide : (star path 1).card ≠ 2) (h 1)

theorem path_exact : IsLeast {k | totalChoosable path k} 3 :=
  exact_matching path path_simple side (by unfold twoColor; decide) (d := 2) (by decide)
    path_matching (by decide) (Or.inr (Or.inl (by decide)))

def splitSide (x : Fin 8) : Bool := decide (4 ≤ x.val)

theorem split_bipartite : twoColor BKWCubicSplit.graph univ splitSide := by unfold twoColor; decide

theorem split_degree : maxDegree BKWCubicSplit.graph = 3 := by decide

theorem no_matching : ¬ MissingMatching BKWCubicSplit.graph splitSide := by
  rintro ⟨σ,miss⟩
  let a : Side splitSide false := ⟨0,by decide⟩
  let b : Side splitSide false := ⟨1,by decide⟩
  have ha : ∀ y : Side splitSide true, ¬ linked BKWCubicSplit.graph 0 y.val → y.val=7 := by decide
  have hb : ∀ y : Side splitSide true, ¬ linked BKWCubicSplit.graph 1 y.val → y.val=7 := by decide
  have eq := σ.injective (Subtype.ext ((ha _ (miss a)).trans (hb _ (miss b)).symm))
  exact (by decide : (0 : Fin 8) ≠ 1) (congrArg Subtype.val eq)

theorem small_regular {n m d : ℕ} (G : Multi n m) (hs : simple G) (bp : ∃ s, twoColor G univ s)
    (reg : Regular G d) (size : n=2*(d+1)) (h : d≤7) :
    IsLeast {k | totalChoosable G k} (budget d) := by
  have covered : ∀ i : Fin 8, i.val ≤ 1 ∨ i.val.Prime ∨ (i.val+1).Prime := by decide
  exact exact_regular G hs bp reg size (covered ⟨d,by omega⟩)

end MathPapers.Combinatorics.BKWCrownHostExamples
