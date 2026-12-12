import MathPapers.Combinatorics.BKWMixedDoubleReduction

/-! Exact output size and the sharp threshold for keeping the two-copy host simple. -/
namespace MathPapers.Combinatorics.BKWMixedDoubleSize
open Finset BKWCut BKWNineRestriction BKWRegularize BKWMixedDeficit BKWMixedDouble
  BKWShannon BKWThresholdDrop BKWVertexGraph BKWCoreSets BKWRectangleSubgraphs
variable {n m D : ℕ}

theorem count (G : Multi n m) (reg : ∀ x, (star G x).card = D) : n*D = 2*m := by
  have full : (∑ x : Fin n, BKWSevenState.degree G univ x) = 2*m := by
    have eq := BKWSevenDensity.handshake G univ
    rw [sum_subset (subset_univ _) (fun x _ hx => ?_)] at eq
    · simpa using eq
    · simpa [BKWSevenState.support] using hx
  change (∑ x : Fin n, (star G x).card) = 2*m at full
  simpa [reg] using full

theorem rows (G : Multi n m) (cap : maxDegree G ≤ D) : m+m+size (slots G D) = n*D := by
  have h := count (graph G D) (BKWMixedDouble.regular G cap)
  rw [Nat.add_mul] at h
  omega

theorem thin (G : Multi n m) (hs : simple (graph G D)) (x) : D ≤ (star G x).card + 1 := by
  have one : (univ.filter fun i => x = source G D i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have eq := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    have same : Fin.natAdd (m+m) i = Fin.natAdd (m+m) j := by
      apply hs
      simp only [graph,row_get,BKWMixedDouble.labels,Fin.addCases_right,eq]
    exact (same_right i j).mp (by
      have := congrArg Fin.val same
      apply Fin.ext
      simp [right] at this ⊢
      omega)
  change weight (fun i => x = source G D i) ≤ 1 at one
  rw [BKWMixedDeficit.count,missing] at one
  omega

theorem iff_simple (G : Multi n m) (hs : simple G) :
    simple (graph G D) ↔ ∀ x, D ≤ (star G x).card + 1 :=
  ⟨thin G,BKWMixedDoubleSimple.simple_double G hs⟩

def isolated : Multi 1 0 :=
  ⟨Vector.ofFn Fin.elim0,Vector.ofFn Fin.elim0,fun e => Fin.elim0 e⟩

def square : Multi 4 4 := ⟨#v[0,1,2,3],#v[1,2,3,0],by decide⟩

example : size (slots isolated 0) = 0 := by decide
example : size (slots isolated 3) = 3 := by decide
example : ¬ simple (graph isolated 3) :=
  fun h => (by decide : ¬ 3 ≤ (star isolated 0).card + 1) (thin isolated h 0)
example : size (slots square 3) = 4 := by decide
example : simple (graph square 3) :=
  BKWMixedDoubleSimple.simple_double square (by unfold simple Function.Injective; decide) (by decide)

end MathPapers.Combinatorics.BKWMixedDoubleSize
