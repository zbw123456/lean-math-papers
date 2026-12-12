import MathPapers.Combinatorics.CGMNPartialEqual
import MathPapers.Combinatorics.CGMNPartialExample

/-! Replace every right vertex and a nonempty proper subset of the left
shore of K(t,t). For every t ≥ 3 the two total chromatic numbers equal
t+2. At t=4 this also closes the upper bound for the 50-vertex example. -/
namespace MathPapers.Combinatorics.CGMNPartialComplete
open Finset BKWCut BKWCompleteBipartite CGMNCompleteBase CGMNConnectivityCore
open BKWVertexGraph BKWSevenChoice CGMNReplacementBounds
variable {t : ℕ}

def kept (A : Finset (Fin t)) : Finset (Fin (t+t)) :=
  A.image (left t) ∪ univ.image (right t)

theorem right_mem (A : Finset (Fin t)) (j : Fin t) : right t j∈kept A :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ j))

theorem left_mem (A : Finset (Fin t)) (i : Fin t) : left t i∈kept A ↔ i∈A := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,hj,eq⟩ := mem_image.mp h
      exact left_inj.mp eq ▸ hj
    · obtain ⟨j,_,eq⟩ := mem_image.mp h
      exact (shores_distinct i j eq.symm).elim
  · exact fun h => mem_union_left _ (mem_image_of_mem _ h)

theorem independent (A : Finset (Fin t)) : CGMNExteriorStars.independent (base t) (kept A) := by
  intro e
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
  exact Or.inr ((second_edge i j).symm ▸ right_mem A j)

theorem connected (A : Finset (Fin t)) (some_left : A.Nonempty) :
    BKWVertexGraph.connected (base t) (kept A) := by
  obtain ⟨i,hi⟩ := some_left
  apply (connected_iff ..).2
  intro c along
  have root := (left_mem A i).2 hi
  have atRight (j : Fin t) : c (right t j)=c (left t i) :=
    (along _ root _ (right_mem A j) (cross_linked i j)).symm
  have all (v) : v∈kept A → c v=c (left t i) := by
    refine Fin.addCases ?_ ?_ v
    · intro k hk
      exact (along _ hk _ (right_mem A i) (cross_linked k i)).trans (atRight i)
    · exact fun j _ => atRight j
  exact fun v hv w hw => (all v hv).trans (all w hw).symm

theorem partial_square (ht : 3≤t) (A : Finset (Fin t)) (some_left : A.Nonempty)
    (unreplaced : A≠univ) (s : CGMNReplacement.Numbering (base t) t) :
    IsLeast {k | ordinaryColorable (CGMNPartialReplacement.graph (base t) s (kept A)) k} (t+2) ∧
    IsLeast {k | totalChoosable (CGMNPartialReplacement.graph (base t) s (kept A)) k} (t+2) := by
  have missing : ∃ i,i∉A := by
    by_contra! h
    exact unreplaced (eq_univ_of_forall h)
  obtain ⟨i,miss⟩ := missing
  let j : Fin t := ⟨0,by omega⟩
  let k : Fin t := ⟨1,by omega⟩
  have jk : right t j ≠ right t k := fun eq => by
    have := congrArg Fin.val (right_inj.mp eq)
    dsimp [j,k] at this
    omega
  exact CGMNPartialEqual.exact_thresholds (base t) s (kept A) (independent A) ht (connected A some_left)
    (fun h => miss ((left_mem A i).1 h)) (right_mem A j) (right_mem A k) jk (cross_linked i j) (cross_linked i k)

theorem fifty_vertices :
    IsLeast {k | ordinaryColorable (CGMNPartialReplacement.graph (base 4) (numbering 4) CGMNPartialExample.replaced) k} 6 ∧
    IsLeast {k | totalChoosable (CGMNPartialReplacement.graph (base 4) (numbering 4) CGMNPartialExample.replaced) k} 6 := by
  have rows : kept ({0,1,2} : Finset (Fin 4))=CGMNPartialExample.replaced := by decide
  rw [←rows]
  exact partial_square (by decide) _ (by decide) (by decide) _

end MathPapers.Combinatorics.CGMNPartialComplete
