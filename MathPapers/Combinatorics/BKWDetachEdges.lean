import MathPapers.Combinatorics.BKWDetachPoints

namespace MathPapers.Combinatorics.BKWDetachEdges
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWSevenPaint BKWSevenState BKWSevenBatch BKWSevenBlock BKWBipartitePart
open BKWNineRestriction BKWCoreTransfer BKWCoreInduced BKWRectangleSubgraphs
open BKWSevenChoice BKWCrownEdgeRows BKWCrownEdgeFill
open BKWThreeBankVolume
open BKWDetachPoints

def strip (G : Multi n m) (T : Nodes n) := BKWSevenAlternator.rows G univ T

def remainder (G : Multi n m) (T : Nodes n) : Active n m := waiting T m \ tags (strip G T)

def demand (G : Multi n m) (T : Nodes n) (E : Input m ℕ) :=
  ∀ y∈T, ∀ e, incident G y e → ∀ x, incident G x e → x≠y →
    (star G x).card+1+((star G y).card-degree G (strip G T) x)≤(E.get e).toFinset.card

theorem intact (G : Multi n m) (T : Nodes n) : held G (remainder G T) := by
  intro e h k
  refine mem_sdiff.mpr ⟨line T e,?_⟩
  intro b
  have a := (point T _).mp (mem_sdiff.mp h).1
  have d := (point T _).mp (mem_sdiff.mp k).1
  exact ((mem_filter.mp ((mem_tags _ _).mp b)).2).elim a d

theorem cost (G : Multi n m) (T : Nodes n) (V : Input n ℕ) (E : Input m ℕ)
    (room : demand G T E) : enough G (lists V E) (waiting T m) (strip G T) := by
  intro e he
  have aux (y x : Fin n) (hy : y∈T) (xy : x≠y)
      (endp : (y=G.first.get e ∧ x=G.second.get e) ∨ (y=G.second.get e ∧ x=G.first.get e)) :
      max (degree G (strip G T) y) (degree G (strip G T) x) +
        (neighbors G (remainder G T) (.inr e)).card ≤ (E.get e).toFinset.card := by
    have iy : incident G y e := endp.imp And.left And.left
    have ix : incident G x e := endp.symm.imp And.right And.right
    have all : incidentRows G (edges (waiting T m)) y ⊆ strip G T := by
      rw [BKWDetachPoints.rows,← BKWSevenAlternator.full_rows G univ hy]
      exact filter_subset _ _
    have miss : Sum.inl y∉waiting T m := fun a => ((point T _).mp a) hy
    have bound := BKWSevenBlock.residual_count G (waiting T m) (strip G T)
      (eps:=1) (fun _ _ => rfl) endp miss all (by rw [BKWDetachPoints.rows]; exact subset_univ _)
    rw [BKWDetachPoints.rows] at bound
    have eq : degree G (strip G T) y = (star G y).card :=
      congrArg card (BKWSevenAlternator.full_rows G univ hy)
    have cap := room y hy e iy x ix xy
    change (neighbors G (remainder G T) (.inr e)).card + degree G (strip G T) x ≤ (star G x).card + 1 at bound
    omega
  rcases (mem_filter.mp he).2 with h|h
  · exact aux _ _ h (G.distinct e).symm (.inl ⟨rfl,rfl⟩)
  · rw [max_comm]
    exact aux _ _ h (G.distinct e) (.inr ⟨rfl,rfl⟩)

theorem extend_table (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ) (T : Nodes n)
    (easy : ∀ x∈T, (star G x).card+(nbr G univ x).card<(V.get x).toFinset.card)
    (room : demand G T E) (pos : ∀ e, 0<(E.get e).toFinset.card)
    (ok : ∃ t, totalLegal (select G (edges (remainder G T))) V (takeInput (edges (remainder G T)) E) t) :
    ∃ t, totalLegal G V E t := by
  obtain ⟨⟨v,c⟩,good⟩ := ok
  have start := BKWCrownEdgeRows.back G _ (intact G T) V E v c good
  have sep : separated G (mark (strip G T)) (Vector.ofFn s) := by
    intro e _
    simpa [Vector.get] using bp (G.first.get e) (mem_univ _) (G.second.get e) (mem_univ _)
      ⟨e,.inl ⟨rfl,rfl⟩⟩
  exact restore_all G V E T easy ⟨_,batch_correct G (lists V E) (waiting T m) (strip G T)
    _ _ start sep (cost G T V E room) pos⟩

end MathPapers.Combinatorics.BKWDetachEdges
