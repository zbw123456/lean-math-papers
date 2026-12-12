import MathPapers.Combinatorics.BKWDetachSelect

namespace MathPapers.Combinatorics.BKWDetachProfile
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
open BKWDetachEdges
open BKWDetachSelect
open BKWFourDisjointProfile BKWFourTwoOverlap

theorem preserve (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (T : Nodes n) (side : T⊆shoreSet s true)
    (z) (sz : s z=true) (out : z∉T) (sat : (star G z).card=maxDegree G) :
    maxDegree (select G (edges (remainder G T)))=maxDegree G := by
  let A := edges (remainder G T)
  have sub : star G z⊆A := by
    intro e he
    have ne := bp (G.first.get e) (mem_univ _) (G.second.get e) (mem_univ _) ⟨e,.inl ⟨rfl,rfl⟩⟩
    refine (deleted G T e).mpr ?_
    rcases (mem_filter.mp he).2 with rfl|rfl
    · exact ⟨out,fun h => ne (sz.trans (mem_filter.mp (side h)).2.symm)⟩
    · exact ⟨fun h => ne ((mem_filter.mp (side h)).2.trans sz.symm),out⟩
  have eq : (star (select G A) z).card=maxDegree G := by
    rw [←card_map (f:=embed A),star_map,inter_eq_left.mpr sub,sat]
  exact le_antisymm (Finset.sup_le fun v _ => (shrink G A v).trans (degree_le_max G v))
    (eq ▸ degree_le_max (select G A) z)

theorem lost (G : Multi n m) (s : Fin n → Bool) (T : Nodes n)
    (eq : maxDegree (select G (edges (remainder G T)))=maxDegree G)
    (x) (hx : x∈shoreSet s false) (e) (hit : incident G x e) (rm : e∈strip G T) :
    x∈unsat (select G (edges (remainder G T))) s := by
  let A := edges (remainder G T)
  have missing : e∉A := fun h => ((mem_filter.mp rm).2).elim
    ((deleted G T e).mp h).1 ((deleted G T e).mp h).2
  have lt : (star (select G A) x).card<(star G x).card := by
    rw [←card_map (f:=embed A),star_map]
    exact card_lt_card ⟨inter_subset_left,fun sub =>
      missing (mem_inter.mp (sub (mem_filter.mpr ⟨mem_univ _,hit⟩))).2⟩
  refine mem_sdiff.mpr ⟨hx,fun h => ?_⟩
  have q := (mem_filter.mp h).2
  rw [eq] at q
  exact (lt.trans_le (degree_le_max G x)).ne q

theorem shrink_hard (G : Multi n m) (s : Fin n → Bool) (A : Nodes m)
    (eq : maxDegree (select G A)=maxDegree G) :
    hard (select G A) s⊆hard G s := by
  intro y hy
  obtain ⟨mem,large⟩ := mem_filter.mp hy
  rw [eq] at large
  exact mem_filter.mpr ⟨mem,large.trans (Nat.add_le_add (shrink G A y) (fewer G A y))⟩

end MathPapers.Combinatorics.BKWDetachProfile
