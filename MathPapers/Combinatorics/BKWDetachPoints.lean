import MathPapers.Combinatorics.BKWThreeFull
import MathPapers.Combinatorics.BKWCrownEdgeFill
import MathPapers.Combinatorics.BKWSevenBlock

namespace MathPapers.Combinatorics.BKWDetachPoints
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

def waiting (T : Nodes n) (m : ℕ) : Active n m := univ \ T.image Sum.inl

theorem point (T : Nodes n) (x) : (Sum.inl x : Item n m)∈waiting T m ↔ x∉T := by
  simp [waiting]

theorem line (T : Nodes n) (e : Fin m) : Sum.inr e∈waiting T m := by
  simp [waiting]

theorem rows (T : Nodes n) : edges (waiting T m)=univ := by
  ext e
  simp [edges,line]

theorem count (G : Multi n m) (S : Active n m) (x) :
    (neighbors G S (.inl x)).card≤(star G x).card+(nbr G univ x).card := by
  have sub : neighbors G S (.inl x)⊆(star G x).image Sum.inr ∪ (nbr G univ x).image Sum.inl := by
    rintro (y|e) h
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

theorem restore_all (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (T : Nodes n) (easy : ∀ x∈T, (star G x).card+(nbr G univ x).card<(V.get x).toFinset.card)
    (ok : ∃ w, valid G (lists V E) (waiting T m) w) : ∃ t, totalLegal G V E t := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨w,good⟩ := ok
    simp [waiting] at good
    obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result G V E w good
    exact ⟨(a,b),legal⟩
  | @insert x T hx ih =>
    refine ih (fun y hy => easy y (mem_insert_of_mem hy)) ?_
    have eq : waiting (insert x T) m=(waiting T m).erase (.inl x) := by
      ext i
      cases i <;> simp [point,line,and_comm]
    rw [eq] at ok
    exact restore G (lists V E) _ (point T x |>.mpr hx)
      ((count G _ x).trans_lt (easy x (mem_insert_self ..))) ok

end MathPapers.Combinatorics.BKWDetachPoints
