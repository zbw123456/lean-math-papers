import MathPapers.Combinatorics.CGMNPartialOrdinary
import MathPapers.Combinatorics.CGMNPartialDegrees
import MathPapers.Combinatorics.CGMNCompleteBase

/-! A concrete instance of both remarks: replace all but one vertex of
the left shore of K₄,₄, and all four vertices of the right shore. -/
namespace MathPapers.Combinatorics.CGMNPartialExample

open Finset BKWVertexGraph BKWSevenChoice CGMNSubdivision CGMNCompleteBase
open CGMNPartialTrace CGMNPartialReplacement CGMNConnectivityCore

def replaced : Finset (Fin 8) := univ.erase 3

theorem replacement_size : Fintype.card (Vertex replaced 4) = 50 ∧ Fintype.card (Edge replaced 16 4) = 100 := by
  rw [CGMNPartialDegrees.vertex_count,CGMNPartialDegrees.edge_count]
  decide

theorem contains_model (x : Fin 8) (on : OnModel (complete_model 4 (by decide)) x) :
    x ∈ replaced := by
  obtain ⟨p,hp⟩ := on
  have off : ∀ q : Pair, (3 : Fin 8) ∉ nodes (complete_model 4 (by decide)) q := by decide
  exact mem_erase.mpr ⟨fun eq => off p (eq ▸ hp),mem_univ _⟩

theorem replaced_connected : connected (base 4) replaced := by
  apply (connected_iff ..).2
  intro c along
  have bridge := along 0 (by decide) 4 (by decide) (by decide)
  have joined (u : Fin 8) (hu : u ∈ replaced) : c u = c 0 := by
    have links : ∀ a : Fin 8, a ∈ replaced → a=0 ∨ linked (base 4) a 0 ∨ linked (base 4) a 4 := by decide
    rcases links u hu with rfl | h | h
    · rfl
    · exact along _ hu _ (by decide) h
    · exact (along _ hu _ (by decide) h).trans bridge.symm
  exact fun u hu v hv => (joined u hu).trans (joined v hv).symm

theorem partial_k44 :
    (∀ v, (BKWCut.star (graph (base 4) (numbering 4) replaced) v).card = 4) ∧
    (∀ k, totalChoosable (graph (base 4) (numbering 4) replaced) k → 6 ≤ k) ∧
    ¬ CGMNReplacementBounds.ordinaryColorable (graph (base 4) (numbering 4) replaced) 5 := by
  refine ⟨CGMNPartialDegrees.partial_regular replaced _ _ (by decide),fun k h => ?_,?_⟩
  · exact CGMNPartialLower.list_lower _ _ _ (complete_model 4 (by decide)) (by decide) contains_model h
  · exact CGMNPartialOrdinary.no_ordinary _ _ _ (by decide) replaced_connected
      (v := 3) (x := 4) (y := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end MathPapers.Combinatorics.CGMNPartialExample
