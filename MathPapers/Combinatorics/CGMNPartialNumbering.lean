import MathPapers.Combinatorics.CGMNPartialColorSearch
import MathPapers.Combinatorics.CGMNSubgraphColoring

/-! Replace the canonical Fintype numbering by caller-supplied finite
bijections. With executable numberings, the endpoint table and the
solver use only the displayed finite operations. -/
namespace MathPapers.Combinatorics.CGMNPartialNumbering
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open CGMNPartialReplacement CGMNSubgraphColoring
variable {b m t n d : ℕ} (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))
variable (v : Vertex R t ≃ Fin n) (k : Edge R m t ≃ Fin d)

def endpoints : Multi n d where
  first := Vector.ofFn fun e => v (start G s R (k.symm e))
  second := Vector.ofFn fun e => v (stop G s R (k.symm e))
  distinct := by
    intro e eq
    simp only [BKWRegularize.row_get,Equiv.apply_eq_iff_eq] at eq
    have ne := (graph G s R).distinct (Fintype.equivFin _ (k.symm e))
    rw [first_edge,second_edge,eq] at ne
    exact ne rfl

noncomputable def inclusion : Embedding (endpoints G s R v k) (graph G s R) where
  vertex := (v.symm.trans (Fintype.equivFin _)).toEmbedding
  edge := (k.symm.trans (Fintype.equivFin _)).toEmbedding
  first e := by
    change Fintype.equivFin _ (v.symm ((endpoints G s R v k).first.get e)) = _
    simp only [endpoints,BKWRegularize.row_get,Equiv.symm_apply_apply]
    exact (first_edge G s R (k.symm e)).symm
  second e := by
    change Fintype.equivFin _ (v.symm ((endpoints G s R v k).second.get e)) = _
    simp only [endpoints,BKWRegularize.row_get,Equiv.symm_apply_apply]
    exact (second_edge G s R (k.symm e)).symm

theorem numbered_upper (ht : 3≤t)
    (eligible : CGMNExteriorStars.independent G R ∨ ∃ χ,twoColor G univ χ) :
    BKWSevenChoice.totalChoosable (endpoints G s R v k) (t+2) := by
  apply choose_mono (inclusion G s R v k)
  exact eligible.elim (fun h => CGMNPartialListUpper.total G s R h ht) (fun h => CGMNPartialTransfer.bipartite_upper G s R h (by omega))

def paint {C : Type*} [DecidableEq C] (V : Input n C) (E : Input d C) :=
  BKWPaletteCost.solve (endpoints G s R v k) (t+2) (t+2) V E

theorem correct {C : Type*} [DecidableEq C] (ht : 3≤t)
    (eligible : CGMNExteriorStars.independent G R ∨ ∃ χ,twoColor G univ χ)
    (V : Input n C) (E : Input d C) (hv : ∀ i,t+2≤(V.get i).toFinset.card)
    (he : ∀ e,t+2≤(E.get e).toFinset.card) :
    ∃ z,(paint G s R v k V E).1=some z ∧ totalLegal (endpoints G s R v k) V E z := by
  apply CGMNPartialColorSearch.solve _ _ _ _ V E hv he
  exact numbered_upper G s R v k ht eligible

theorem input_bound {C : Type*} [DecidableEq C] (V : Input n C) (E : Input d C) :
    (paint G s R v k V E).2≤BKWPaletteCost.parameter (n+d) (t+2)+(BKWTrimRows.entries V+BKWTrimRows.entries E)*(t+5) :=
  CGMNPartialColorSearch.work _ _ V E

end MathPapers.Combinatorics.CGMNPartialNumbering
