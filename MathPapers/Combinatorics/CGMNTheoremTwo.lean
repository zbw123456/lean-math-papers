import MathPapers.Combinatorics.CGMNBadAssignment
import MathPapers.Combinatorics.CGMNReplacementBounds
import MathPapers.Combinatorics.CGMNReplacementSimple
import MathPapers.Combinatorics.CGMNSubdivisionDirac
import MathPapers.Combinatorics.BKWEightConfigurations

/-! CGMN, Proposition 6 (pp. 4–5), Theorem 2 (p. 2), and the extension
to loopless regular multigraphs containing a subdivision of K₄ (p. 10).
Simplicity of the base identifies distinct neighbours with incident edges.
A positive number of base vertices excludes vacuous regularity. -/
namespace MathPapers.Combinatorics.CGMNTheoremTwo

open Finset BKWCut BKWVertexGraph BKWSevenChoice BKWTotalColoring BKWVariableLists
open CGMNReplacement CGMNReplacementBounds CGMNSubdivision
variable {b m t : ℕ}

def underlying (G : Multi b m) : SimpleGraph (Fin b) where
  Adj := linked G
  symm _ _ := BKWVertexGraph.swap G
  loopless := no_self G

instance (G : Multi b m) : DecidableRel (underlying G).Adj := fun x y =>
  inferInstanceAs (Decidable (linked G x y))

theorem underlying_degree (G : Multi b m) (simple : BKWSevenSurface.simple G) (x : Fin b) :
    (underlying G).degree x = (star G x).card := by
  have eq : (underlying G).neighborFinset x = nbr G univ x := by
    ext y
    simp [nbr,underlying]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq]
  exact BKWEightConfigurations.neighbor_count simple x

theorem numbered_degree (G : Multi b m) (s : Numbering G t) (x : Fin b) : (star G x).card = t := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr (s x)).symm

theorem base_subdivision (G : Multi b m) (s : Numbering G t) (hb : 0 < b) (ht : 3 ≤ t)
    (simple : BKWSevenSurface.simple G) : Nonempty (Model (underlying G)) := by
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  apply CGMNSubdivisionDirac.dirac_subdivision
  intro x
  rwa [underlying_degree G simple x,numbered_degree G s x]

theorem proposition_6_bad_lists (G : Multi b m) (s : Numbering G t)
    (hb : 0 < b) (ht : 3 ≤ t) (simple : BKWSevenSurface.simple G) :
    ∃ (V : Input (Fintype.card (Vertex b t)) ℕ) (E : Input (Fintype.card (Edge b m t)) ℕ),
      (∀ v, (V.get v).toFinset.card = t+1) ∧ (∀ e, (E.get e).toFinset.card = t+1) ∧
      ¬∃ w, totalLegal (graph G s) V E w := by
  obtain ⟨M⟩ := base_subdivision G s hb ht simple
  exact CGMNBadAssignment.bad_lists G s M ht id

theorem proposition_6 (G : Multi b m) (s : Numbering G t) (hb : 0 < b) (ht : 3 ≤ t)
    (simple : BKWSevenSurface.simple G) {k : ℕ} (colorable : totalChoosable (graph G s) k) :
    t+2 ≤ k := by
  obtain ⟨V,E,hv,he,bad⟩ := proposition_6_bad_lists G s hb ht simple
  by_contra! small
  exact bad (colorable V E (fun v => (hv v).ge.trans' (by omega)) (fun e => (he e).ge.trans' (by omega)))

/-- The paper's two numbers for arbitrary incidence numbering of a nonempty
regular simple base graph. -/
theorem theorem_2_numbered (G : Multi b m) (s : Numbering G t) (hb : 0 < b) (ht : 3 ≤ t)
    (simple : BKWSevenSurface.simple G) :
    IsLeast {k | ordinaryColorable (graph G s) k} (t+1) ∧
    IsLeast {k | totalChoosable (graph G s) k} (t+2) :=
  ⟨proposition_3 G s hb ht,proposition_7 G s ht,fun _ => proposition_6 G s hb ht simple⟩

theorem theorem_2 (G : Multi b m) (hb : 0 < b) (ht : 3 ≤ t) (simple : BKWSevenSurface.simple G)
    (regular : ∀ x, (star G x).card = t) :
    IsLeast {k | ordinaryColorable (graph G (number G regular)) k} (t+1) ∧
    IsLeast {k | totalChoosable (graph G (number G regular)) k} (t+2) :=
  theorem_2_numbered G (number G regular) hb ht simple

theorem multigraph_extension (G : Multi b m) (s : Numbering G t)
    (ht : 3 ≤ t) (M : Model (underlying G)) :
    IsLeast {k | ordinaryColorable (graph G s) k} (t+1) ∧
    IsLeast {k | totalChoosable (graph G s) k} (t+2) := by
  obtain ⟨V,E,hv,he,bad⟩ := CGMNBadAssignment.bad_lists G s M ht id
  have hb : 0 < b := (M.branch 0).isLt.trans_le' (Nat.zero_le _)
  refine ⟨proposition_3 G s hb ht,proposition_7 G s ht,?_⟩
  intro k colorable
  by_contra! small
  exact bad (colorable V E (fun v => (hv v).ge.trans' (by omega)) (fun e => (he e).ge.trans' (by omega)))

end MathPapers.Combinatorics.CGMNTheoremTwo
