import MathPapers.Combinatorics.CGMNBadAssignment
import MathPapers.Combinatorics.CGMNBipartiteReplacement
import MathPapers.Combinatorics.CGMNReplacementBounds
import MathPapers.Combinatorics.CGMNReplacementDegrees
import MathPapers.Combinatorics.BKWCompleteBipartite

/-! Explicit bipartite instances of CGMN Theorem 2 (arXiv:2611.37707v1,
pp. 2–3). In K₃,₃ take two branch vertices on each shore. The four
cross-shore paths are single edges. Each same-shore pair is joined
through the unused vertex on the other shore. -/
namespace MathPapers.Combinatorics.CGMNCompleteBase

open Finset CGMNSubdivision BKWVertexGraph BKWSevenChoice BKWTotalColoring BKWVariableLists
open BKWCompleteBipartite (left right cross_linked left_inj right_inj shores_distinct)

abbrev ThreeThree := completeBipartiteGraph (Fin 3) (Fin 3)

def branches : Fin 4 ↪ (Fin 3 ⊕ Fin 3) where
  toFun := (#v[.inl 0,.inl 1,.inr 0,.inr 1] : Vector (Fin 3 ⊕ Fin 3) 4).get
  inj' := by decide

def internal (p : Pair) : List (Fin 3 ⊕ Fin 3) :=
  if p.val = (0,1) then [.inr 2] else if p.val = (2,3) then [.inl 2] else []

def six_vertex_model : Model ThreeThree where
  branch := branches
  inside := internal
  chain := by
    letI : DecidableRel ThreeThree.Adj := fun x y =>
      inferInstanceAs (Decidable ((x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)))
    decide
  nodup := by decide
  avoids := by
    intro p i
    have miss : ∀ j, branches j ≠ .inl 2 ∧ branches j ≠ .inr 2 := by decide
    unfold internal
    split_ifs <;> simp [(miss i).1,(miss i).2]
  disjoint := by
    intro p q ne
    have different : p.val ≠ q.val := fun h => ne (Subtype.ext h)
    unfold internal
    split_ifs <;> simp_all

def includeVertex (t : ℕ) (ht : 3 ≤ t) : (Fin 3 ⊕ Fin 3) ↪ Fin (t+t) where
  toFun := Sum.elim (fun i => left t (Fin.castLE ht i)) (fun i => right t (Fin.castLE ht i))
  inj' := by
    rintro (a|a) (b|b) eq
    · have h : Fin.castLE ht a = Fin.castLE ht b := left_inj.mp eq
      exact congrArg Sum.inl (Fin.ext (congrArg (fun z : Fin t => z.val) h))
    · exact False.elim (shores_distinct _ _ eq)
    · exact False.elim (shores_distinct _ _ eq.symm)
    · have h : Fin.castLE ht a = Fin.castLE ht b := right_inj.mp eq
      exact congrArg Sum.inr (Fin.ext (congrArg (fun z : Fin t => z.val) h))

abbrev base (t : ℕ) := BKWCompleteBipartite.graph t t

def underlying (t : ℕ) : SimpleGraph (Fin (t+t)) where
  Adj := linked (base t)
  symm _ _ := swap _
  loopless := no_self _

theorem include_adj (t : ℕ) (ht : 3 ≤ t) (x y) (h : ThreeThree.Adj x y) :
    (underlying t).Adj (includeVertex t ht x) (includeVertex t ht y) := by
  cases x <;> cases y <;> simp only [ThreeThree,completeBipartiteGraph_adj] at h
  · simp at h
  · exact cross_linked _ _
  · exact swap _ (cross_linked _ _)
  · simp at h

def complete_model (t : ℕ) (ht : 3 ≤ t) : Model (underlying t) where
  branch := branches.trans (includeVertex t ht)
  inside p := (internal p).map (includeVertex t ht)
  chain p := by
    have h := List.chain'_map_of_chain' (includeVertex t ht) (include_adj t ht) (six_vertex_model.chain p)
    simpa only [six_vertex_model,List.map_cons,List.map_append,List.map_nil] using h
  nodup p := (six_vertex_model.nodup p).map (includeVertex t ht).injective
  avoids p i h := by
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    exact six_vertex_model.avoids p i ((includeVertex t ht).injective eq ▸ hx)
  disjoint p q neq := (six_vertex_model.disjoint p q neq).map (includeVertex t ht).injective

noncomputable abbrev numbering (t : ℕ) := CGMNReplacement.number (base t) BKWCompleteBipartite.degree

noncomputable abbrev replacement (t : ℕ) := CGMNReplacement.graph (base t) (numbering t)

theorem bipartite (t : ℕ) : ∃ χ, twoColor (replacement t) univ χ :=
  (CGMNBipartiteReplacement.bipartite_iff_all (base t) (numbering t)).2 (BKWCompleteBipartite.bipartite t t)

theorem regular (t : ℕ) (ht : 0 < t) (v) : (BKWCut.star (replacement t) v).card = t :=
  CGMNReplacementDegrees.replacement_regular (base t) (numbering t) ht v

theorem bad_lists (t : ℕ) (ht : 3 ≤ t) :
    ∃ (V : Input (Fintype.card (CGMNReplacement.Vertex (t+t) t)) ℕ)
      (E : Input (Fintype.card (CGMNReplacement.Edge (t+t) (t*t) t)) ℕ),
      (∀ v, (V.get v).toFinset.card = t+1) ∧ (∀ e, (E.get e).toFinset.card = t+1) ∧
      ¬∃ w, totalLegal (replacement t) V E w :=
  CGMNBadAssignment.bad_lists (base t) (numbering t) (complete_model t ht) ht id

theorem bipartite_gap (t : ℕ) (ht : 3 ≤ t) :
    (∃ χ, twoColor (replacement t) univ χ) ∧
    IsLeast {k | CGMNReplacementBounds.ordinaryColorable (replacement t) k} (t+1) ∧
    IsLeast {k | totalChoosable (replacement t) k} (t+2) := by
  obtain ⟨V,E,hv,he,bad⟩ := bad_lists t ht
  refine ⟨bipartite t,CGMNReplacementBounds.proposition_3 _ _ (by omega) ht,
    CGMNReplacementBounds.proposition_7 _ _ ht,?_⟩
  intro k hk
  by_contra! small
  exact bad (hk V E (fun v => (hv v).ge.trans' (by omega)) (fun e => (he e).ge.trans' (by omega)))

example : (internal ⟨(0,1),by decide⟩).length = 1 ∧
    (internal ⟨(0,3),by decide⟩).length = 0 ∧ (internal ⟨(2,3),by decide⟩).length = 1 := by decide

example : Fintype.card (CGMNReplacement.Vertex (3+3) 3) = 30 ∧
    Fintype.card (CGMNReplacement.Edge (3+3) (3*3) 3) = 45 :=
  ⟨CGMNReplacementDegrees.vertex_count 6 3,CGMNReplacementDegrees.edge_count 6 9 3⟩

example : IsLeast {k | totalChoosable (replacement 3) k} 5 := (bipartite_gap 3 (by decide)).2.2

end MathPapers.Combinatorics.CGMNCompleteBase
