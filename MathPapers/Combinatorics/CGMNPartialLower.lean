import MathPapers.Combinatorics.CGMNPartialColors
import MathPapers.Combinatorics.CGMNPartialTrace
import MathPapers.Combinatorics.CGMNTheoremTwo

/-! CGMN, Section 5, p. 9. The palette obstruction is supported on just the
chosen subdivision, even if other base vertices have not been replaced. -/
namespace MathPapers.Combinatorics.CGMNPartialLower

open Finset BKWCut BKWTotalColoring BKWVariableLists BKWSevenChoice BKWVertexGraph
open CGMNPartialReplacement CGMNPartialColors CGMNPartialTrace CGMNBadAssignment CGMNSubdivision
variable {b m t : ℕ} (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

theorem row_for_step {x y : Fin b} (h : linked G x y) :
    ∃ e, s(G.first.get e,G.second.get e) = s(x,y) ∧ incident G x e ∧ incident G y e := by
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · exact ⟨e,rfl,Or.inl rfl,Or.inr rfl⟩
  · exact ⟨e,Sym2.eq_swap,Or.inr rfl,Or.inl rfl⟩

def on_subdivision (M : Model (CGMNTheoremTwo.underlying G))
    (inside : ∀ x, OnModel M x → x ∈ R) (T : Rows G s R (blockP t M) (edgeP t G M)) : Trace t M := by
  refine ⟨fun x hx => T.blocks ⟨x,inside x hx⟩,?_⟩
  intro p x y pre suf eq
  have data := mem_edgeSet_of_split M p pre suf x y eq
  have adj := mem_steps_adj (nodes M p) (M.chain p) x y (List.mem_toFinset.mp data)
  obtain ⟨e,orient,xe,ye⟩ := row_for_step G adj
  have palette := edge_on t G M p e (orient ▸ data)
  have xon := on_left eq
  have yon := on_right eq
  obtain ⟨i,hi⟩ := fits_edge G s R T x (inside x xon) e xe
  obtain ⟨j,hj⟩ := fits_edge G s R T y (inside y yon) e ye
  exact ⟨T.connect e,palette ▸ T.listed e,⟨xon,i,hi⟩,⟨yon,j,hj⟩⟩

theorem bad_lists (M : Model (CGMNTheoremTwo.underlying G)) (ht : 3 ≤ t)
    (inside : ∀ x, OnModel M x → x ∈ R) :
    ∃ (V : Input (Fintype.card (Vertex R t)) ℕ) (E : Input (Fintype.card (Edge R m t)) ℕ),
      (∀ v, (V.get v).toFinset.card = t+1) ∧ (∀ e, (E.get e).toFinset.card = t+1) ∧
      ¬∃ w, totalLegal (graph G s R) V E w := by
  let P := blockP t M
  let Q := edgeP t G M
  let V := lists (fun x : Vertex R t => P (owner x))
  let E := lists (edgePalette (t := t) R P Q)
  refine ⟨V,E,?_,?_,?_⟩
  · intro j
    obtain ⟨x,rfl⟩ := (Fintype.equivFin (Vertex R t)).surjective j
    rw [show (V.get _).toFinset = P (owner x) from lists_get _ _]
    exact block_size t M _
  · intro j
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge R m t)).surjective j
    rw [show (E.get _).toFinset = edgePalette R P Q e from lists_get _ _]
    rcases e with ⟨x,i,j⟩ | k
    · exact block_size t M x
    · exact edge_size t G M k
  · rintro ⟨w,ok⟩
    obtain ⟨T⟩ := read G s R P Q V E (lists_get _) (lists_get _) ok
    exact impossible ht (on_subdivision G s R M inside T)

theorem list_lower (M : Model (CGMNTheoremTwo.underlying G)) (ht : 3 ≤ t)
    (inside : ∀ x, OnModel M x → x ∈ R) {k : ℕ} (h : totalChoosable (graph G s R) k) : t+2 ≤ k := by
  obtain ⟨V,E,hv,he,bad⟩ := bad_lists G s R M ht inside
  by_contra! small
  exact bad (h V E (fun v => (hv v).ge.trans' (by omega)) (fun e => (he e).ge.trans' (by omega)))

noncomputable def modelVertices (M : Model (CGMNTheoremTwo.underlying G)) : Finset (Fin b) := by
  classical exact univ.filter (OnModel M)

@[simp] theorem mem_modelVertices (M : Model (CGMNTheoremTwo.underlying G)) (x : Fin b) :
    x ∈ modelVertices G M ↔ OnModel M x := by classical simp [modelVertices]

theorem subdivision_only (M : Model (CGMNTheoremTwo.underlying G)) (ht : 3 ≤ t) {k : ℕ}
    (h : totalChoosable (graph G s (modelVertices G M)) k) : t+2 ≤ k :=
  list_lower G s _ M ht (fun x => (mem_modelVertices G M x).mpr) h

end MathPapers.Combinatorics.CGMNPartialLower
