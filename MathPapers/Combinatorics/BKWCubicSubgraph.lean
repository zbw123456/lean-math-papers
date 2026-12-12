import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWRectangleSubgraphs
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Any simple endpoint table embeds in a host along an injective adjacency-preserving map. -/
namespace MathPapers.Combinatorics.BKWCubicSubgraph
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWRectangleSubgraphs BKWCubicPullback
variable {n m k t : ℕ}

theorem rows (G : Multi n m) (H : Multi k t) (v : Fin n ↪ Fin k) (hs : simple G)
    (links : ∀ x y, linked G x y → linked H (v x) (v y)) :
    ∃ r : Fin m ↪ Fin t, ∀ e, s(H.first.get (r e),H.second.get (r e)) = s(v (G.first.get e),v (G.second.get e)) := by
  classical
  have one (e : Fin m) : ∃ f, s(H.first.get f,H.second.get f) = s(v (G.first.get e),v (G.second.get e)) := by
    obtain ⟨f,w⟩ := links _ _ ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨f,Sym2.eq_iff.mpr w⟩
  choose r hr using one
  refine ⟨⟨r,fun e f eq => hs ?_⟩,hr⟩
  have same := (hr e).symm.trans ((congrArg (fun w => s(H.first.get w,H.second.get w)) eq).trans (hr f))
  rcases Sym2.eq_iff.mp same with ⟨a,b⟩ | ⟨a,b⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨v.injective a,v.injective b⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨v.injective a,v.injective b⟩)

theorem subgraph (G : Multi n m) (H : Multi k t) (v : Fin n ↪ Fin k) (hs : simple G)
    (links : ∀ x y, linked G x y → linked H (v x) (v y)) {a b : ℕ} (ok : mixedChoosable H a b) : mixedChoosable G a b := by
  classical
  intro V E hv he
  obtain ⟨r,ends⟩ := rows G H v hs links
  obtain ⟨S,sv,oldV⟩ := extend_lists v (fun x => (V.get x).toFinset) (fun _ => a) hv
  obtain ⟨T,te,oldE⟩ := extend_lists r (fun e => (E.get e).toFinset) (fun _ => b) he
  let VS := Vector.ofFn fun x => (S x).sort (·≤·)
  let ET := Vector.ofFn fun e => (T e).sort (·≤·)
  obtain ⟨⟨u,w⟩,legal⟩ := ok VS ET (fun x => by simpa [VS,BKWRegularize.row_get] using sv x)
    (fun e => by simpa [ET,BKWRegularize.row_get] using te e)
  have old := BKWCoreInduced.legal_on_items H VS ET u w legal
  have inc (x e) (h : incident G x e) : incident H (v x) (r e) := by
    have mem : v x ∈ s(v (G.first.get e),v (G.second.get e)) := Sym2.mem_iff.mpr (h.imp (congrArg v) (congrArg v))
    exact Sym2.mem_iff.mp ((ends e).symm ▸ mem)
  have touching (e f) (h : touch G e f) : touch H (r e) (r f) := by
    obtain first|second := h
    · have h' := inc _ _ (Or.inl rfl : incident G (G.first.get e) e)
      rcases h' with eq|eq
      · exact Or.inl (eq ▸ inc _ _ first)
      · exact Or.inr (eq ▸ inc _ _ first)
    · have h' := inc _ _ (Or.inr rfl : incident G (G.second.get e) e)
      rcases h' with eq|eq
      · exact Or.inl (eq ▸ inc _ _ second)
      · exact Or.inr (eq ▸ inc _ _ second)
  let c : Item n m → ℕ := Sum.elim (fun x => u.get (v x)) (fun e => w.get (r e))
  apply total_of_items G V E c
  · rintro (x|e)
    · have found : u.get (v x) ∈ S (v x) := by simpa [VS,BKWRegularize.row_get] using legal.1.1 (v x)
      exact List.mem_toFinset.mp (oldV x ▸ found)
    · have found : w.get (r e) ∈ T (r e) := by simpa [ET,BKWRegularize.row_get] using legal.2.1.1 (r e)
      exact List.mem_toFinset.mp (oldE e ▸ found)
  · rintro (x|e) (y|f) h
    · exact old.2 (.inl _) (.inl _) (links x y h)
    · exact old.2 (.inl _) (.inr _) (inc x f h)
    · exact old.2 (.inr _) (.inl _) (inc y e h)
    · exact old.2 (.inr _) (.inr _) ⟨fun eq => h.1 (r.injective eq),touching e f h.2⟩

end MathPapers.Combinatorics.BKWCubicSubgraph
