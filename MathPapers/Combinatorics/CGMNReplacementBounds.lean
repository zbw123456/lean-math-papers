import MathPapers.Combinatorics.CGMNBlockTransfer
import MathPapers.Combinatorics.CGMNBlockUpper
import MathPapers.Combinatorics.CGMNOrdinaryBlocks

/-! Ordinary and uniform list upper bounds of Propositions 3 and 7 on the
actual endpoint representation of the replacement graph R_t(G). -/
namespace MathPapers.Combinatorics.CGMNReplacementBounds

open Finset BKWCut CGMNReplacement CGMNBlockTransfer BKWSevenChoice BKWTotalColoring
variable {b m t : ℕ} (G : Multi b m) (s : Numbering G t)

def ordinaryColorable {n m : ℕ} (J : Multi n m) (k : ℕ) :=
  ∃ z, totalLegal J (palette n k) (palette m k) z

theorem uniform_iff (k : ℕ) :
    ordinaryColorable (graph G s) k ↔ Nonempty (Colors G s (fun _ => range k) (fun _ => range k)) := by
  have v : vertexList (b := b) (t := t) (palette _ k) = fun _ => range k :=
    funext fun _ => palette_get _ _
  have e : edgeList (b := b) (m := m) (t := t) (palette _ k) = fun _ => range k :=
    funext fun _ => palette_get _ _
  constructor
  · rintro ⟨z,ok⟩
    simpa only [v,e] using from_totalLegal G s _ _ ok
  · intro h
    rw [← v,← e] at h
    obtain ⟨w⟩ := h
    exact CGMNBlockTransfer.to_totalLegal G s _ _ w

theorem proposition_3 (hb : 0 < b) (ht : 3 ≤ t) :
    IsLeast {k | ordinaryColorable (graph G s) k} (t+1) := by
  obtain ⟨w,adj,vertex,edge⟩ := CGMNOrdinaryBlocks.proposition_3_upper (by omega : 2 ≤ t)
    (mate G s) (mate_involution G s) (mate_cross G s)
  refine ⟨(uniform_iff G s _).mpr ?_,?_⟩
  · exact assemble G s _ _ w (fun _ => t) (fun _ => mem_range.mpr (Nat.lt_succ_self _))
      (fun _ => rfl) adj vertex edge
  · intro k h
    obtain ⟨z⟩ := (uniform_iff G s k).mp h
    exact CGMNOrdinaryBlocks.private_star_lower (by omega : 2 ≤ t)
      (localBlock G s _ _ z (⟨0,hb⟩ : Fin b))

theorem proposition_7 (ht : 3 ≤ t) : totalChoosable (graph G s) (t+2) := by
  intro V H hV hH
  let L := vertexList (b := b) (t := t) V
  let E := edgeList (b := b) (m := m) (t := t) H
  obtain ⟨c,w,cm,eq,adj,terminal,internal⟩ := CGMNBlockUpper.proposition_7 ht
    (mate G s) (mate_involution G s) (mate_cross G s)
    (fun x i => L (priv x i)) (fun x j => L (term (x,j))) (fun x i j => E (.inl (x,i,j)))
    (fun p => E (.inr (portEdge G s p))) (fun p => by simp only [mate_edge])
    (fun _ _ => hV _) (fun _ _ => hV _) (fun _ _ _ => hH _) (fun _ => hH _)
  obtain ⟨z⟩ := assemble G s L E w c cm eq adj terminal internal
  exact CGMNBlockTransfer.to_totalLegal G s V H z

theorem regular_replacement_bounds (hb : 0 < b) (ht : 3 ≤ t)
    (regular : ∀ i, (star G i).card = t) :
    IsLeast {k | ordinaryColorable (graph G (number G regular)) k} (t+1) ∧
    totalChoosable (graph G (number G regular)) (t+2) :=
  ⟨proposition_3 G _ hb ht,proposition_7 G _ ht⟩

end MathPapers.Combinatorics.CGMNReplacementBounds
