import MathPapers.Combinatorics.CGMNReplacementDegrees
import MathPapers.Combinatorics.BKWSevenSurface

/-! A block with fewer than t deleted vertices in the entire graph has a
surviving terminal facing an entirely undamaged block. Simplicity ensures
different ports at this block face different blocks. -/
namespace MathPapers.Combinatorics.CGMNConnectivityPorts

open Finset BKWCut CGMNReplacement
variable {b m t : ℕ}

def damaged (D : Finset (Vertex b t)) : Finset (Fin b) := D.image Prod.fst

theorem clean_vertex {D : Finset (Vertex b t)} (v : Vertex b t) (clean : v.1 ∉ damaged D) :
    v ∉ D := fun h => clean (mem_image_of_mem _ h)

theorem mate_opposite (G : Multi b m) (s : Numbering G t) (p : Port b t) :
    (mate G s p).1 = BKWSevenState.opposite G p.1 (portEdge G s p) := by
  let e := portEdge G s p
  rcases port_cases G s p with h | h
  · have eq : p = firstPort G s e := h
    rw [eq,mate_first,port_first]
    simp [firstPort,secondPort,BKWSevenState.opposite]
  · have eq : p = secondPort G s e := h
    rw [eq,mate_second,port_second]
    simp [firstPort,secondPort,BKWSevenState.opposite,G.distinct]

theorem distinct_neighbours (G : Multi b m) (s : Numbering G t) (simple : BKWSevenSurface.simple G)
    (x : Fin b) : Function.Injective (fun j : Fin t => (mate G s (x,j)).1) := by
  intro i j eq
  simp only [mate_opposite] at eq
  exact (s x).injective (Subtype.ext (simple x (s x i).property (s x j).property eq))

theorem surviving_exit (G : Multi b m) (s : Numbering G t) (simple : BKWSevenSurface.simple G)
    (D : Finset (Vertex b t)) (small : D.card < t) (x : Fin b) :
    ∃ j : Fin t, term (x,j) ∉ D ∧ (mate G s (x,j)).1 ∉ damaged D := by
  classical
  by_contra! no
  have bad (j : Fin t) : ∃ w ∈ D, w = term (x,j) ∨ w.1 = (mate G s (x,j)).1 := by
    by_cases h : term (x,j) ∈ D
    · exact ⟨_,h,Or.inl rfl⟩
    obtain ⟨w,hw,eq⟩ := mem_image.mp (no j h)
    exact ⟨w,hw,Or.inr eq⟩
  choose w hw desc using bad
  have inj : Function.Injective w := by
    intro i j eq
    have fst := congrArg Prod.fst eq
    rcases desc i with ownI | nextI <;> rcases desc j with ownJ | nextJ
    · exact Sum.inr.inj (congrArg Prod.snd (ownI.symm.trans (eq.trans ownJ)))
    · exact False.elim (mate_cross G s (x,j) (nextJ.symm.trans (fst.symm.trans (congrArg Prod.fst ownI))))
    · exact False.elim (mate_cross G s (x,i) (nextI.symm.trans (fst.trans (congrArg Prod.fst ownJ))))
    · exact distinct_neighbours G s simple x (nextI.symm.trans (fst.trans nextJ))
  have bound := card_le_card_of_injOn (s := univ) (t := D) w (fun i _ => hw i) inj.injOn
  simp only [card_univ,Fintype.card_fin] at bound
  omega

theorem private_deletion {D : Finset (Vertex b t)} (small : D.card < t) (x : Fin b)
    (deleted : ∀ i : Fin (t-1), priv x i ∈ D) :
    D = univ.image (priv (t := t) x) := by
  have inj : Function.Injective (priv (t := t) x) := fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)
  apply Eq.symm (eq_of_subset_of_card_le ?_ ?_)
  · rintro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact deleted i
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    omega

end MathPapers.Combinatorics.CGMNConnectivityPorts
