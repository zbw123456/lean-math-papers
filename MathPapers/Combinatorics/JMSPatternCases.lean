import MathPapers.Combinatorics.JMSRingRows
import MathPapers.Combinatorics.JMSSmallLists
import MathPapers.Combinatorics.JMSThickLists

/-! Patterns of coincident outer endpoints for a shortest cycle. -/
namespace MathPapers.Combinatorics.JMSPatternCases
open JMSRingShortest JMSRingFrame BKWCut
variable {k n m : ℕ}

def Possible (z : Circ k → Fin n) :=
  ∀ i j, i ≠ j → z i = z j → k = 0 ∨ (k = 1 ∧ (j-i).val = 2)

def Same {α : Type*} (a b i j : α) := (i=a ∧ j=b) ∨ (i=b ∧ j=a)

def Single (z : Circ k → Fin n) :=
  ∃ a b, a ≠ b ∧ z a = z b ∧ ∀ i j, i ≠ j → z i = z j → Same a b i j

theorem possible {G : Multi n m} (F : Frame G k) : Possible F.z := by
  intro i j ne eq
  have b := BKWVertexGraph.swap G (show BKWVertexGraph.linked G (F.v j) (F.z j) from ⟨_,F.spoke j⟩)
  rw [←eq] at b
  exact JMSRingOutside.common G F.best (F.outside i) ne
    (BKWVertexGraph.swap G ⟨_,F.spoke i⟩) b

set_option maxHeartbeats 900000 in
theorem tri_pairs : ∀ a b i j x : Circ 0, a ≠ b → i ≠ j → ¬ Same a b i j →
    (x=a ∨ x=b ∨ x=i ∨ x=j) ∧ (i=a ∨ i=b ∨ j=a ∨ j=b) := by
  unfold Same
  decide

set_option maxHeartbeats 1900000 in
theorem quad_pairs : ∀ a b i j x : Circ 1, (b-a).val = 2 → (j-i).val = 2 →
    ¬ Same a b i j → x=a ∨ x=b ∨ x=i ∨ x=j := by
  unfold Same
  decide

theorem two_pairs {z : Circ k → Fin n} (dup : ¬ Function.Injective z) (many : ¬ Single z) :
    ∃ a b i j, a ≠ b ∧ z a = z b ∧ i ≠ j ∧ z i = z j ∧ ¬ Same a b i j := by
  unfold Function.Injective at dup
  push_neg at dup
  obtain ⟨a,b,eq,ne⟩ := dup
  have h : ¬ ∀ i j, i ≠ j → z i = z j → Same a b i j := fun h => many ⟨a,b,ne,eq,h⟩
  push_neg at h
  obtain ⟨i,j,ne',eq',rest⟩ := h
  exact ⟨a,b,i,j,ne,eq,ne',eq',rest⟩

theorem many_tri {z : Circ 0 → Fin n} (dup : ¬ Function.Injective z) (many : ¬ Single z) :
    ∀ x y, z x = z y := by
  obtain ⟨a,b,i,j,ab,e,ij,f,d⟩ := two_pairs dup many
  have g : z i = z a := by
    rcases (tri_pairs a b i j a ab ij d).2 with rfl|rfl|rfl|rfl <;> simp_all
  have all (x) : z x = z a := by
    rcases (tri_pairs a b i j x ab ij d).1 with rfl|rfl|rfl|rfl <;> simp_all
  exact fun x y => (all x).trans (all y).symm

theorem many_quad {z : Circ 1 → Fin n} (ok : Possible z)
    (dup : ¬ Function.Injective z) (many : ¬ Single z) : ∀ x, ∃ y, x ≠ y ∧ z x = z y := by
  obtain ⟨a,b,i,j,ab,e,ij,f,d⟩ := two_pairs dup many
  intro x
  rcases quad_pairs a b i j x ((ok a b ab e).resolve_left (by decide)).2
    ((ok i j ij f).resolve_left (by decide)).2 d with rfl|rfl|rfl|rfl
  · exact ⟨b,ab,e⟩
  · exact ⟨a,ab.symm,e.symm⟩
  · exact ⟨j,ij,f⟩
  · exact ⟨i,ij.symm,f.symm⟩

end MathPapers.Combinatorics.JMSPatternCases
