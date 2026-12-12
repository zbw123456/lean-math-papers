import MathPapers.Combinatorics.JMSPatternBudget

/-! Local list colouring for every possible spoke coincidence pattern. -/
namespace MathPapers.Combinatorics.JMSPatternColor
open JMSRingShortest JMSRingFrame JMSPatternCases JMSPatternBudget JMSCyclePolynomial BKWCut
variable {k n m : ℕ} {C : Type*}

theorem tri (z : Circ 0 → Fin n) (V E H : Circ 0 → Finset C)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card) (h : Budget z H)
    (dup : ¬ Function.Injective z) (many : ¬ Single z) : Solution z V E H := by
  obtain ⟨f,mem,ok,a,b,c⟩ := JMSSmallLists.triangle V E H v e (four h (many_tri dup many))
  refine ⟨f,mem,ok,fun i j ne _ => ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact a | exact a.symm | exact b | exact b.symm | exact c | exact c.symm

theorem opposite : ∀ i j : Circ 1, (j-i).val = 2 → Same 0 2 i j ∨ Same 1 3 i j := by
  unfold Same
  decide

theorem quad (z : Circ 1 → Fin n) (V E H : Circ 1 → Finset C)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card) (h : Budget z H)
    (rule : Possible z) (dup : ¬ Function.Injective z) (many : ¬ Single z) : Solution z V E H := by
  have room (i) : 3 ≤ (H i).card := by
    obtain ⟨j,ne,eq⟩ := many_quad rule dup many i
    exact three h ne eq
  obtain ⟨f,mem,ok,a,b⟩ := JMSSmallLists.square V E H v e room
  refine ⟨f,mem,ok,fun i j ne eq => ?_⟩
  rcases opposite i j ((rule i j ne eq).resolve_left (by decide)).2 with
    (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact a
  · exact a.symm
  · exact b
  · exact b.symm

theorem color (z : Circ k → Fin n) (V E H : Circ k → Finset C)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card) (h : Budget z H)
    (rule : Possible z) : Solution z V E H := by
  by_cases dup : Function.Injective z
  · exact plain v e h dup
  by_cases many : Single z
  · exact single v e h many
  obtain ⟨a,b,_,_,ab,eq,_⟩ := two_pairs dup many
  rcases rule a b ab eq with rfl|⟨rfl,_⟩
  · exact tri z V E H v e h dup many
  · exact quad z V E H v e h rule dup many

theorem frame_color {G : Multi n m} (F : Frame G k) (V E H : Circ k → Finset C)
    (v : ∀ i, 4 ≤ (V i).card) (e : ∀ i, 5 ≤ (E i).card) (h : Budget F.z H) :
    Solution F.z V E H := color F.z V E H v e h (possible F)

end MathPapers.Combinatorics.JMSPatternColor
