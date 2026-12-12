import MathPapers.Combinatorics.JMSPasteExternal

/-! Local inequalities imply every pairwise conflict inside the deleted part. -/
namespace MathPapers.Combinatorics.JMSPasteConflicts
open Finset JMSRingShortest JMSRingFrame JMSRingRows JMSCyclePolynomial BKWCut
  BKWSevenPaint JMSPasteLayout JMSPatternBudget JMSCycleGrid JMSPasteExternal BKWVertexGraph
variable {n m k : ℕ} {G : Multi n m} (F : Frame G k)
  {f : Slot (k+1) → ℕ} (ok : Proper f)

include ok

theorem next (i : Circ k) :
    f (i,0) ≠ f (i+1,0) ∧ f (i,1) ≠ f (i+1,0) ∧
    f (i,1) ≠ f (i+1,1) ∧ f (i,1) ≠ f (i+1,2) := by
  have a := ok (i+1)
  dsimp only at a
  rw [finRotate_succ_symm_apply,add_sub_cancel_right] at a
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.2.1.symm⟩

theorem vertices {i j} (h : linked G (F.v i) (F.v j)) : f (i,0) ≠ f (j,0) := by
  rcases JMSRingArcs.chord G F.best h with rfl|rfl
  · exact (next ok i).1
  · exact (next ok j).1.symm

theorem vertex_rim {i j} (h : incident G (F.v i) (F.e j)) : f (i,0) ≠ f (j,1) := by
  rcases (along F i j).mp h with rfl|rfl
  · exact (ok _).2.2.2.1
  · exact (next ok _).2.1.symm

theorem vertex_outer {i j} (h : incident G (F.v i) (F.t j)) : f (i,0) ≠ f (j,2) := by
  obtain rfl := (spoke F i j).mp h
  exact (ok _).2.2.2.2.2.1.symm

theorem rims {i j} (h : F.e i ≠ F.e j ∧ touch G (F.e i) (F.e j)) : f (i,1) ≠ f (j,1) := by
  have hit := (touch_iff (F.along i)).mp h.2
  rw [along,along] at hit
  rcases hit with (rfl|rfl)|(rfl|eq)
  · exact (h.1 rfl).elim
  · exact (next ok _).2.2.1.symm
  · exact (next ok _).2.2.1
  · exact (h.1 (congrArg F.e (add_right_cancel eq))).elim

theorem rim_outer {i j} (h : touch G (F.e i) (F.t j)) : f (i,1) ≠ f (j,2) := by
  have hit := (touch_iff (F.along i)).mp h
  rw [spoke,spoke] at hit
  rcases hit with rfl|rfl
  · exact (ok _).2.2.2.2.2.2.symm
  · exact (next ok _).2.2.2

omit ok in
theorem outers {i j} (h : F.t i ≠ F.t j ∧ touch G (F.t i) (F.t j)) :
    i ≠ j ∧ F.z i = F.z j := by
  have ne : i ≠ j := fun eq => h.1 (congrArg _ eq)
  have hit := (touch_iff (F.spoke i)).mp h.2
  rw [spoke,endpoints (F.spoke j)] at hit
  exact ⟨ne,(hit.resolve_left ne).resolve_left (F.outside i j)⟩

theorem proper (extra : ∀ i j, i ≠ j → F.z i = F.z j → f (i,2) ≠ f (j,2))
    (p q) (h : conflict G (item F p) (item F q)) : f p ≠ f q := by
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  fin_cases a <;> fin_cases b
  · exact vertices F ok h
  · exact vertex_rim F ok h
  · exact vertex_outer F ok h
  · exact (vertex_rim F ok h).symm
  · exact rims F ok h
  · exact rim_outer F ok (show F.e i ≠ F.t j ∧ touch G (F.e i) (F.t j) from h).2
  · exact (vertex_outer F ok h).symm
  · exact (rim_outer F ok (touch_symm G (show F.t i ≠ F.e j ∧ touch G (F.t i) (F.e j) from h).2)).symm
  · exact extra i j (outers F h).1 (outers F h).2

end MathPapers.Combinatorics.JMSPasteConflicts
