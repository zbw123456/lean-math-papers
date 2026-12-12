import MathPapers.Combinatorics.JMSDPLocal

/-! A computable local solver with both failure and success specifications. -/
namespace MathPapers.Combinatorics.JMSDPSolver
open JMSRingShortest JMSRingFrame JMSPatternCases JMSCyclePolynomial JMSDPCycle JMSDPLocal
variable {k n m : ℕ} {C : Type*} [DecidableEq C]

def run (z : Circ k → Fin n) (V E H : Circ k → List C) : Option (Slot (k+1) → C) :=
  (cycle (states V E H) (check z)).map unpack

theorem correct (z : Circ k → Fin n) (rule : Possible z) (V E H : Circ k → List C) {f}
    (h : run z V E H = some f) : Good z V E H f := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  exact decode z rule V E H p (cyclic_sound _ _ hp)

theorem succeeds (z : Circ k → Fin n) (V E H : Circ k → List C) {f} (h : Good z V E H f) :
    ∃ g, run z V E H = some g := by
  obtain ⟨p,hp⟩ := cyclic_complete _ _ (encode z V E H f h)
  exact ⟨unpack p,Option.map_eq_some_iff.mpr ⟨p,hp,rfl⟩⟩

theorem failure (z : Circ k → Fin n) (rule : Possible z) (V E H : Circ k → List C) :
    run z V E H = none ↔ ¬ ∃ f, Good z V E H f := by
  constructor
  · rintro empty ⟨f,h⟩
    obtain ⟨g,found⟩ := succeeds z V E H h
    rw [empty] at found
    contradiction
  · intro no
    cases h : run z V E H with
    | none => rfl
    | some f => exact (no ⟨f,correct z rule V E H h⟩).elim

theorem total (z : Circ k → Fin n) (rule : Possible z) (V E H : Circ k → List C)
    (v : ∀ i, 4 ≤ (V i).toFinset.card) (e : ∀ i, 5 ≤ (E i).toFinset.card)
    (h : JMSPatternBudget.Budget z (fun i => (H i).toFinset)) :
    ∃ f, run z V E H = some f ∧ Good z V E H f := by
  obtain ⟨p,mem,ok,extra⟩ := JMSPatternColor.color z
    (fun i => (V i).toFinset) (fun i => (E i).toFinset) _ v e h rule
  have good : Good z V E H p := ⟨fun i => by simpa using mem i,ok,extra⟩
  obtain ⟨f,found⟩ := succeeds z V E H good
  exact ⟨f,found,correct z rule V E H found⟩

theorem extend_frame {G : BKWCut.Multi n m} (F : Frame G k) (V E H : Circ k → List C)
    (v : ∀ i, 4 ≤ (V i).toFinset.card) (e : ∀ i, 5 ≤ (E i).toFinset.card)
    (h : JMSPatternBudget.Budget F.z (fun i => (H i).toFinset)) :
    ∃ f, run F.z V E H = some f ∧ Good F.z V E H f :=
  total F.z (possible F) V E H v e h

end MathPapers.Combinatorics.JMSDPSolver
