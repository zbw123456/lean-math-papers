import MathPapers.Combinatorics.JMSDPCycle
import MathPapers.Combinatorics.JMSPatternColor
import Mathlib.Data.List.ProdSigma

/-! Local states retain only one additional halfedge colour to see conflicts at distance two. -/
namespace MathPapers.Combinatorics.JMSDPLocal
open JMSRingShortest JMSRingRows JMSPatternCases JMSCycleGrid JMSCyclePolynomial JMSDPCycle
variable {k n : ℕ} {C : Type*}

abbrev State (C : Type*) := C × C × C × C

def states (V E H : Circ k → List C) (i : Circ k) : List (State C) :=
  V i ×ˢ (E i ×ˢ (H i ×ˢ H (i+1)))

def Allows (z : Circ k → Fin n) (i : Circ k) (p q : State C) :=
  p.2.2.2 = q.2.2.1 ∧ p.1 ≠ q.1 ∧ p.2.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1 ∧
  q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ p.2.1 ∧ q.2.2.1 ≠ q.1 ∧ q.2.2.1 ≠ q.2.1 ∧
  (z i = z (i+1) → p.2.2.1 ≠ q.2.2.1) ∧ (z i = z (i+1+1) → p.2.2.1 ≠ q.2.2.2)

variable [DecidableEq C]

def check (z : Circ k → Fin n) (i : Circ k) (p q : State C) : Bool :=
  @decide (Allows z i p q) (by unfold Allows; infer_instance)

theorem check_iff (z : Circ k → Fin n) (i : Circ k) (p q : State C) :
    check z i p q = true ↔ Allows z i p q := by unfold check Allows; exact decide_eq_true_iff

def pack (f : Slot (k+1) → C) (i : Circ k) : State C :=
  (f (i,0), f (i,1), f (i,2), f (i+1,2))

def unpack (p : Circ k → State C) (s : Slot (k+1)) :=
  if s.2 = 0 then (p s.1).1 else if s.2 = 1 then (p s.1).2.1 else (p s.1).2.2.1

def Good (z : Circ k → Fin n) (V E H : Circ k → List C) (f : Slot (k+1) → C) :=
  (∀ i, f (i,0) ∈ V i ∧ f (i,1) ∈ E i ∧ f (i,2) ∈ H i) ∧ Proper f ∧
    ∀ i j, i ≠ j → z i = z j → f (i,2) ≠ f (j,2)

theorem encode (z : Circ k → Fin n) (V E H : Circ k → List C)
    (f : Slot (k+1) → C) (ok : Good z V E H f) :
    Feasible (states V E H) (check z) (pack f) := by
  intro i
  constructor
  · simp only [states,pack,List.mem_product]
    exact ⟨(ok.1 i).1,(ok.1 i).2.1,(ok.1 i).2.2,(ok.1 (i+1)).2.2⟩
  apply (check_iff ..).mpr
  have a := ok.2.1 (i+1)
  dsimp only at a
  rw [finRotate_succ_symm_apply,add_sub_cancel_right] at a
  obtain ⟨u,v,w,x,y,s,t⟩ := a
  have ne : i ≠ i+1 := fun eq => no_double i (by rw [←eq,←eq])
  exact ⟨rfl,u,v,w,x,y,s,t,ok.2.2 i _ ne,ok.2.2 i _ (no_double i)⟩

omit [DecidableEq C] in
theorem distance (z : Circ k → Fin n) (ok : Possible z) {i j} (ne : i ≠ j) (eq : z i = z j) :
    j = i+1 ∨ j = i+1+1 := by
  rcases ok i j ne eq with rfl|⟨rfl,h⟩
  · exact (by decide : ∀ i j : Circ 0, i ≠ j → j = i+1 ∨ j = i+1+1) i j ne
  · exact Or.inr ((by decide : ∀ i j : Circ 1, (j-i).val = 2 → j = i+1+1) i j h)

theorem decode (z : Circ k → Fin n) (rule : Possible z) (V E H : Circ k → List C)
    (p : Circ k → State C) (ok : Feasible (states V E H) (check z) p) :
    Good z V E H (unpack p) := by
  have link (i) := (check_iff ..).mp (ok i).2
  refine ⟨fun i => ?_,fun i => ?_,fun i j ne eq => ?_⟩
  · have h := (ok i).1
    rw [show p i = ((p i).1,(p i).2.1,(p i).2.2.1,(p i).2.2.2) by rfl] at h
    simp only [states,List.mem_product] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have h := link (i-1)
    rw [sub_add_cancel] at h
    obtain ⟨_,u,v,w,x,y,s,t,_⟩ := h
    dsimp only
    rw [finRotate_succ_symm_apply]
    exact ⟨u,v,w,x,y,s,t⟩
  · obtain ⟨_,_,_,_,_,_,_,_,one,two⟩ := link i
    rcases distance z rule ne eq with rfl|rfl
    · exact one eq
    · rw [(link (i+1)).1] at two
      exact two eq

end MathPapers.Combinatorics.JMSDPLocal
