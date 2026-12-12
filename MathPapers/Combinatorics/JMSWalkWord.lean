import MathPapers.Combinatorics.JMSDPCycle
import MathPapers.Combinatorics.JMSRingRows
import Mathlib.Data.List.ProdSigma

/-! A cyclic word of ordered adjacent pairs, with immediate reversals excluded. -/
namespace MathPapers.Combinatorics.JMSWalkWord
open JMSRingShortest JMSRingRows JMSDPCycle BKWCut BKWVertexGraph
variable {n m k : ℕ}

def Word (G : Multi n m) (v : Circ k → Fin n) :=
  ∀ i, linked G (v i) (v (i+1)) ∧ v i ≠ v (i+1+1)

def pairs (G : Multi n m) : List (Fin n × Fin n) :=
  (List.finRange n ×ˢ List.finRange n).filter (fun p => decide (linked G p.1 p.2))

def step (p q : Fin n × Fin n) := decide (p.2 = q.1 ∧ p.1 ≠ q.2)

def candidate (G : Multi n m) (k : ℕ) : Option (Circ k → Fin n) :=
  let states := pairs G
  (cycle (fun _ : Circ k => states) (fun _ => step)).map (fun p i => (p i).1)

theorem mem_pairs (G : Multi n m) (x y) : (x,y) ∈ pairs G ↔ linked G x y := by
  simp [pairs,List.mem_product]

theorem sound (G : Multi n m) {v : Circ k → Fin n} (found : candidate G k = some v) :
    Word G v := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp found
  have ok := cyclic_sound _ _ hp
  have trans (i) : (p i).2 = (p (i+1)).1 ∧ (p i).1 ≠ (p (i+1)).2 :=
    of_decide_eq_true (ok i).2
  intro i
  have h := (mem_pairs G (p i).1 (p i).2).mp (ok i).1
  have ne := (trans i).2
  rw [(trans i).1] at h
  rw [(trans (i+1)).1] at ne
  exact ⟨h,ne⟩

theorem complete (G : Multi n m) {v : Circ k → Fin n} (cy : Cycle G v) :
    ∃ p, candidate G k = some p := by
  let a (i : Circ k) := (v i,v (i+1))
  have ok : Feasible (fun _ => pairs G) (fun _ => step) a := by
    intro i
    refine ⟨(mem_pairs G ..).mpr (cy.2 i),?_⟩
    exact decide_eq_true ⟨rfl,fun eq => no_double i (cy.1 eq)⟩
  obtain ⟨p,hp⟩ := cyclic_complete _ _ ok
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨p,hp,rfl⟩⟩

end MathPapers.Combinatorics.JMSWalkWord
