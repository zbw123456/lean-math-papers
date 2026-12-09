import MathPapers.Combinatorics.BKWMultipleRounds
import MathPapers.Combinatorics.BKWTheoremThree

/-! The t-fold conclusion of BKW Theorem 3, with computed local ranks and colour classes. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWMultiple

open BKWReference BKWVariableLists BKWListColoring BKWLocalRank BKWRankTime BKWMachine BKWDemand
variable {m : ℕ} {C : Type*} [DecidableEq C]

def enough (G : Graph m) (L : Input m C) (t : ℕ) :=
  ∀ e, t * demand G Finset.univ e ≤ (palette L e).card

def finish (G : Graph m) (L : Input m C) (t : ℕ) (r : Vector ℤ m) (cs : Rows C (entryCount L)) :=
  widen (BKWMultipleRounds.paint G r L cs.items (Vector.replicate m t))
    (show _ ≤ (m+2) + entryCount L * BKWMultipleRounds.phaseBound m (entryCount L) by
      gcongr; exact cs.size_le)

theorem finish_correct (G : Graph m) (L : Input m C) (t : ℕ) (r : Vector ℤ m) (cs : Rows C (entryCount L))
    (hr : good G Finset.univ r m) (hc : cs.items = schedule L) (hl : enough G L t) :
    valid G L (fun _ => t) (finish G L t r cs).value.get := by
  unfold finish
  rw [BKWAlgorithm.widen_value,hc]
  exact BKWMultipleRounds.corollary_1_1 G r hr.2.1 L t (demand G Finset.univ)
    (fun e => hr.2.2 e (Finset.mem_univ _)) hl

def result (G : Graph m) (L : Input m C) (t : ℕ) :=
  BKWAlgorithm.assembledResult (20*(m+1)) (rankRows m G Finset.univ) (labels L) (finish G L t)
    (fun r => good G Finset.univ r m) (fun cs => cs.items = schedule L)
    (fun v => enough G L t → valid G L (fun _ => t) v.get)
    (BKWTheoremThree.prepared G) (labels_value L) (finish_correct G L t)

def execute (G : Graph m) (L : Input m C) (t : ℕ) := (result G L t).val

/-- Each row represents a colour set by a list without repetitions on admissible inputs. -/
def solve (G : Graph m) (L : Input m C) (t : ℕ) : Vector (List C) m := (execute G L t).value

attribute [local irreducible] result

theorem solve_valid (G : Graph m) (L : Input m C) (t : ℕ) (hl : enough G L t) :
    valid G L (fun _ => t) (solve G L t).get := by
  unfold solve execute
  exact (result G L t).property hl

theorem theorem_3_multiple (G : Graph m) (L : Input m C) (t : ℕ)
    (hl : ∀ e, t * max (fibre G.left Finset.univ e).card (fibre G.right Finset.univ e).card ≤
      (L.get e).toFinset.card) :
    (∀ e, ((solve G L t).get e).toFinset.card = t ∧ ((solve G L t).get e).toFinset ⊆ (L.get e).toFinset) ∧
      ∀ e f, e ≠ f → adjacent G e f → Disjoint ((solve G L t).get e).toFinset ((solve G L t).get f).toFinset :=
  valid_sets G L (fun _ => t) _ (solve_valid G L t hl)

/-- Cost of computing the lists, including their cons cells, in the sequential word-operation model. -/
theorem time_bound (G : Graph m) (L : Input m C) (t : ℕ) :
    (execute G L t).clock () ≤ 10000*(m+entryCount L+1)^5 := by
  apply (execute G L t).bounded.trans
  unfold layerCap BKWMultipleRounds.phaseBound scanBound
  ring_nf
  omega

end MathPapers.Combinatorics.BKWMultiple
