import MathPapers.Combinatorics.BKWRankTime
import MathPapers.Combinatorics.BKWVariableLists

/-! BKW Theorem 3 for single-colour edge lists. Only the graph and input lists
are passed to the executable. Every successful theorem invocation returns a full vector. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWTheoremThree

open BKWReference BKWMachine BKWLocalRank BKWRankTime BKWVariableLists
variable {m : ℕ} {C : Type*} [DecidableEq C]

def outputRows (x : Work k (Vector (Option C) m)) :=
  seq x (fun v => pay (20*(m+1)) (decode v))

omit [DecidableEq C] in
theorem outputRows_value (x : Work k (Vector (Option C) m)) : (outputRows x).value = decode x.value := rfl

def finish (G : Graph m) (L : Input m C) (r : Vector ℤ m) (cs : Rows C (entryCount L)) :=
  outputRows (widen (paint G r L cs.items (indices m))
    (show _ ≤ (m+2)+entryCount L*roundCap m (entryCount L) by gcongr; exact cs.size_le))

theorem finish_correct (G : Graph m) (L : Input m C) (r : Vector ℤ m) (cs : Rows C (entryCount L))
    (hr : good G Finset.univ r m) (hc : cs.items = BKWListColoring.schedule L) (hl : sufficient G L) :
    ∃ w, (finish G L r cs).value = some w ∧ finished G L w := by
  unfold finish
  rw [outputRows_value,BKWAlgorithm.widen_value]
  exact paint_correct G L r cs.items (indices m) m hr hc (by ext; simp [indices]) hl

theorem prepared (G : Graph m) : good G Finset.univ (rankRows m G Finset.univ).value m := by
  rw [rankRows_value]
  exact ranks_good _ _ _ (by simp)

def result (G : Graph m) (L : Input m C) :=
  BKWAlgorithm.assembledResult (20*(m+1)) (rankRows m G Finset.univ) (labels L) (finish G L)
    (fun r => good G Finset.univ r m) (fun cs => cs.items = BKWListColoring.schedule L)
    (fun out => sufficient G L → ∃ w, out = some w ∧ finished G L w)
    (prepared G) (labels_value L) (finish_correct G L)

def execute (G : Graph m) (L : Input m C) := (result G L).val

def solve (G : Graph m) (L : Input m C) : Option (Vector C m) := (execute G L).value

/-- Lists may repeat labels. The premise compares their distinct cardinalities with
the maximum of the two incident degrees, counting parallel edges separately. -/
theorem theorem_3 (G : Graph m) (L : Input m C)
    (hl : ∀ e, max (fibre G.left Finset.univ e).card (fibre G.right Finset.univ e).card ≤
      (L.get e).toFinset.card) :
    ∃ w, solve G L = some w ∧ (∀ e, w.get e ∈ L.get e) ∧ proper G Finset.univ w.get := by
  obtain ⟨w,eq,mem,pr⟩ := (result G L).property hl
  exact ⟨w,eq,fun e => List.mem_toFinset.mp (mem e),pr⟩

/-- Unit-cost vertex/colour comparisons and arithmetic; input size counts every raw
list entry, including repetitions, in addition to the edge rows. -/
theorem time_bound (G : Graph m) (L : Input m C) :
    (execute G L).clock () ≤ 10000*(m+entryCount L+1)^5 := by
  apply (execute G L).bounded.trans
  unfold layerCap roundCap scanBound
  ring_nf
  omega

end MathPapers.Combinatorics.BKWTheoremThree
