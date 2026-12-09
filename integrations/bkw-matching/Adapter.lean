import Decision
import MathPapers.Combinatorics.BKWMatchingWire

/-! A query uses only simple edges with multiplicity one. The count is positive
exactly when the shared interface has a perfect-matching witness. -/
namespace MathPapers.BKWMatchingAdapter
open OAI.BinaryMatching
open MathPapers.Combinatorics.BKWMatchingInterface (Decision)
open MathPapers.Combinatorics

def record {n} (p : BKWMatchingInterface.Pair n) : Record := ⟨p.val.1.val,p.val.2.val,1⟩

def input (n : ℕ) (rows : List (BKWMatchingInterface.Pair n)) : Input where
  n := n
  records := rows.dedup.map record
  valid := by
    intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact ⟨p.property,p.val.2.isLt⟩
  unique := by
    rw [List.map_map]
    apply List.Nodup.map _ (List.nodup_dedup _) 
    intro p q eq
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))

theorem positive {n} (rows : List (BKWMatchingInterface.Pair n)) (p : BKWMatchingInterface.Pair n) :
    multiplicity (input n rows) p ≠ 0 ↔ p ∈ rows := by
  let pred := fun r : Record => decide (r.left = p.val.1.val) && decide (r.right = p.val.2.val)
  have hits (q : BKWMatchingInterface.Pair n) : pred (record q) = true ↔ q = p := by
    simp only [pred,record,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2)),fun h => h ▸ ⟨rfl,rfl⟩⟩
  change (match (rows.dedup.map record).find? pred with | none => 0 | some r => r.multiplicity) ≠ 0 ↔ _
  cases h : (rows.dedup.map record).find? pred with
  | none =>
    simp only [ne_eq,not_true_eq_false,false_iff]
    intro mem
    exact List.find?_eq_none.mp h _ (List.mem_map.mpr ⟨p,List.mem_dedup.mpr mem,rfl⟩) ((hits p).mpr rfl)
  | some r =>
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    subst r
    have same := (hits q).mp (List.find?_some h)
    simp only [record,ne_eq,one_ne_zero,not_false_eq_true,true_iff]
    exact same ▸ List.mem_dedup.mp hq

theorem count_iff {n} (rows : List (BKWMatchingInterface.Pair n)) : count (input n rows) ≠ 0 ↔ BKWMatchingInterface.feasible rows := by
  classical
  unfold count
  constructor
  · intro nonzero
    obtain ⟨M,_,pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    refine ⟨M.val,M.property,?_⟩
    intro e he
    exact (positive rows e).mp (fun eq => pos (Finset.prod_eq_zero he eq))
  · rintro ⟨P,pr,sub⟩
    let M : (completeGraph n).Matching := ⟨P,pr⟩
    apply Nat.ne_of_gt
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨M,Finset.mem_univ _,Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun e he => (positive rows e).mpr (sub e he)))⟩

def decideMatching : Decision := fun n rows => !(Raw.InputData.runInput (encodeInput (input n rows))).isEmpty

theorem decision_correct : BKWMatchingInterface.correct decideMatching := by
  intro n rows
  change (!(Raw.InputData.runInput (encodeInput (input n rows))).isEmpty) = true ↔ _
  have h := (MathPapers.BKWMatchingDecision.feasible_iff (input n rows)).trans (count_iff rows)
  unfold MathPapers.BKWMatchingDecision.feasible at h
  have bit (r : List Bool) : (!r.isEmpty) = true ↔ r ≠ [] := by cases r <;> simp
  exact (bit _).trans h


theorem encoded (n : ℕ) (rows : List (BKWMatchingInterface.Pair n)) :
    encodeInput (input n rows) = BKWMatchingWire.encode n rows := by
  have flat : (rows.dedup.map record).flatMap encodeRecord = rows.dedup.flatMap BKWMatchingWire.edge := by
    rw [List.flatMap_map]
    rfl
  change encodeNat n ++ encodeNat (rows.dedup.map record).length ++
    (rows.dedup.map record).flatMap encodeRecord = _
  rw [List.length_map,flat]
  rfl

theorem wire_decides (n : ℕ) (rows : List (BKWMatchingInterface.Pair n)) :
    (!(Raw.InputData.runInput (BKWMatchingWire.encode n rows)).isEmpty) = true ↔ BKWMatchingInterface.feasible rows := by
  rw [← encoded]
  exact decision_correct n rows

theorem call_bound (n : ℕ) (rows : List (BKWMatchingInterface.Pair n)) :
    Raw.InputData.countingRoutine.time.eval (encodeInput (input n rows)).length ≤
    Raw.InputData.countingRoutine.time.eval (16*(n+rows.length+2)^2) := by
  rw [encoded]
  exact OAI.BinaryMatching.StackCode.polynomial_eval_mono _ (BKWMatchingWire.encoded_size n rows)

theorem actual_steps (n : ℕ) (rows : List (BKWMatchingInterface.Pair n)) :
    ∃ t ≤ Raw.InputData.countingRoutine.time.eval (16*(n+rows.length+2)^2),
      Raw.InputData.countingRoutine.block.Runs (Function.update (fun _ => []) 0 (BKWMatchingWire.encode n rows))
        (Function.update (fun _ => []) 0 (Raw.InputData.runInput (BKWMatchingWire.encode n rows))) t := by
  obtain ⟨t,ht,run⟩ := Raw.InputData.countingRoutine.correct (input n rows)
  refine ⟨t,ht.trans (call_bound n rows),?_⟩
  rw [← encoded,Raw.InputData.runInput_encoded]
  exact run

#print axioms actual_steps
#print axioms wire_decides
#print axioms call_bound
#print axioms OAI.BinaryMatching.Raw.InputData.countingRoutine
#print axioms decision_correct
end MathPapers.BKWMatchingAdapter
