import MathPapers.Combinatorics.JMSWalkRepeat

/-! Search increasing lengths, stopping at the first successful cyclic instance. -/
namespace MathPapers.Combinatorics.JMSWalkSearch
open JMSRingShortest JMSWalkWord JMSWalkRepeat BKWCut BKWCoreSets Finset
variable {n m k : ℕ}

abbrev Output (n : ℕ) := Σ k, Circ k → Fin n

def seek (G : Multi n m) : ℕ → Option (Output n)
  | 0 => none
  | t+1 => match seek G t with
    | some w => some w
    | none => (candidate G t).map fun p => ⟨t,p⟩

theorem origin (G : Multi n m) {b} {w : Output n} (found : seek G b = some w) :
    w.1 < b ∧ candidate G w.1 = some w.2 := by
  induction b with
  | zero => contradiction
  | succ t ih =>
    rw [seek] at found
    split at found
    next w' he =>
      obtain rfl := Option.some.inj found
      exact ⟨Nat.lt_succ_of_lt (ih he).1,(ih he).2⟩
    next =>
      obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨Nat.lt_succ_self t,hp⟩

theorem least (G : Multi n m) {b} (lt : k < b) {p : Circ k → Fin n}
    (hit : candidate G k = some p) : ∃ w, seek G b = some w ∧ w.1 ≤ k := by
  induction b with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with small|rfl
    · obtain ⟨w,seen,le⟩ := ih small
      exact ⟨w,by rw [seek,seen],le⟩
    · cases h : seek G k with
      | none => exact ⟨⟨k,p⟩,by simp [seek,h,hit],le_rfl⟩
      | some w => exact ⟨w,by simp [seek,h],(origin G h).1.le⟩

theorem success (G : Multi n m) (non : 0 < n) (two : minTwo G univ) :
    ∃ w, seek G n = some w ∧ Shortest G w.2 := by
  obtain ⟨k,v,best⟩ := shortest G non two
  have enough : k+3 ≤ n := by simpa [Circ] using Fintype.card_le_of_injective v best.1.1
  obtain ⟨p,hp⟩ := complete G best.1
  obtain ⟨w,found,le⟩ := least G (b := n) (by omega) hp
  exact ⟨w,found,minimal G best (sound G (origin G found).2) le⟩

end MathPapers.Combinatorics.JMSWalkSearch
