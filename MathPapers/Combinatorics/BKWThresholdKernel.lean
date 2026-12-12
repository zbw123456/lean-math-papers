import MathPapers.Combinatorics.BKWThresholdPeel

/-! The terminal set is independent of tie breaking. -/
namespace MathPapers.Combinatorics.BKWThresholdKernel
open Finset BKWCut BKWVertexGraph BKWThresholdPeel
variable {n m a b : ℕ}

def reduce (G : Multi n m) (a b : ℕ) : ℕ → Nodes n → Nodes n
  | 0,S => S
  | k+1,S => match pick G a b S with
    | none => S
    | some x => reduce G a b k (S.erase x)

def kernel (G : Multi n m) (a b : ℕ) := reduce G a b n univ

theorem subset (G : Multi n m) (k) (S : Nodes n) : reduce G a b k S ⊆ S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [reduce]
    split
    · rfl
    · exact (ih _).trans (erase_subset ..)

theorem stable (G : Multi n m) (k) (S : Nodes n) (fuel : S.card ≤ k) :
    Stable G a b (reduce G a b k S) := by
  induction k generalizing S with
  | zero =>
    have eq : S = ∅ := card_eq_zero.mp (by omega)
    simp [reduce,eq,Stable]
  | succ k ih =>
    cases h : pick G a b S with
    | none => simpa only [reduce,h] using terminal h
    | some x =>
      have := card_erase_add_one (picked h).1
      simpa only [reduce,h] using ih (S.erase x) (by omega)

theorem retained (G : Multi n m) (k) {S T : Nodes n} (sub : T ⊆ S) (ok : Stable G a b T) :
    T ⊆ reduce G a b k S := by
  induction k generalizing S with
  | zero => exact sub
  | succ k ih =>
    cases h : pick G a b S with
    | none => simpa only [reduce,h] using sub
    | some x =>
      have miss : x ∉ T := fun mem => ok x mem (safe_mono G sub (picked h).2)
      have next : T ⊆ S.erase x := fun i hi => mem_erase.mpr ⟨fun eq => miss (eq ▸ hi),sub hi⟩
      simpa only [reduce,h] using ih next

theorem greatest (G : Multi n m) (a b : ℕ) :
    Stable G a b (kernel G a b) ∧ ∀ T, Stable G a b T → T ⊆ kernel G a b :=
  ⟨stable G n univ (by simp),fun _ h => retained G n (subset_univ _) h⟩

theorem unique (G : Multi n m) (a b : ℕ) {S : Nodes n} (ok : Stable G a b S)
    (all : ∀ T, Stable G a b T → T ⊆ S) : S = kernel G a b :=
  Subset.antisymm ((greatest G a b).2 S ok) (all _ (greatest G a b).1)

theorem thresholds (G : Multi n m) {a' b' : ℕ} (va : a ≤ a') (eb : b ≤ b') :
    kernel G a' b' ⊆ kernel G a b := by
  apply (greatest G a b).2
  intro x hx small
  exact (greatest G a' b').1 x hx ⟨small.1.trans_le va,fun e he => (small.2 e he).trans_le eb⟩

theorem zero (G : Multi n m) (b : ℕ) : kernel G 0 b = univ := by
  symm
  exact unique G 0 b (fun _ _ h => Nat.not_lt_zero _ h.1) (fun _ _ => subset_univ _)

end MathPapers.Combinatorics.BKWThresholdKernel
