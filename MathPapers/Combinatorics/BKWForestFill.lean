import MathPapers.Combinatorics.BKWTheoremSeven

/-! A finite sequence of singleton list extensions in increasing integer
key order. Empty positions leave the partial table untouched. -/
namespace MathPapers.Combinatorics.BKWForestFill

open Finset BKWCut BKWSevenPaint
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def before (key : Item n m → ℕ) (k : ℕ) := univ.filter (fun v => key v < k)

def pick (key : Item n m → ℕ) (k : ℕ) :=
  (BKWSevenPeel.items n m).find? fun i => decide (key i = k)

def run (G : Multi n m) (L : Item n m → List C) (key : Item n m → ℕ) : ℕ → Table n m C
  | 0 => (Vector.replicate n none,Vector.replicate m none)
  | k+1 =>
    let w := run G L key k
    match pick key k with
    | none => w
    | some i => fill G L (before key k) i w

theorem run_valid (G : Multi n m) (L : Item n m → List C) (key : Item n m → ℕ)
    (inj : Function.Injective key)
    (room : ∀ i, (neighbors G (before key (key i)) i).card < (L i).toFinset.card)
    (k : ℕ) : valid G L (before key k) (run G L key k) := by
  induction k with
  | zero => simp [before,valid]
  | succ k ih =>
    cases found : pick key k with
    | none =>
      have miss (i : Item n m) : key i ≠ k := fun eq =>
        List.find?_eq_none.mp found i (BKWSevenPeel.member i) (decide_eq_true eq)
      have same : before key (k+1) = before key k := by
        ext i
        simp only [before,mem_filter,mem_univ,true_and]
        have := miss i
        omega
      simpa only [run,found,same] using ih
    | some i =>
      have hit : key i = k := of_decide_eq_true
        (List.find?_some (p := fun v => decide (key v = k)) found)
      have update : before key (k+1) = insert i (before key k) := by
        ext x
        simp only [before,mem_filter,mem_univ,true_and,mem_insert]
        constructor
        · intro hx
          by_cases h : key x = k
          · exact Or.inl (inj (h.trans hit.symm))
          · exact Or.inr (by omega)
        · rintro (rfl | h) <;> omega
      have fresh : i ∉ before key k := by simp [before,hit]
      rw [run,found,update]
      exact extend G L _ _ _ ih fresh (hit ▸ room i)

theorem run_full (G : Multi n m) (L : Item n m → List C) (key : Item n m → ℕ) (k : ℕ)
    (inj : Function.Injective key) (small : ∀ i, key i < k)
    (room : ∀ i, (neighbors G (before key (key i)) i).card < (L i).toFinset.card) :
    valid G L univ (run G L key k) := by
  have full : before key k = univ := by ext i; simp [before,small i]
  exact full ▸ run_valid G L key inj room k

end MathPapers.Combinatorics.BKWForestFill
