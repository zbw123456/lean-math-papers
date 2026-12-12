import MathPapers.Combinatorics.JMSThickStates

/-! Classify the three walks, including the two-site boundary. -/
namespace MathPapers.Combinatorics.JMSThickWalk
open JMSCycleTerm JMSCycleWalk JMSThickStates
variable {n : ℕ}

def path (a b c : Term) (i : Site n) : Term :=
  if i.val = 0 then a else if i.val = 1 then b else c

def A (i : Site n) := path 46 47 46 i
def B (i : Site n) := path 20 35 24 i
def C (i : Site n) := path 24 25 24 i

theorem good (n : ℕ) : Walk (A (n := n)) ∧ Walk (B (n := n)) ∧ Walk (C (n := n)) := by
  suffices ∀ i : Site n,
      arc i.val (A i) (state (A (finRotate (n+2) i))) ∧
      arc i.val (B i) (state (B (finRotate (n+2) i))) ∧
      arc i.val (C i) (state (C (finRotate (n+2) i))) from
    ⟨fun i => (this i).1,fun i => (this i).2.1,fun i => (this i).2.2⟩
  intro i
  have rot : (finRotate (n+2) i).val = (if i = Fin.last (n+1) then 0 else i.val+1) := coe_finRotate i
  by_cases a : i.val = 0
  · have ne : i ≠ Fin.last (n+1) := by intro eq; rw [eq,Fin.val_last] at a; omega
    have b : (finRotate (n+2) i).val = 1 := by rw [rot,if_neg ne,a]
    simp only [A,B,C,path,a,b]
    decide
  have b : (finRotate (n+2) i).val ≠ 1 := by split at rot <;> omega
  by_cases d : i.val = 1 <;> by_cases e : (finRotate (n+2) i).val = 0 <;>
    simp only [A,B,C,path,arc,a,b,d,e,if_pos,if_neg] <;> decide

def one (n : ℕ) : Site n := ⟨1,by omega⟩

theorem suffix (w : Site n → Term) (ok : Walk w) (a b c : Term) (s : State)
    (first : w 0 = a) (next : w (one n) = b)
    (initial : state (w (finRotate (n+2) (one n))) = s)
    (keep : ∀ r j, arc 2 r j → j ≠ 1 → state r = s → r = c ∧ j = s) :
    w = path a b c := by
  have tail (j : ℕ) (hj : j+2 < n+2) : w ⟨j+2,hj⟩ = c ∧
      state (w (finRotate (n+2) ⟨j+2,hj⟩)) = s := by
    induction j with
    | zero =>
      have rot : finRotate (n+2) (one n) = ⟨2,hj⟩ := finRotate_of_lt (k := 1) (by omega)
      exact keep _ _ (step w ok _ (by simp)) (no_one w ok _ (by simp)) (rot ▸ initial)
    | succ j ih =>
      have rot : finRotate (n+2) ⟨j+2,by omega⟩ = ⟨j+3,hj⟩ := finRotate_of_lt (k := j+2) (by omega)
      exact keep _ _ (step w ok _ (by simp)) (no_one w ok _ (by simp)) (rot ▸ (ih (by omega)).2)
  funext i
  match i with
  | ⟨0,h⟩ => exact first
  | ⟨1,h⟩ => exact next
  | ⟨j+2,h⟩ => simpa [path] using (tail j h).1

theorem exhaustive (w : Site n → Term) (ok : Walk w) : w = A ∨ w = B ∨ w = C := by
  have rot : finRotate (n+2) (0 : Site n) = one n := finRotate_of_lt (k := 0) (by omega)
  have h := ok 0
  rw [rot] at h
  have q := second _ _ (ok (one n)) (no_one w ok (one n) (by simp [one]))
  rcases start _ _ h with ⟨a,i⟩|⟨a,i⟩|⟨a,i⟩
  · obtain ⟨b,t⟩ := q.1 i
    exact Or.inl (suffix w ok _ _ 46 _ a b t (fun _ _ h _ => (regular _ _ h).2.1))
  · obtain ⟨b,t⟩ := q.2.1 i
    exact Or.inr (Or.inl (suffix w ok _ _ 24 _ a b t (fun _ _ h => (regular _ _ h).2.2)))
  · obtain ⟨b,t⟩ := q.2.2 i
    exact Or.inr (Or.inr (suffix w ok _ _ 24 _ a b t (fun _ _ h => (regular _ _ h).2.2)))

end MathPapers.Combinatorics.JMSThickWalk
