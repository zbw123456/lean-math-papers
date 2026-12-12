import MathPapers.Combinatorics.CGMNShortRows

/-! A counted greedy search for a column assignment. It probes row
membership and previously assigned column labels from left to right. -/
namespace MathPapers.Combinatorics.CGMNColumnAlgorithm
open Finset CGMNColumnSelection
variable {a t n : ℕ}

def every {α : Type*} (p : α → Bool) : List α → Bool × ℕ
  | [] => (true,0)
  | x::xs => if p x then let r := every p xs; (r.1,r.2+1) else (false,1)

theorem every_spec {α : Type*} (p : α → Bool) (xs : List α) :
    ((every p xs).1=true ↔ ∀ x∈xs,p x=true) ∧ (every p xs).2≤xs.length := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih =>
    cases h:p x <;> simp [every,h,ih.1]
    exact ih.2

def first {α : Type*} (p : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none,0)
  | x::xs => let r := p x
             if r.1 then (some x,r.2+1) else let z := first p xs; (z.1,r.2+1+z.2)

theorem first_spec {α : Type*} (p : α → Bool × ℕ) (xs : List α) :
    (∀ x,(first p xs).1=some x → (p x).1=true) ∧
    ((first p xs).1=none ↔ ∀ x∈xs,(p x).1=false) := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    cases h:(p x).1 <;> simp [first,h]
    · exact ih

theorem first_cost {α : Type*} (p : α → Bool × ℕ) (xs : List α) (cap : ℕ) (bound : ∀ x,(p x).2≤cap) :
    (first p xs).2≤xs.length*(cap+1) := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    cases h:(p x).1 <;> simp only [first,h,Bool.false_eq_true,if_false,if_true,List.length_cons,Nat.succ_mul]
    all_goals have := bound x; omega

def probe (G : Fin a → Finset (Fin t)) (k : Fin a) (prev : Fin n → Fin t) (j : Fin t) : Bool × ℕ :=
  let v := every (fun i : Fin a => decide (i.val+k.val<a → j ∈ G i)) (List.finRange a)
  if v.1 then
    let u := every (fun x => decide (prev x≠j)) (List.finRange n)
    (u.1,v.2+u.2)
  else (false,v.2)

theorem probe_spec (G : Fin a → Finset (Fin t)) (k : Fin a) (prev : Fin n → Fin t) (j : Fin t) :
    ((probe G k prev j).1=true ↔ j∈eligible G k ∧ ∀ x,prev x≠j) ∧ (probe G k prev j).2≤a+n := by
  let v := fun i : Fin a => decide (i.val+k.val<a → j∈G i)
  let u := fun x => decide (prev x≠j)
  have vs := every_spec v (List.finRange a)
  have us := every_spec u (List.finRange n)
  have hv : (every v (List.finRange a)).1=true ↔ j∈eligible G k := by
    simp only [eligible,mem_filter,mem_univ,true_and]
    exact vs.1.trans ⟨fun h i => of_decide_eq_true (h i (List.mem_finRange i)),
      fun h i _ => decide_eq_true (h i)⟩
  have hu : (every u (List.finRange n)).1=true ↔ ∀ x,prev x≠j := by simpa [u] using us.1
  have cv : (every v (List.finRange a)).2≤a := by simpa using vs.2
  have cu : (every u (List.finRange n)).2≤n := by simpa using us.2
  let vr := every v (List.finRange a)
  let ur := every u (List.finRange n)
  have link : probe G k prev j = if vr.1 then (ur.1,vr.2+ur.2) else (false,vr.2) := rfl
  rw [link]
  change (vr.1=true ↔ _) at hv
  change (ur.1=true ↔ _) at hu
  by_cases good : vr.1=true
  · rw [if_pos good]
    simp only [hv.mp good,true_and]
    exact ⟨hu,Nat.add_le_add cv cu⟩
  · rw [if_neg good]
    simp only [mt hv.mpr good,false_and,Bool.false_eq_true,iff_self,true_and]
    exact cv.trans (Nat.le_add_right a n)

def scan (G : Fin a → Finset (Fin t)) : (n : ℕ) → n≤a → Option (Fin n → Fin t) × ℕ
  | 0,_ => (some Fin.elim0,0)
  | n+1,h =>
    let s := scan G n (by omega)
    match s.1 with
    | none => (none,s.2)
    | some f =>
      let q := first (probe G ⟨n,h⟩ f) (List.finRange t)
      (q.1.map (fun j => Fin.lastCases j f),s.2+q.2)

def valid (G : Fin a → Finset (Fin t)) (h : n≤a) (f : Fin n → Fin t) :=
  Function.Injective f ∧ ∀ i,f i ∈ eligible G (Fin.castLE h i)

theorem push_valid (G : Fin a → Finset (Fin t)) (h : n+1≤a) {f : Fin n → Fin t} {j}
    (old : valid G (by omega) f) (pass : (probe G ⟨n,h⟩ f j).1=true) : valid G h (Fin.lastCases j f) := by
  obtain ⟨mem,away⟩ := (probe_spec ..).1.mp pass
  constructor
  · intro x y
    induction x using Fin.lastCases <;> induction y using Fin.lastCases
    · exact fun _ => rfl
    · rename_i y
      simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using fun eq => (away y eq.symm).elim
    · rename_i x
      simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using fun eq => (away x eq).elim
    · rename_i x y
      simpa only [Fin.lastCases_castSucc] using fun eq => congrArg Fin.castSucc (old.1 eq)
  · intro x
    induction x using Fin.lastCases
    · simpa only [Fin.lastCases_last] using mem
    · rename_i i
      simpa only [Fin.lastCases_castSucc] using old.2 i

end MathPapers.Combinatorics.CGMNColumnAlgorithm
