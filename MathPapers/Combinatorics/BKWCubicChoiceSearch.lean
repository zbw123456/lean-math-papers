import MathPapers.Combinatorics.BKWCubicPullback

/-! A short-circuiting list-colouring search, charging comparisons along each attempted branch. -/
namespace MathPapers.Combinatorics.BKWCubicChoiceSearch
open Finset
variable {n : ℕ} {C : Type} [DecidableEq C] {B : Type}

structure Result (T : Type) where
  answer : Option T
  cost : ℕ

def attempt (test : C → Result B) : List C → Result B
  | [] => ⟨none,1⟩
  | c::cs =>
    let trial := test c
    match trial.answer with
    | some x => ⟨some x,trial.cost+1⟩
    | none =>
      let next := attempt test cs
      ⟨next.answer,trial.cost+next.cost+1⟩

omit [DecidableEq C] in
theorem attempt_none (test : C → Result B) (cs) :
    (attempt test cs).answer=none ↔ ∀ c ∈ cs, (test c).answer=none := by
  induction cs with
  | nil => simp [attempt]
  | cons c cs ih => cases h : (test c).answer <;> simp [attempt,h,ih]

omit [DecidableEq C] in
theorem attempt_found (test : C → Result B) (cs) {x} (ok : (attempt test cs).answer=some x) :
    ∃ c ∈ cs, (test c).answer=some x := by
  induction cs with
  | nil => simp [attempt] at ok
  | cons c cs ih =>
    cases h : (test c).answer with
    | none =>
        obtain ⟨d,hd,found⟩ := ih (by simpa [attempt,h] using ok)
        exact ⟨d,List.mem_cons_of_mem _ hd,found⟩
    | some y =>
        have same : y=x := by simpa [attempt,h] using ok
        exact ⟨c,List.mem_cons_self,same ▸ h⟩

omit [DecidableEq C] in
theorem attempt_cost (test : C → Result B) (cs : List C) (k) (bound : ∀ c, (test c).cost≤k) :
    (attempt test cs).cost ≤ 1+cs.length*(k+1) := by
  induction cs with
  | nil => simp [attempt]
  | cons c cs ih =>
    have h := bound c
    cases eq : (test c).answer <;> simp [attempt,eq,Nat.succ_mul] <;> omega

def keep (L : Fin (n+1) → List C) (adj : Fin (n+1) → Fin (n+1) → Bool) (x : C) : Vector (List C) n :=
  Vector.ofFn fun i => if adj 0 i.succ then (L i.succ).filter (fun y => decide (x≠y)) else L i.succ

theorem keep_mem (L : Fin (n+1) → List C) (adj : Fin (n+1) → Fin (n+1) → Bool) (x : C) (i y) :
    y ∈ (keep L adj x).get i ↔ y∈L i.succ ∧ (adj 0 i.succ=true → x≠y) := by
  cases h : adj 0 i.succ <;> simp [keep,BKWRegularize.row_get,h]

theorem keep_len (L : Fin (n+1) → List C) (adj : Fin (n+1) → Fin (n+1) → Bool) (x : C) (i) :
    ((keep L adj x).get i).length ≤ (L i.succ).length := by
  cases h : adj 0 i.succ <;> simp [keep,BKWRegularize.row_get,h,List.length_filter_le]

def charge (L : Fin (n+1) → List C) := 1 + ∑ i : Fin n, ((L i.succ).length+2)

def run : (n : ℕ) → (Fin n → List C) → (Fin n → Fin n → Bool) → Result (Fin n → C)
  | 0,_,_ => ⟨some Fin.elim0,1⟩
  | n+1,L,adj => attempt (fun x =>
    let tail := run n (keep L adj x).get (fun i j => adj i.succ j.succ)
    ⟨tail.answer.map (Fin.cons x),tail.cost+charge L⟩) (L 0)

def legal (L : Fin n → List C) (adj : Fin n → Fin n → Bool) (c : Fin n → C) :=
  (∀ i, c i ∈ L i) ∧ ∀ i j, i<j → adj i j=true → c i≠c j

theorem split (L : Fin (n+1) → List C) (adj) (x : C) (c : Fin n → C) :
    legal L adj (Fin.cons x c) ↔ x∈L 0 ∧ legal (keep L adj x).get (fun i j => adj i.succ j.succ) c := by
  constructor
  · rintro ⟨mem,proper⟩
    refine ⟨by simpa using mem 0,fun j => (keep_mem ..).2 ⟨by simpa using mem j.succ,fun h => ?_⟩,fun i j lt h => ?_⟩
    · simpa using proper 0 j.succ (by exact Nat.zero_lt_succ _) h
    · simpa using proper i.succ j.succ (Fin.succ_lt_succ_iff.mpr lt) h
  · rintro ⟨head,mem,proper⟩
    refine ⟨Fin.cases (by simpa using head) (fun i => by simpa using ((keep_mem ..).1 (mem i)).1),?_⟩
    intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · intro j
      refine Fin.cases (fun bad => (lt_irrefl _ bad).elim) (fun v _ h => ?_) j
      simpa using ((keep_mem ..).1 (mem v)).2 h
    · intro j
      refine Fin.cases (fun bad => (not_lt_of_ge (Fin.zero_le _) bad).elim) (fun v lt h => ?_) j
      simpa using proper u v (Fin.succ_lt_succ_iff.mp lt) h

theorem found (n : ℕ) (L : Fin n → List C) (adj) {c} (ok : (run n L adj).answer=some c) : legal L adj c := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx,h⟩ := attempt_found _ _ ok
    change Option.map (Fin.cons x) (run n (keep L adj x).get _).answer = some c at h
    obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (split L adj x tail).2 ⟨hx,ih _ _ ht⟩

theorem complete (n : ℕ) (L : Fin n → List C) (adj) {c} (ok : legal L adj c) :
    ∃ d, (run n L adj).answer=some d := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    cases eq : (run (n+1) L adj).answer with
    | some d => exact ⟨d,rfl⟩
    | none =>
      have part := (split L adj (c 0) (Fin.tail c)).1 (by simpa using ok)
      obtain ⟨d,hd⟩ := ih _ _ part.2
      have impossible := (attempt_none _ _).1 eq (c 0) part.1
      change Option.map (fun v : Fin n → C => (Fin.cons (c 0) v : Fin (n+1) → C)) (run n (keep L adj (c 0)).get _).answer = none at impossible
      simp [hd] at impossible

end MathPapers.Combinatorics.BKWCubicChoiceSearch
