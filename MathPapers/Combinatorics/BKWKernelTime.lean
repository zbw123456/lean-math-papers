import MathPapers.Combinatorics.BKWReferenceTime
import MathPapers.Combinatorics.BKWKernel

/-! Sequential implementation of the absorbing matching. Both candidate comparisons and
the removal of a losing edge are explicit scans of bounded edge lists. -/
namespace MathPapers.Combinatorics.BKWKernelTime

open BKWMachine BKWReference BKWReferenceTime BKWKernel

variable {m : ℕ} {α : Type*} [LinearOrder α]

def proposeRows (G : Graph m) (r : Vector α m) (S : Rows (Edge m) m) :=
  select S fun e => seq (anyRow S fun f =>
    pay 9 (decide (G.left.get f = G.left.get e ∧ r.get f < r.get e))) fun hit => pay 1 (!hit)

def loserRows (G : Graph m) (r : Vector α m) (P : Rows (Edge m) m) :=
  select P fun e => anyRow P fun f =>
    pay 9 (decide (G.right.get e = G.right.get f ∧ r.get e < r.get f))

def eraseRow (S : Rows (Edge m) m) (e : Edge m) := select S fun f => pay 2 (decide (f ≠ e))

theorem proposeRows_value (G : Graph m) (r : Vector α m) (S : Rows (Edge m) m) :
    (proposeRows G r S).value.items.toFinset = proposals G r S.items.toFinset := by
  ext; simp [proposeRows,proposals,select,seq,anyRow,pay,not_exists,and_imp]

theorem loserRows_value (G : Graph m) (r : Vector α m) (P : Rows (Edge m) m) :
    (loserRows G r P).value.items.toFinset = losers G r P.items.toFinset := by
  ext; simp [loserRows,losers,select,anyRow,pay,and_assoc]

theorem eraseRow_value (S : Rows (Edge m) m) (e : Edge m) :
    (eraseRow S e).value.items.toFinset = S.items.toFinset.erase e := by
  ext; simp [eraseRow,select,pay,and_comm]

def kernelStepCap (m : ℕ) := 100*(m+1)^2

def afterProposal (S P : Rows (Edge m) m) (go : Rows (Edge m) m → Work k (Rows (Edge m) m)) :
    Option (Edge m) → Work (scanBound m 2+k+1) (Rows (Edge m) m)
  | none => widen (pay 1 P) (by omega)
  | some e => seq (eraseRow S e) go

theorem afterProposal_value (S P : Rows (Edge m) m) (go : Rows (Edge m) m → Work k (Rows (Edge m) m))
    (q : Option (Edge m)) : (afterProposal S P go q).value =
    match q with | none => P | some e => (go (eraseRow S e).value).value := by
  cases q <;> rfl

def matchRows (G : Graph m) (r : Vector α m) : (n : ℕ) → Rows (Edge m) m →
    Work (2+n*kernelStepCap m) (Rows (Edge m) m)
  | 0, _ => widen (pay 2 (nullRows m)) (by simp)
  | n+1, S =>
    seq (proposeRows G r S) (fun P =>
      seq (loserRows G r P) (fun D =>
        seq (minimum D) (afterProposal S P (matchRows G r n))))
    |> fun x => widen x (by rw [Nat.succ_mul]; unfold kernelStepCap scanBound; ring_nf; omega)

theorem matchRows_step (G : Graph m) (r : Vector α m) (n) (S : Rows (Edge m) m) :
    (matchRows G r (n+1) S).value =
    let P := (proposeRows G r S).value
    match (loserRows G r P).value.items.min? with
    | none => P
    | some e => (matchRows G r n (eraseRow S e).value).value := by
  simp only [matchRows,widen,seq,minimum,afterProposal_value]

theorem min_transport {α : Type*} [LinearOrder α] [DecidableEq α] (xs : List α) (F : Finset α)
    (eq : xs.toFinset = F) (hn : F.Nonempty) : xs.min? = some (F.min' hn) := by
  subst F
  exact minimum_spec xs hn

theorem matchRows_value (G : Graph m) (r : Vector α m) (n) (S : Rows (Edge m) m) :
    (matchRows G r n S).value.items.toFinset = kernel G r n S.items.toFinset := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    let P := (proposeRows G r S).value
    let D := (loserRows G r P).value
    let F := losers G r (proposals G r S.items.toFinset)
    have peq : P.items.toFinset = proposals G r S.items.toFinset := proposeRows_value _ _ _
    have deq : D.items.toFinset = F :=
      (loserRows_value G r P).trans (congrArg (losers G r) peq)
    rw [matchRows_step]
    change (match D.items.min? with
      | none => P | some e => (matchRows G r n (eraseRow S e).value).value).items.toFinset = _
    by_cases h : F.Nonempty
    · have hmin := min_transport D.items F deq h
      rw [hmin]
      change (matchRows G r n (eraseRow S (F.min' h)).value).value.items.toFinset = _
      rw [ih,eraseRow_value,kernel,dif_pos h]
    · have hempty : D.items = [] := by
        have hn : ¬ D.items.toFinset.Nonempty := fun hh => h (deq ▸ hh)
        simpa using hn
      have hmin : D.items.min? = none := List.min?_eq_none_iff.mpr hempty
      rw [hmin,kernel,dif_neg h]
      exact peq

end MathPapers.Combinatorics.BKWKernelTime
