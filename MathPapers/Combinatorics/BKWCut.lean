import MathPapers.Combinatorics.BKWMachine
import Mathlib.Data.Finset.Card

/-! A loopless undirected multigraph and a single-vertex-flip cut algorithm. -/
namespace MathPapers.Combinatorics.BKWCut

open BKWMachine

structure Multi (n m : ℕ) where
  first : Vector (Fin n) m
  second : Vector (Fin n) m
  distinct : ∀ e, first.get e ≠ second.get e

variable {n m : ℕ}

def incident (G : Multi n m) (v : Fin n) (e : Fin m) :=
  v = G.first.get e ∨ v = G.second.get e

instance (G : Multi n m) (v e) : Decidable (incident G v e) := inferInstanceAs (Decidable (_ ∨ _))

def touch (G : Multi n m) (e f : Fin m) :=
  incident G (G.first.get e) f ∨ incident G (G.second.get e) f

instance (G : Multi n m) (e f) : Decidable (touch G e f) := inferInstanceAs (Decidable (_ ∨ _))

theorem touch_symm (G : Multi n m) {e f} (h : touch G e f) : touch G f e := by
  unfold touch incident at *
  tauto

def star (G : Multi n m) (v : Fin n) := Finset.univ.filter (incident G v)

def part (G : Multi n m) (F : Vector Bool m) (b : Bool) (v : Fin n) :=
  (star G v).filter fun e => F.get e = b

theorem degree_split (G : Multi n m) (F : Vector Bool m) (v) :
    (part G F true v).card + (part G F false v).card = (star G v).card := by
  simpa [part] using (Finset.filter_card_add_filter_neg_card_eq_card (s := star G v) (fun e => F.get e = true))

def crosses (G : Multi n m) (s : Vector Bool n) (e : Fin m) :=
  s.get (G.first.get e) != s.get (G.second.get e)

def mask (G : Multi n m) (s : Vector Bool n) := Vector.ofFn (crosses G s)

@[simp]
theorem mask_get (G : Multi n m) (s : Vector Bool n) (e) :
    (mask G s).get e = crosses G s e := by simp [mask,Vector.get]

def flip (s : Vector Bool n) (v : Fin n) :=
  Vector.ofFn fun w => if w = v then !s.get w else s.get w

def flipTable (s : Vector Bool n) (v : Fin n) :=
  tabulate n fun w => pay 6 (if w = v then !s.get w else s.get w)

theorem flipTable_value (s : Vector Bool n) (v : Fin n) : (flipTable s v).value = flip s v := rfl

theorem crosses_flip (G : Multi n m) (s : Vector Bool n) (v e) :
    crosses G (flip s v) e = if incident G v e then !crosses G s e else crosses G s e := by
  have get (w) : (flip s v).get w = if w = v then !s.get w else s.get w := by
    simp [flip,Vector.get]
  unfold crosses
  rw [get,get]
  have ne := G.distinct e
  by_cases a : G.first.get e = v <;> by_cases b : G.second.get e = v
  · exact False.elim (ne (a.trans b.symm))
  · rw [if_pos a,if_neg b,if_pos (show incident G v e from Or.inl a.symm)]
    cases s.get (G.first.get e) <;> cases s.get (G.second.get e) <;> rfl
  · rw [if_neg a,if_pos b,if_pos (show incident G v e from Or.inr b.symm)]
    cases s.get (G.first.get e) <;> cases s.get (G.second.get e) <;> rfl
  · rw [if_neg a,if_neg b,if_neg (show ¬incident G v e from fun h =>
        h.elim (fun h => a h.symm) (fun h => b h.symm))]


def cutEdges (G : Multi n m) (s : Vector Bool n) := Finset.univ.filter fun e => crosses G s e = true

theorem flip_gain (G : Multi n m) (s : Vector Bool n) (v)
    (bad : (part G (mask G s) true v).card < (part G (mask G s) false v).card) :
    (cutEdges G s).card < (cutEdges G (flip s v)).card := by
  let far := (cutEdges G s).filter fun e => ¬incident G v e
  have partition (t : Vector Bool n) :
      (cutEdges G t).card = (part G (mask G t) true v).card +
        ((cutEdges G t).filter fun e => ¬incident G v e).card := by
    have eq : (cutEdges G t).filter (incident G v) = part G (mask G t) true v := by
      ext; simp [cutEdges,part,star,and_comm]
    rw [← eq,Finset.filter_card_add_filter_neg_card_eq_card]
  have same : ((cutEdges G (flip s v)).filter fun e => ¬incident G v e) = far := by
    ext e
    by_cases h : incident G v e <;> simp [far,cutEdges,crosses_flip,h]
  have swapped : part G (mask G (flip s v)) true v = part G (mask G s) false v := by
    ext e
    by_cases h : incident G v e <;> simp [part,star,crosses_flip,h]
  rw [partition s,partition (flip s v),same,swapped]
  exact Nat.add_lt_add_right bad _

/-- Count a filtered edge table with an explicit charge for materialising its indices
and reading the length of the filtered list. -/
def countAt (G : Multi n m) (s : Vector Bool n) (b : Bool) (v : Fin n) :=
  seq (pay (m+2) (indices m)) fun ids =>
  seq (select ids (fun e => pay 12 (decide (incident G v e ∧ crosses G s e = b)))) fun hits =>
  pay (m+2) hits.items.length

theorem countAt_value (G : Multi n m) (s : Vector Bool n) (b v) :
    (countAt G s b v).value = (part G (mask G s) b v).card := by
  let p := fun e => decide (incident G v e ∧ crosses G s e = b)
  change ((List.finRange m).filter p).length = _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)]
  congr 1
  ext e
  simp [p,part,star]

def badRows (G : Multi n m) (s : Vector Bool n) :=
  seq (pay (n+2) (indices n)) fun vs => select vs fun v =>
  seq (countAt G s true v) fun c => seq (countAt G s false v) fun h => pay 2 (decide (c < h))

theorem badRows_mem (G : Multi n m) (s : Vector Bool n) (v) :
    v ∈ (badRows G s).value.items ↔ (part G (mask G s) true v).card < (part G (mask G s) false v).card := by
  change v ∈ (List.finRange n).filter _ ↔ _
  simp only [List.mem_filter,List.mem_finRange,true_and]
  change decide ((countAt G s true v).value < (countAt G s false v).value) = true ↔ _
  simp [countAt_value]

def flipCap (n m : ℕ) := 200*(n+1)*(m+1)

def improve (G : Multi n m) : (k : ℕ) → Vector Bool n → Work (2+k*flipCap n m) (Vector Bool n)
  | 0, s => widen (pay 2 s) (by simp)
  | k+1, s =>
    seq (badRows G s) (fun vs =>
      match vs.items.head? with
      | none => widen (pay 2 s) (show 2 ≤ scanBound n 6+(2+k*flipCap n m)+1 by omega)
      | some v => seq (flipTable s v) (improve G k))
    |> fun w => widen w (by unfold flipCap scanBound; rw [Nat.succ_mul]; ring_nf; omega)

def balanced (G : Multi n m) (s : Vector Bool n) :=
  ∀ v, (part G (mask G s) false v).card ≤ (part G (mask G s) true v).card

theorem improve_correct (G : Multi n m) (k) (s : Vector Bool n) (fuel : m < (cutEdges G s).card + k) :
    balanced G (improve G k s).value := by
  induction k generalizing s with
  | zero =>
    have bound : (cutEdges G s).card ≤ m := (cutEdges G s).card_le_univ.trans_eq (Fintype.card_fin m)
    omega
  | succ k ih =>
    cases h : (badRows G s).value.items.head? with
    | none =>
      have empty := List.head?_eq_none_iff.mp h
      have eq : (improve G (k+1) s).value = s := by simp [improve,widen,seq,pay,h,flipTable_value]
      rw [eq]
      intro v
      by_contra! contra
      have := (badRows_mem G s v).2 contra
      simp [empty] at this
    | some v =>
      have mem := List.mem_of_mem_head? (show v ∈ (badRows G s).value.items.head? by simp [h])
      have gain := flip_gain G s v ((badRows_mem G s v).1 mem)
      have eq : (improve G (k+1) s).value = (improve G k (flip s v)).value := by
        simp [improve,widen,seq,pay,h,flipTable_value]
      rw [eq]
      exact ih _ (by omega)

def greedyCut (G : Multi n m) :=
  seq (pay (n+2) (Vector.replicate n false)) (improve G (m+1))

theorem greedyCut_correct (G : Multi n m) : balanced G (greedyCut G).value :=
  improve_correct G (m+1) _ (by omega)

end MathPapers.Combinatorics.BKWCut
