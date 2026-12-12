import MathPapers.Combinatorics.JMSBoundTheorem

/-! Halfedge greedy step. Earlier halfedges at the host are the only extra blockers. -/
namespace MathPapers.Combinatorics.JMSHalfAvailable
open Finset BKWCut BKWVariableLists JMSBoundSpokes
variable {n m h : ℕ}

def earlier (host : Fin h → Fin n) (i : Fin h) := (fan host (host i)).filter fun j => j < i

theorem room (host : Fin h → Fin n) (i : Fin h) :
    (earlier host i).card + 1 ≤ (fan host (host i)).card := by
  apply card_lt_card
  refine ⟨filter_subset ..,fun bad => ?_⟩
  have self : i ∈ fan host (host i) := by simp [fan]
  exact lt_irrefl i (mem_filter.mp (bad self)).2

variable (G : Multi n m) (host : Fin h → Fin n) (H : Input h ℕ)
  (v : Vector ℕ n) (c : Vector ℕ m)

def blocked (a : Vector ℕ h) (i : Fin h) :=
  insert (v.get (host i)) (((BKWCut.star G (host i)).image c.get) ∪ ((earlier host i).image a.get))

def next (a : Vector ℕ h) (i : Fin h) :=
  let B := blocked G host v c a i
  ((H.get i).find? fun x => decide (x ∉ B)).getD 0

def Enough (H : Input h ℕ) := ∀ i, 4 ≤ (H.get i).toFinset.card

theorem count (cap : Subcubic G host) (a : Vector ℕ h) (i : Fin h) :
    (blocked G host v c a i).card ≤ 3 := by
  have small : (blocked G host v c a i).card ≤
      (BKWCut.star G (host i)).card + (earlier host i).card + 1 :=
    (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)))
  have := room host i
  have := cap (host i)
  omega

theorem allowed (cap : Subcubic G host) (enough : Enough H) (a : Vector ℕ h) (i : Fin h) :
    next G host H v c a i ∈ H.get i ∧ next G host H v c a i ∉ blocked G host v c a i := by
  let B := blocked G host v c a i
  have big := enough i
  have low := count G host v c cap a i
  have miss : ¬ (H.get i).toFinset ⊆ B :=
    fun sub => by have le := (card_le_card sub).trans low; omega
  obtain ⟨x,hx,hb⟩ := not_subset.mp miss
  change ((H.get i).find? (fun x => decide (x ∉ B))).getD 0 ∈ H.get i ∧
    ((H.get i).find? (fun x => decide (x ∉ B))).getD 0 ∉ B
  cases eq : (H.get i).find? (fun x => decide (x ∉ B)) with
  | none => exact (List.find?_eq_none.mp eq x (List.mem_toFinset.mp hx) (decide_eq_true hb)).elim
  | some y =>
    have test := List.find?_some eq
    exact ⟨List.mem_of_find?_eq_some eq,of_decide_eq_true test⟩

end MathPapers.Combinatorics.JMSHalfAvailable
