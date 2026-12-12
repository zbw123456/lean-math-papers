import MathPapers.Combinatorics.BKWSupportLists

/-! A component off the centre has two shore balances, one with
parallel rows counted and one with distinct neighbours counted. -/
namespace MathPapers.Combinatorics.BKWBouquetBalance
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWSectionSeven
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

def mult (G : Multi n m) (x y : Fin n) :=
  ∑ e : Fin m, if G.first.get e=x ∧ G.second.get e=y ∨ G.first.get e=y ∧ G.second.get e=x then 1 else 0

def simpleWeight (G : Multi n m) (x y : Fin n) := if linked G x y then 1 else 0

def describes (G : Multi n m) (w : Fin n → Fin n → ℕ) :=
  (∀ x y, w x y=w y x) ∧ ∀ x y, 0<w x y ↔ linked G x y

theorem mult_ok (G : Multi n m) : describes G (mult G) := by
  constructor
  · intro x y
    unfold mult
    exact sum_congr rfl fun e _ => by simp only [or_comm]
  intro x y
  unfold mult
  rw [← card_filter,card_pos]
  simp [linked,Finset.Nonempty]

theorem simple_ok (G : Multi n m) : describes G (simpleWeight G) := by
  constructor
  · intro x y
    have eq : linked G x y ↔ linked G y x := ⟨BKWVertexGraph.swap G,BKWVertexGraph.swap G⟩
    simp [simpleWeight,eq]
  · intro x y
    by_cases h : linked G x y <;> simp [simpleWeight,h]

theorem mult_degree (G : Multi n m) (x : Fin n) : ∑ y, mult G x y=(star G x).card := by
  unfold mult
  rw [sum_comm]
  simp only [BKWCut.star,card_filter]
  apply sum_congr rfl
  intro e _
  by_cases a : G.first.get e=x
  · have b : G.second.get e≠x := fun h => G.distinct e (a.trans h.symm)
    simp [incident,b,a]
  by_cases b : G.second.get e=x
  · simp [incident,a,b]
  simp [incident,a,b,Ne.symm a,Ne.symm b]

theorem simple_degree (G : Multi n m) (x : Fin n) :
    ∑ y, simpleWeight G x y=(nbr G univ x).card := by
  simp only [simpleWeight,nbr,card_filter]

def same (s : Fin n → Bool) (z : Fin n) (D : Nodes n) := D.filter (fun x => s x=s z)

def opp (s : Fin n → Bool) (z : Fin n) (D : Nodes n) := D.filter (fun x => s x≠s z)

def isolated (G : Multi n m) (z : Fin n) (D : Nodes n) :=
  z∉D ∧ ∀ x∈D, ∀ y, y≠z → linked G x y → y∈D

theorem balance (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (z : Fin n) (D : Nodes n) (iso : isolated G z D)
    (w : Fin n → Fin n → ℕ) (desc : describes G w)
    (d : ℕ) (full : ∀ x∈D, ∑ y, w x y=d) :
    (opp s z D).card*d=(same s z D).card*d+∑ y∈opp s z D, w z y := by
  let A := same s z D
  let B := opp s z D
  have sx (x) (hx : x∈A) : ∑ y∈B, w x y=d := by
    obtain ⟨inD,col⟩ := mem_filter.mp hx
    rw [← full x inD]
    refine sum_subset (subset_univ B) ?_
    intro y _ out
    by_contra bad
    have adj := (desc.2 x y).mp (Nat.pos_of_ne_zero bad)
    have ne : s y≠s z := fun eq => bp x (mem_univ _) y (mem_univ _) adj (col.trans eq.symm)
    exact out (mem_filter.mpr ⟨iso.2 x inD y (fun e => ne (congrArg s e)) adj,ne⟩)
  have sy (y) (hy : y∈B) : (∑ x∈A, w y x)+w y z=d := by
    obtain ⟨inD,col⟩ := mem_filter.mp hy
    have za : z∉A := fun h => iso.1 (mem_filter.mp h).1
    rw [← full y inD,add_comm,← sum_insert za]
    refine sum_subset (subset_univ _) ?_
    intro x _ out
    by_contra bad
    have adj := (desc.2 y x).mp (Nat.pos_of_ne_zero bad)
    have ne := bp y (mem_univ _) x (mem_univ _) adj
    have eq : s x=s z := by
      exact (by decide : ∀ a b c : Bool, a≠b → a≠c → b=c) _ _ _ ne col
    have xz : x≠z := fun h => out (mem_insert.mpr (.inl h))
    exact out (mem_insert.mpr (.inr (mem_filter.mpr ⟨iso.2 y inD x xz adj,eq⟩)))
  calc
    B.card*d = ∑ _y∈B, d := by simp
    _ = ∑ y∈B, ((∑ x∈A, w x y)+w z y) := sum_congr rfl fun y hy => by
      simpa only [desc.1 y] using (sy y hy).symm
    _ = (∑ x∈A, ∑ y∈B, w x y)+∑ y∈B, w z y := by rw [sum_add_distrib,sum_comm]
    _ = A.card*d+∑ y∈B, w z y := by rw [sum_congr rfl sx]; simp

end MathPapers.Combinatorics.BKWBouquetBalance
