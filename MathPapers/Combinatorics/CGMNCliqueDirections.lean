import MathPapers.Combinatorics.CGMNOrientationParity
import MathPapers.Combinatorics.CGMNTournament

/-! Edges in a numbered clique partition and independent choices of their directions. -/
namespace MathPapers.Combinatorics.CGMNCliqueDirections

open Finset CGMNTournament AlonTarsi CGMNOrientationParity

variable {b n : ℕ} {k : Fin b → ℕ}

abbrev Edge (k : Fin b → ℕ) := Σ i, Σ x : Fin (k i), {y : Fin (k i) // x < y}

def reference (node : ∀ i, Fin (k i) ↪ Fin n) : Orientation (Fin n) (Edge k) where
  tail e := node e.1 e.2.1
  head e := node e.1 e.2.2.val
  loopless e := (node e.1).injective.ne e.2.2.property.ne

def flips (d : ∀ i, Draw (k i)) : Finset (Edge k) :=
  univ.filter fun e => (d e.1).arc e.2.1 e.2.2.val = false

theorem mem_flips (d : ∀ i, Draw (k i)) (e : Edge k) :
    e ∈ flips d ↔ (d e.1).arc e.2.1 e.2.2.val = false := by simp [flips]

def fromFlips (S : Finset (Edge k)) (i : Fin b) : Draw (k i) where
  arc x y :=
    if h : x < y then decide ((⟨i,x,y,h⟩ : Edge k) ∉ S)
    else if h : y < x then decide ((⟨i,y,x,h⟩ : Edge k) ∈ S) else false
  loop x := by simp
  reverse := by
    intro x y ne
    rcases lt_or_gt_of_ne ne with h | h
    · simp [h,not_lt_of_gt h]
    · simp [h,not_lt_of_gt h]

theorem fromFlips_flips (d : ∀ i, Draw (k i)) : fromFlips (flips d) = d := by
  funext i
  apply Draw.ext
  funext x y
  rcases lt_trichotomy x y with h | rfl | h
  · cases e : (d i).arc x y <;> simp [fromFlips,h,mem_flips,e]
  · simp [fromFlips,(d i).loop]
  · cases e : (d i).arc y x <;> simp [fromFlips,h,not_lt_of_gt h,mem_flips,(d i).reverse h.ne,e]

theorem flips_fromFlips (S : Finset (Edge k)) : flips (fromFlips S) = S := by
  ext ⟨i,x,y,h⟩
  simp [mem_flips,fromFlips,h]

def directionEquiv : (∀ i, Draw (k i)) ≃ Finset (Edge k) :=
  ⟨flips,fromFlips,fromFlips_flips,flips_fromFlips⟩

/-- Each outgoing incidence of v has its own clique number, local tail and local head. -/
def outgoing (node : ∀ i, Fin (k i) ↪ Fin n) (d : ∀ i, Draw (k i)) (v : Fin n) :
    Finset (Σ i, Σ _ : Fin (k i), Fin (k i)) :=
  univ.sigma fun i => univ.sigma fun x => if node i x = v then out (d i) x else ∅

theorem outgoing_card (node : ∀ i, Fin (k i) ↪ Fin n) (d : ∀ i, Draw (k i)) (v : Fin n) :
    (outgoing node d v).card = ∑ i, ∑ x, if node i x = v then degree (d i) x else 0 := by
  simp [outgoing,card_sigma,apply_ite Finset.card,degree]

def orderedPair (d : ∀ i, Draw (k i)) (e : Edge k) : Σ i, Σ _ : Fin (k i), Fin (k i) :=
  if (d e.1).arc e.2.1 e.2.2.val then ⟨e.1,e.2.1,e.2.2.val⟩ else ⟨e.1,e.2.2.val,e.2.1⟩

theorem mem_outgoing (node : ∀ i, Fin (k i) ↪ Fin n) (d : ∀ i, Draw (k i)) (v : Fin n)
    (i : Fin b) (x y : Fin (k i)) :
    ⟨i,x,y⟩ ∈ outgoing node d v ↔ node i x = v ∧ (d i).arc x y = true := by
  by_cases h : node i x = v <;> simp [outgoing,h,out]

theorem score_eq (node : ∀ i, Fin (k i) ↪ Fin n) (d : ∀ i, Draw (k i)) (v : Fin n) :
    score (reference node) (flips d) v = ∑ i, ∑ x, if node i x = v then degree (d i) x else 0 := by
  rw [score_eq_outdegree,← outgoing_card]
  unfold endpointCount
  apply card_bij (fun e _ => orderedPair d e)
  · rintro ⟨i,x,y,h⟩ he
    cases a : (d i).arc x y
    · simp [mem_flips,flippedTail,reference,a] at he
      simp [orderedPair,a,mem_outgoing,he,(d i).reverse h.ne]
    · simp [mem_flips,flippedTail,reference,a] at he
      simp [orderedPair,a,mem_outgoing,he]
  · rintro ⟨i,x,y,h⟩ _ ⟨j,u,w,h'⟩ _ eq
    cases a : (d i).arc x y <;> cases b : (d j).arc u w <;> simp [orderedPair,a,b] at eq
    all_goals rcases eq with ⟨rfl,eq⟩
    all_goals cases eq
    all_goals first | rfl | omega
  · rintro ⟨i,x,y⟩ he
    obtain ⟨hv,a⟩ := (mem_outgoing node d v i x y).mp he
    rcases lt_trichotomy x y with h | rfl | h
    · refine ⟨⟨i,x,y,h⟩,?_,?_⟩ <;> simp [orderedPair,flippedTail,mem_flips,reference,a,hv]
    · simp [(d i).loop] at a
    · have rev : (d i).arc y x = false := by simp [(d i).reverse h.ne',a]
      refine ⟨⟨i,y,x,h⟩,?_,?_⟩ <;> simp [orderedPair,flippedTail,mem_flips,reference,rev,hv]

end MathPapers.Combinatorics.CGMNCliqueDirections
