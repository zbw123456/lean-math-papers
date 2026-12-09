import MathPapers.Combinatorics.BKWHallTime

/-! The matching, removal and signed rank assignments in the edge induction
use one sequential computation. Every recursive level removes a nonempty matching. -/
namespace MathPapers.Combinatorics.BKWRankTime

open BKWReference BKWTightMatching BKWHallBlock BKWLocalRank BKWMachine BKWMatchingTime BKWHallTime
variable {m : ℕ}

def balanceRows (G : Graph m) (S : Finset (Edge m)) :=
  seq (imageScan S (fun e => pay 2 (G.left.get e))) fun left =>
  seq (imageScan S (fun e => pay 2 (G.right.get e))) fun right =>
    pay (4*m+6) (decide (left.card ≤ right.card))

theorem balanceRows_value (G : Graph m) (S : Finset (Edge m)) :
    (balanceRows G S).value = balanced G S := rfl

/-- Each lookup in an edge set scans at most the number of input edges. -/
def edgeMember (S : Finset (Edge m)) (e : Edge m) : Work (5*m+5) Bool :=
  ⟨decide (e ∈ S),fun _ => 5*S.card+5,Nat.add_le_add_right (Nat.mul_le_mul_left 5 (size S)) 5⟩

def remove (S M : Finset (Edge m)) :=
  filterScan S fun e => seq (edgeMember M e) fun b => pay 1 (!b)

theorem remove_value (S M : Finset (Edge m)) : (remove S M).value = S \ M := by
  ext; simp [remove,filterScan,edgeMember,pay,seq]

def setRank (M : Finset (Edge m)) (r : Vector ℤ m) (n : ℕ) :=
  tabulate m fun e => seq (edgeMember M e) fun b => pay 4 (if b then (n : ℤ)+1 else r.get e)

theorem setRank_value (M : Finset (Edge m)) (r : Vector ℤ m) (n : ℕ) :
    (setRank M r n).value = highest M r n := by simp [setRank,tabulate,seq,edgeMember,pay,highest]

def restoreRows (b : Bool) (r : Vector ℤ m) : Work (scanBound m 4) (Vector ℤ m) :=
  if b then widen (pay 1 r) (by unfold scanBound; omega) else tabulate m fun e => pay 4 (-r.get e)

theorem restoreRows_value (b : Bool) (r : Vector ℤ m) :
    (restoreRows b r).value = if b then r else negate r := by cases b <;> rfl

def layerCap (m : ℕ) := 4000*(m+1)^4

def layer (G : Graph m) (S : Finset (Edge m)) (n : ℕ)
    (go : Graph m → Finset (Edge m) → Work k (Vector ℤ m)) :
    Work (k+layerCap m) (Vector ℤ m) :=
  seq (balanceRows G S) (fun b =>
    let H := if b then G else transpose G
    seq (hallRows H S) fun M =>
    seq (remove S M) fun T =>
    seq (go H T) fun r =>
    seq (setRank M r n) (restoreRows b))
  |> fun w => widen w (by unfold layerCap bidCap gapCap BKWReferenceTime.stepCap scanBound; ring_nf; omega)

theorem layer_value (G : Graph m) (S : Finset (Edge m)) (n : ℕ)
    (go : Graph m → Finset (Edge m) → Work k (Vector ℤ m)) :
    (layer G S n go).value =
    let H := orient G S
    let M := hallMatching H S
    restore G S (highest M (go H (S \ M)).value n) := by
  simp only [layer,widen,seq,balanceRows_value,hallRows_value,remove_value,setRank_value,restoreRows_value,
    restore,orient]

def rankRows : (n : ℕ) → Graph m → Finset (Edge m) →
    Work ((m+6)+n*(layerCap m+4)) (Vector ℤ m)
  | 0, _, _ => widen (pay (m+6) (Vector.replicate m 0)) (by simp)
  | n+1, G, S =>
    seq (pay 2 (decide S.Nonempty)) (fun live => if live then layer G S n (rankRows n)
      else widen (pay (m+6) (Vector.replicate m 0)) (by omega))
    |> fun w => widen w (by rw [Nat.succ_mul]; omega)

theorem rankRows_value (n : ℕ) (G : Graph m) (S : Finset (Edge m)) :
    (rankRows n G S).value = ranks n G S := by
  induction n generalizing G S with
  | zero => rfl
  | succ n ih =>
    simp only [rankRows,ranks,seq,widen,pay,decide_eq_true_eq]
    split <;> simp only [layer_value,ih,widen,pay]

end MathPapers.Combinatorics.BKWRankTime
