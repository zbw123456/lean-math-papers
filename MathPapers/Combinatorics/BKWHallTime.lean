import MathPapers.Combinatorics.BKWMatchingTime
import MathPapers.Combinatorics.BKWReferenceTime

/-! Polynomial extraction of the minimal Hall block. Build the destinations once,
compare at most m reachable sets, and recover the winning matching. -/
namespace MathPapers.Combinatorics.BKWHallTime

open BKWReference BKWTightMatching BKWHallBlock BKWMachine BKWMatchingTime BKWReferenceTime
variable {m : ℕ}

def arcRows (S : Finset (Edge m)) :=
  select (indices m) fun e => pay (5*m+5) (decide (e ∈ S))

theorem arcRows_value (S : Finset (Edge m)) : (arcRows S).value.items.toFinset = S := by
  ext; simp [arcRows,select,indices,pay]

def destinationsRows (G : Graph m) (M : Finset (Edge m)) :=
  tabulate m fun e =>
    seq (filterScan M (fun f => pay 5 (decide (G.left.get f = G.left.get e)))) (fun F =>
      pay (8*m+8) (if h : F.Nonempty then G.right.get (F.min' h) else G.right.get e))

theorem destinationsRows_value (G : Graph m) (M : Finset (Edge m)) :
    (destinationsRows G M).value = destinations G M := by
  simp [destinationsRows,tabulate,seq,filterScan,pay,destinations]
  rfl

def reachRows (G : Graph m) (d : Vector ℕ m) (S : Finset (Edge m)) (A : Rows (Edge m) m) (e : Edge m) :=
  seq (pay (m+5) S.card) (fun n =>
    -- The minimum is redundant for an edge subset, and bounds the reusable continuation.
    widen (reach A G.right.get d.get (G.right.get e) (min n m))
      (show _ ≤ 2+m*(stepCap m+1) by gcongr; exact min_le_right _ _))

theorem reachRows_value (G : Graph m) (d : Vector ℕ m) (S : Finset (Edge m))
    (A : Rows (Edge m) m) (h : A.items.toFinset = S) (e : Edge m) :
    (reachRows G d S A e).value.items.toFinset = block G S d e := by
  simp only [reachRows,seq,widen,pay,min_eq_left (size S),reach_value,h,block]

def distinctSize (X : Rows ℕ n) := seq (unique X) fun ys => pay (n+3) ys.items.length

theorem distinctSize_value (X : Rows ℕ n) : (distinctSize X).value = X.items.toFinset.card := by
  simp only [distinctSize,seq,unique,pay]
  have h := List.toFinset_card_of_nodup (List.nodup_dedup X.items)
  have eq : X.items.dedup.toFinset = X.items.toFinset := by ext; simp
  rw [← h,eq]

def scoreRow (G : Graph m) (d : Vector ℕ m) (S : Finset (Edge m)) (A : Rows (Edge m) m) (e : Edge m) :=
  seq (reachRows G d S A e) fun X => seq (distinctSize X) fun count => pay 5 (count*(m+1)+e.val)

def afterRoot (G : Graph m) (S M : Finset (Edge m)) (A : Rows (Edge m) m) (d : Vector ℕ m)
    (q : Option (Edge m)) :=
  match q with
  | none => widen (pay 1 (∅ : Finset (Edge m))) (by omega)
  | some e => seq (reachRows G d S A e) (fun X =>
      filterScan M fun f => seq (pay 3 (G.right.get f)) (member X))

theorem afterRoot_value (G : Graph m) (S M : Finset (Edge m)) (A : Rows (Edge m) m)
    (h : A.items.toFinset = S) (d : Vector ℕ m) (q : Option (Edge m)) :
    (afterRoot G S M A d q).value =
    match q with | none => ∅ | some e => restrictRight G M (block G S d e) := by
  cases q with
  | none => rfl
  | some e =>
    let X := (reachRows G d S A e).value
    have mem (x : ℕ) : x ∈ X.items ↔ x ∈ block G S d e := by
      rw [← reachRows_value G d S A h e,List.mem_toFinset]
    ext f
    simp only [afterRoot,seq,filterScan,Finset.mem_filter,pay,member_true,restrictRight]
    exact and_congr_right (fun _ => mem _)

def selectBlock (G : Graph m) (S M : Finset (Edge m)) (A : Rows (Edge m) m) (d : Vector ℕ m) :=
  seq (minEdge _ M (scoreRow G d S A)) (afterRoot G S M A d)

theorem selectBlock_value (G : Graph m) (S M : Finset (Edge m)) (A : Rows (Edge m) m)
    (h : A.items.toFinset = S) (d : Vector ℕ m) :
    (selectBlock G S M A d).value =
    match leastEdge M (fun e => (block G S d e).card) with
    | none => ∅ | some e => restrictRight G M (block G S d e) := by
  have key : (minEdge _ M (scoreRow G d S A)).value = leastEdge M (fun e => (block G S d e).card) := by
    simp only [minEdge_value,scoreRow,seq,pay,distinctSize_value,reachRows_value _ _ _ _ h,leastEdge,decode]
  simp only [selectBlock,seq,afterRoot_value _ _ _ _ h,key]

def hallRows (G : Graph m) (S : Finset (Edge m)) :=
  seq (tightRows G S) fun M =>
  seq (arcRows S) fun A =>
  seq (destinationsRows G M) (selectBlock G S M A)

theorem hallRows_value (G : Graph m) (S : Finset (Edge m)) : (hallRows G S).value = hallMatching G S := by
  simp only [hallRows,seq,tightRows_value,destinationsRows_value,selectBlock_value _ _ _ _ (arcRows_value S),
    hallMatching,reduceBlock]
  cases leastEdge (tightMatching G S) (fun e => (block G S (destinations G (tightMatching G S)) e).card) <;> rfl

end MathPapers.Combinatorics.BKWHallTime
