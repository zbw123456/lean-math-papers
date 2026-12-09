import MathPapers.Combinatorics.BKWLocalRank
import MathPapers.Combinatorics.BKWMachine

/-! Sequential finite-set scans for the Hall block. Filtering charges every predicate.
An image additionally reserves one linear duplicate test per candidate key. The
word model counts equality, integer comparison, arithmetic and array access. -/
namespace MathPapers.Combinatorics.BKWMatchingTime

open BKWReference BKWTightMatching BKWLocalRank BKWMachine
variable {m : ℕ}

theorem size (S : Finset (Edge m)) : S.card ≤ m := by simpa using S.card_le_univ

theorem charges_le {α β : Type*} (S : Finset α) (n k overhead : ℕ) (h : S.card ≤ n)
    (p : α → Work k β) : 1 + ∑ e ∈ S, ((p e).clock () + overhead) ≤ 1+n*(k+overhead) := by
  have cmp := Finset.sum_le_sum (s := S) (fun e _ => Nat.add_le_add_right (p e).bounded overhead)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at cmp
  exact Nat.add_le_add_left (cmp.trans (Nat.mul_le_mul_right _ h)) 1

def filterScan (S : Finset (Edge m)) (p : Edge m → Work k Bool) : Work (scanBound m k) (Finset (Edge m)) :=
  ⟨S.filter (fun e => (p e).value),fun _ => 1 + ∑ e ∈ S, ((p e).clock () + 4),
    charges_le S m k 4 (size S) p⟩

def imageScan (S : Finset (Edge m)) (p : Edge m → Work k ℕ) :
    Work (1+m*(k+(6*m+8))) (Finset ℕ) :=
  ⟨S.image (fun e => (p e).value),fun _ => 1 + ∑ e ∈ S, ((p e).clock () + (6*m+8)),
    charges_le S m k _ (size S) p⟩

def minimumKey (n : ℕ) (S : Finset ℕ) (h : S.card ≤ n) : Work (scanBound n 4) (Option ℕ) :=
  ⟨if hs : S.Nonempty then some (S.min' hs) else none, fun _ => 1+S.card*8,
    by exact Nat.add_le_add_left (Nat.mul_le_mul_right 8 h) 1⟩

def decode (m k : ℕ) : Option (Edge m) :=
  if h : k % (m+1) < m then some ⟨_,h⟩ else none

/-- Charge one sequential scan of the stored keys for a membership test. -/
def keyMember (s : Finset ℕ) (n : ℕ) (h : s.card ≤ n) (x : ℕ) : Work (5*n+8) Bool :=
  ⟨decide (x ∈ s),fun _ => 5*s.card+8,Nat.add_le_add_right (Nat.mul_le_mul_left 5 h) 8⟩

def freeRows (G : Graph m) (S : Finset (Edge m)) (a : State m) :=
  let keys := imageScan a.edges (fun e => pay 2 (G.right.get e))
  let used := keys.value
  let hc : used.card ≤ m := Finset.card_image_le.trans (size a.edges)
  let available := filterScan S (fun e => seq (keyMember used m hc (G.right.get e)) (fun b => pay 1 (!b)))
  -- Retain the intermediate set so its cardinality proof is erased at execution.
  (⟨available.value,fun _ => keys.clock () + available.clock () + 1,
    Nat.add_le_add_right (Nat.add_le_add keys.bounded available.bounded) 1⟩ :
    Work (_+_+1) (Finset (Edge m)))

theorem freeRows_value (G : Graph m) (S : Finset (Edge m)) (a : State m) :
    (freeRows G S a).value = free G S a := by
  ext; simp [freeRows,free,covers,shore,filterScan,imageScan,seq,pay,keyMember]

def minEdge (n : ℕ) (A : Finset (Edge m)) (p : Edge m → Work n ℕ) :=
  let keys := imageScan A p
  let smallest := minimumKey m keys.value (Finset.card_image_le.trans (size A))
  let decoded := seq smallest (fun q => pay 8 (q.bind (decode m)))
  (⟨decoded.value,fun _ => keys.clock () + decoded.clock () + 1,
    Nat.add_le_add_right (Nat.add_le_add keys.bounded decoded.bounded) 1⟩ :
    Work (_+_+1) (Option (Edge m)))

theorem minEdge_value (A : Finset (Edge m)) (p : Edge m → Work n ℕ) :
    (minEdge n A p).value =
    let keys := A.image (fun e => (p e).value)
    if h : keys.Nonempty then decode m (keys.min' h) else none := by
  simp only [minEdge,minimumKey,imageScan,seq,pay]
  split <;> rfl

def candidateRows (G : Graph m) (S : Finset (Edge m)) (a : State m) :=
  seq (freeRows G S a) (fun available => minEdge 8 available (fun e => pay 8 (a.price.get e*(m+1)+e.val)))

theorem candidateRows_value (G : Graph m) (S : Finset (Edge m)) (a : State m) :
    (candidateRows G S a).value = candidate G S a := by
  simp only [candidateRows,seq,freeRows_value,minEdge_value,pay]
  rfl

def bidRows (G : Graph m) (a : State m) (e : Edge m) :=
  seq (filterScan a.edges fun f => pay 5 (decide (G.left.get f ≠ G.left.get e))) fun keep =>
  seq (pay (5*m+8) (insert e keep)) fun chosen =>
  seq (tabulate m fun f => pay 9 (a.price.get f + if G.left.get f = G.left.get e then 1 else 0))
    fun price => pay 2 (State.mk chosen price)

theorem bidRows_value (G : Graph m) (a : State m) (e : Edge m) :
    (bidRows G a e).value = bid G a e := by
  simp [bidRows,bid,seq,pay,filterScan,tabulate]

def highRows (S : Finset (Edge m)) (a : State m) :=
  seq (filterScan S fun e => pay 4 (decide (m < a.price.get e))) fun large => pay 2 (decide large.Nonempty)

theorem highRows_value (S : Finset (Edge m)) (a : State m) :
    (highRows S a).value = decide ((S.filter (fun e => m < a.price.get e)).Nonempty) := by
  simp [highRows,filterScan,seq,pay]

def bidCap (m : ℕ) := 200*(m+1)^2

def advance (G : Graph m) (a : State m) (go : State m → Work k (State m)) :
    Option (Edge m) → Work (scanBound m 5+(5*m+8+(scanBound m 9+2+1)+1)+1+k+1) (State m)
  | none => widen (pay 2 a) (by unfold scanBound; omega)
  | some e => seq (bidRows G a e) go

theorem advance_value (G : Graph m) (a : State m) (go : State m → Work k (State m)) (q) :
    (advance G a go q).value = match q with | none => a | some e => (go (bid G a e)).value := by
  cases q <;> simp only [advance,widen,pay,seq,bidRows_value]

def auctionRows (G : Graph m) (S : Finset (Edge m)) : (n : ℕ) → State m →
    Work (2+n*bidCap m) (State m)
  | 0, a => widen (pay 2 a) (by simp)
  | n+1, a =>
    seq (highRows S a) (fun high =>
      if high then widen (pay 2 a) (by omega)
      else seq (candidateRows G S a) (advance G a (auctionRows G S n)))
    |> fun w => widen w (by rw [Nat.succ_mul]; unfold bidCap scanBound; ring_nf; omega)

theorem auctionRows_value (G : Graph m) (S : Finset (Edge m)) (n) (a : State m) :
    (auctionRows G S n a).value = auction G S n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [auctionRows,auction,widen,seq,highRows_value,decide_eq_true_eq]
    split
    · rfl
    · simp only [advance_value,candidateRows_value]
      cases candidate G S a <;> simp only [ih]

def gapCap (m : ℕ) := 200*(m+1)^2

/-- Each of at most m candidate prices searches a table of at most m occupied keys. -/
def gapRows (S : Finset (Edge m)) (a : State m) :=
  seq (imageScan S (fun e => pay 2 (a.price.get e))) fun occupied =>
  seq (pay (8*(m+1)) ((Finset.range (m+1)).erase 0)) fun domain =>
  pay (1+(m+1)*(6*m+8)) (domain \ occupied)

theorem gapRows_value (S : Finset (Edge m)) (a : State m) : (gapRows S a).value = gap S a := rfl

def extractRows (S : Finset (Edge m)) (a : State m) : Work (gapCap m) (Finset (Edge m)) :=
  seq (highRows S a) (fun high =>
    if high then seq (gapRows S a) (fun gaps =>
      seq (pay (scanBound m 4) (if h : gaps.Nonempty then some (gaps.min' h) else none)) (fun key =>
        match key with
        | some t => filterScan a.edges fun f => pay 4 (decide (t < a.price.get f))
        | none => widen (pay 1 ∅) (by unfold scanBound; omega)))
    else widen (pay 1 a.edges) (by omega))
  |> fun w => widen w (by unfold gapCap scanBound; ring_nf; omega)

theorem extractRows_value (S : Finset (Edge m)) (a : State m) :
    (extractRows S a).value = extract S a := by
  simp only [extractRows,extract,seq,widen,pay,highRows_value,decide_eq_true_eq,gapRows_value]
  split <;> rename_i hh
  · split <;> simp [above,filterScan,pay,widen]
  · rfl

def tightRows (G : Graph m) (S : Finset (Edge m)) :=
  seq (pay (m+8) (initial m)) fun a =>
  seq (auctionRows G S (m*m+1) a) (extractRows S)

theorem tightRows_value (G : Graph m) (S : Finset (Edge m)) :
    (tightRows G S).value = tightMatching G S := by
  simp only [tightRows,seq,pay,extractRows_value,auctionRows_value,tightMatching]

end MathPapers.Combinatorics.BKWMatchingTime
