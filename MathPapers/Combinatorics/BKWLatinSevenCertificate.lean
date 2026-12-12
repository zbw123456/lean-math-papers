import MathPapers.Combinatorics.BKWLatinSevenJoin
import Mathlib.Data.List.Perm.Subperm

/-! A certificate contains all 4,110 last-row pairs, once each, identified by
their positions in the independently defined enumeration. Tree search always
checks the requested key. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCertificate

open BKWLatinSevenJoin

structure Witness where
  number : ℕ
  key : ℕ
  sign : Bool
  deriving DecidableEq, Repr, Inhabited

structure Bucket where
  key : ℕ
  positive : List ℕ
  negative : List ℕ
  deriving DecidableEq, Repr, Inhabited

def bucketItems (b : Bucket) : List Witness :=
  b.positive.map (fun n => ⟨n,b.key,false⟩) ++ b.negative.map (fun n => ⟨n,b.key,true⟩)

def bucketMass (b : Bucket) : Tally := (b.positive.length,b.negative.length)

def bucketHas (b : Bucket) (w : Witness) : Bool :=
  b.key == w.key && (if w.sign then b.negative else b.positive).contains w.number

theorem bucket_has_iff (b : Bucket) (w : Witness) : bucketHas b w = true ↔ w ∈ (bucketItems b) := by
  rcases w with ⟨id,key,sg⟩
  cases sg <;> simp [bucketHas,bucketItems,List.mem_map] <;> aesop

inductive Tree where
  | empty
  | node (left : Tree) (entry : Bucket) (right : Tree)
  deriving Inhabited

def treeFind : Tree → ℕ → Option Bucket
  | .empty, _ => none
  | .node l b r, k => if k<b.key then treeFind l k else if b.key<k then treeFind r k else some b

def treeItems : Tree → List Witness
  | .empty => []
  | .node l b r => (treeItems l) ++ (bucketItems b) ++ (treeItems r)

def treeSize : Tree → ℕ
  | .empty => 0
  | .node l b r => (treeSize l) + b.positive.length + b.negative.length + (treeSize r)

def treeSorted : Tree → ℕ → ℕ → Bool
  | .empty, _, _ => true
  | .node l b r, lo, hi =>
    decide (lo ≤ b.key ∧ b.key < hi) && treeSorted l lo b.key && treeSorted r (b.key+1) hi

def treeAccepts (tr : Tree) (w : Witness) : Bool :=
  ((treeFind tr w.key).map (fun b => bucketHas b w)).getD false

theorem tree_accepts_mem (tr : Tree) (w : Witness) (yes : treeAccepts tr w = true) : w ∈ (treeItems tr) := by
  induction tr with
  | empty => simp [treeAccepts,treeFind] at yes
  | node l b r ihl ihr =>
    unfold treeAccepts at yes
    simp only [treeFind] at yes
    by_cases h : w.key < b.key
    · exact List.mem_append_left _ (List.mem_append_left _ (ihl (by simpa only [if_pos h] using yes)))
    · by_cases d : b.key < w.key
      · exact List.mem_append_right _ (ihr (by simpa only [if_neg h,if_pos d] using yes))
      · apply List.mem_append_left
        apply List.mem_append_right
        exact bucket_has_iff b w |>.mp (by simpa [h,d] using yes)

theorem tree_length_items (tr : Tree) : (treeItems tr).length = (treeSize tr) := by
  induction tr with
  | empty => rfl
  | node l b r hl hr => simp [treeItems,treeSize,bucketItems,hl,hr,Nat.add_assoc]

def labelled (start : ℕ) (qs : List Term) : List Witness :=
  (qs.zipIdx start).map fun x => ⟨x.2,x.1.used,lateSign x.1⟩

theorem labelled_nodup (start : ℕ) (qs : List Term) : (labelled start qs).Nodup := by
  apply List.Nodup.of_map Witness.number
  rw [labelled,List.map_map]
  change ((qs.zipIdx start).map Prod.snd).Nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' _

def verifies (t : Tree) (start : ℕ) (qs : List Term) : Bool := (labelled start qs).all (treeAccepts t)

theorem certificate_perm (t : Tree) (qs : List Term) (h : verifies t 0 qs = true)
    (size : (treeSize t) = qs.length) : (labelled 0 qs).Perm (treeItems t) := by
  apply (List.subperm_of_subset (labelled_nodup _ _) (fun w hw =>
    tree_accepts_mem t w ((List.all_eq_true.mp h) w hw))).perm_of_length_le
  simp [tree_length_items,size,labelled]

theorem verifies_cons (tr : Tree) (i : ℕ) (q : Term) (qs : List Term) :
    verifies tr i (q :: qs) = (treeAccepts tr ⟨i,q.used,lateSign q⟩ && verifies tr (i+1) qs) := rfl

theorem verifies_append (tr : Tree) (i : ℕ) (xs ys : List Term) :
    verifies tr i (xs ++ ys) = (verifies tr i xs && verifies tr (i+xs.length) ys) := by
  induction xs generalizing i with
  | nil => simp [verifies,labelled]
  | cons x xs ih => simp [verifies_cons,ih,Bool.and_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end MathPapers.Combinatorics.BKWLatinSevenCertificate
