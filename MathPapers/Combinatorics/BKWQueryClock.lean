import MathPapers.Combinatorics.BKWFactorSearch
import MathPapers.Combinatorics.BKWMatchingWire
import MathPapers.Combinatorics.BKWSixEvenTime

/-! Scan accounting for the self-reduction. The parameter t is a bound on
one actual matching machine call at the maximum encoded query length. -/
set_option maxRecDepth 4096
namespace MathPapers.Combinatorics.BKWQueryClock
open BKWMatchingInterface BKWMatchingSearch BKWFactorSearch BKWMachine BKWVertexClock BKWSixClock BKWCut
variable {n m q : ℕ}

theorem flat_bound {xs : List α} {f : α → List β} {k} (h : ∀ a ∈ xs, (f a).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have := h a (List.mem_cons_self ..)
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem rows_bound (G : Multi n m) : (rows G).length ≤ (m*2+n*2)^2 := by
  apply (List.length_filter_le ..).trans
  unfold pairs
  simpa only [List.length_finRange,pow_two] using (flat_bound (xs := List.finRange (m*2+n*2))
    (fun i _ => (List.length_filterMap_le (fun j => if h : i < j then some (⟨(i,j),h⟩ : Pair _) else none) _).trans_eq List.length_finRange))

def ticks (q t : ℕ) := (q+1)*(4*phase q+t+10)

def queryM (d : Decision) (q t) {n} (keep : List (Pair n)) :
    Meter (2*phase q+t+2) (d n keep) :=
  -- Build the packet once. The receiver's bit-machine bound is charged separately.
  up (bindM (scan q (BKWMatchingWire.encode n keep)) (fun _ => bindM (charge t (d n keep)) (fun ans => scan q ans))) (by omega)

def pruningM (d : Decision) (q t) (todo keep : List (Pair n)) :
    Meter ((todo.length+1)*(4*phase q+t+10)) (prune d todo keep) := by
  induction todo generalizing keep with
  | nil => exact up (charge 1 keep) (by simp)
  | cons e es ih =>
    let drop := keep.filter (· != e)
    let test := bindM (scan q drop) (queryM d q t)
    let step := bindM test (fun b => ih (if b then drop else keep))
    exact up step (by simp only [List.length_cons]; ring_nf; omega)

def factorM (d : Decision) (G : Multi n m) (q t) (lim : (m*2+n*2)^2 ≤ q) :
    Meter (ticks q t+2*phase q+2) (BKWFactorSearch.factor d G) := by
  let L : {ls : List (Pair (m*2+n*2)) // ls.length ≤ q} := ⟨rows G,(rows_bound G).trans lim⟩
  let start := bindM (scan q L) fun ls =>
    up (pruningM d q t ls.val ls.val) (Nat.mul_le_mul_right _ (Nat.add_le_add_right ls.property 1))
  let a := numbered n m
  exact up (bindM start (fun kept => scan q (BKWTuttePorts.extract (fun x => a.symm (partner kept (a x)))))) (by unfold ticks; omega)

theorem prune_width (d : Decision) (todo keep : List (Pair n)) : (prune d todo keep).length ≤ keep.length := by
  induction todo generalizing keep with
  | nil => rfl
  | cons e es ih =>
    simp only [prune]
    split <;> first | exact (ih _).trans (List.length_filter_le ..) | exact ih _

/-- All calls, even with arbitrary answers, fit in the original rectangle. -/
def boundedCalls (q : ℕ) (d : Decision) : List (Pair n) → List (Pair n) → Prop
  | [],_ => True
  | e::es,keep =>
    let drop := keep.filter (· != e)
    (BKWMatchingWire.encode n drop).length ≤ 16*(2*q+2)^2 ∧
      boundedCalls q d es (if d n drop then drop else keep)

theorem calls_fit (d : Decision) {q} (hn : n ≤ q) (todo keep : List (Pair n)) (hk : keep.length ≤ q) :
    boundedCalls q d todo keep := by
  induction todo generalizing keep with
  | nil => trivial
  | cons e es ih =>
    let drop := keep.filter (· != e)
    have le : drop.length ≤ q := (List.length_filter_le ..).trans hk
    refine ⟨(BKWMatchingWire.encoded_size n drop).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),?_⟩
    split <;> exact ih _ (by assumption)

end MathPapers.Combinatorics.BKWQueryClock
