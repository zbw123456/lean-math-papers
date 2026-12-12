import MathPapers.Combinatorics.BKWLatinSevenCover
import MathPapers.Combinatorics.BKWLatinSevenCatalogue
import Std.Data.TreeMap.Lemmas

/-! A sparse exact join. The last two row colors determine their common key.
Histogram entries store the two multiplicities, retaining information lost
by signing and cancelling them immediately. -/
namespace MathPapers.Combinatorics.BKWLatinSevenJoin

open BKWLatinSevenFiber BKWLatinSevenCatalogue BKWLatinSevenMasks BKWLatinSevenCover
open scoped BigOperators

abbrev Tally := ℕ × ℕ
abbrev Histogram := Std.TreeMap ℕ Tally

def singleton (b : Bool) : Tally := if b then (0,1) else (1,0)

def twist (b : Bool) (s : Tally) : Tally := if b then s.swap else s

def balance (s : Tally) : ℤ := (s.1 : ℤ) - s.2

theorem balance_twist (b : Bool) (s : Tally) :
    balance (twist b s) = (negUnit b : ℤ) * balance s := by
  cases b <;> simp [balance,twist,negUnit]

theorem twist_add (b : Bool) (x y : Tally) : twist b (x+y) = twist b x + twist b y := by
  cases b <;> rfl

theorem twist_singleton (b c : Bool) : twist b (singleton c) = singleton (b ^^ c) := by
  cases b <;> cases c <;> rfl

structure Term where
  used : ℕ
  greater : ℕ
  neg : Bool
  deriving DecidableEq, Repr, Inhabited

def fixed : ℕ := mask id ||| mask (fun j => j+1)

def available : ℕ := (2^49-1) ^^^ fixed

def rowTerm (w : List X) : Term :=
  let r := readRow w
  ⟨mask r, above r, parity (inversions r) ^^ parity (fixed &&& above r)⟩

def rowTerms (i : Fin 5) : List Term := (quick i).map rowTerm

def pairTerm (a b : Term) : Term :=
  ⟨a.used ||| b.used,a.greater ^^^ b.greater,a.neg ^^ b.neg ^^ parity (a.used &&& b.greater)⟩

def pairs (xs ys : List Term) : List Term :=
  xs.flatMap fun a => ys.filterMap fun b =>
    if a.used &&& b.used = 0 then some (pairTerm a b) else none

def lateSign (q : Term) : Bool := q.neg ^^ parity ((available ^^^ q.used) &&& q.greater)

def histogram : List Term → Histogram
  | [] => ∅
  | q :: qs =>
    let tail := histogram qs
    tail.insert q.used (singleton (lateSign q) + tail.getD q.used 0)

theorem histogram_spec (qs : List Term) (k : ℕ) :
    (histogram qs).getD k 0 =
    (qs.map (fun q => if q.used = k then singleton (lateSign q) else 0)).sum := by
  induction qs with
  | nil => simp [histogram]
  | cons q qs ih =>
    by_cases h : q.used = k
    · simp [histogram,Std.TreeMap.getD_insert,h,ih]
    · simp [histogram,Std.TreeMap.getD_insert,h,ih]

def lookupJoin (h : Histogram) (m u : Term) : Tally :=
  if u.used &&& m.used = 0 then
    twist (true ^^ m.neg ^^ u.neg ^^ parity (u.used &&& m.greater))
      (h.getD (available ^^^ m.used ^^^ u.used) 0)
  else 0

def firstPairs : List Term := pairs (rowTerms 0) (rowTerms 1)

def lastPairs : List Term := pairs (rowTerms 3) (rowTerms 4)

def lastTable : Histogram := histogram lastPairs

def chunk (m : Term) : Tally := (firstPairs.map (lookupJoin lastTable m)).sum

def counts : Tally := ((rowTerms 2).map chunk).sum

end MathPapers.Combinatorics.BKWLatinSevenJoin
