import MathPapers.Combinatorics.BKWLatinSevenLookup
import MathPapers.Combinatorics.BKWLatinSevenCorrect

/-! Indexed validation of row-pair chunks and a compact sufficient representation
of the first two free rows. -/
namespace MathPapers.Combinatorics.BKWLatinSevenChunks

open BKWLatinSevenJoin BKWLatinSevenCertificate BKWLatinSevenLookup
  BKWLatinSevenJoinSum BKWLatinSevenMasks

def partners (a : Term) (xs : List Term) : List Term :=
  xs.filterMap fun b => if a.used &&& b.used = 0 then some (pairTerm a b) else none

def Pass (tr : Tree) (i n : ℕ) (qs : List Term) : Prop :=
  qs.length = n ∧ verifies tr i qs = true

instance passDecidable (tr : Tree) (i n : ℕ) (qs : List Term) : Decidable (Pass tr i n qs) := by
  unfold Pass
  infer_instance

theorem pass_nil (tr : Tree) (start : ℕ) : Pass tr start 0 [] := ⟨rfl,rfl⟩

theorem pass_append {tr : Tree} {i n m : ℕ} {a b : List Term}
    (first : Pass tr i n a) (second : Pass tr (i+n) m b) : Pass tr i (n+m) (a++b) := by
  obtain ⟨la,ha⟩ := first
  obtain ⟨lb,hb⟩ := second
  exact ⟨by simp [la,lb],by simp [verifies_append,la,ha,hb]⟩

theorem pass_cons {tr : Tree} {i n m : ℕ} {a : Term} {xs ys : List Term}
    (first : Pass tr i n (partners a ys)) (rest : Pass tr (i+n) m (pairs xs ys)) :
    Pass tr i (n+m) (pairs (a :: xs) ys) :=
  pass_append first rest

theorem pass_pairs_append {tr : Tree} {i n m : ℕ} {a b ys : List Term}
    (first : Pass tr i n (pairs a ys)) (rest : Pass tr (i+n) m (pairs b ys)) :
    Pass tr i (n+m) (pairs (a++b) ys) := by
  simpa only [pairs,List.flatMap_append] using pass_append first rest

structure Early where
  key : ℕ
  neg : Bool
  deriving DecidableEq, Inhabited

def compress (q : Term) : Early := ⟨q.used,q.neg⟩

def rowEarly (a : Term) (ys : List Term) : List Early := (partners a ys).map compress

theorem early_cons (a : Term) (xs ys : List Term) :
    (pairs (a :: xs) ys).map compress = rowEarly a ys ++ (pairs xs ys).map compress :=
  List.map_append

theorem early_append (a b ys : List Term) :
    (pairs (a++b) ys).map compress = (pairs a ys).map compress ++ (pairs b ys).map compress := by
  simp only [pairs,List.flatMap_append,List.map_append]

def score (tr : Tree) (m : Term) (u : Early) : Tally :=
  if u.key &&& m.used = 0 then
    twist (true ^^ m.neg ^^ u.neg ^^ parity (u.key &&& m.greater))
      (lookup tr (available ^^^ m.used ^^^ u.key))
  else 0

theorem chunk_from_table (tr : Tree) (m : Term) (hi : ℕ)
    (sorted : treeSorted tr 0 hi = true) (verified : Pass tr 0 (treeSize tr) lastPairs) :
    chunk m = total (firstPairs.map compress) (score tr m) := by
  rw [total_map]
  apply total_congr
  intro u
  obtain ⟨size,pass⟩ := verified
  simp only [lookupJoin,score,compress,lastTable]
  rw [certified_lookup tr lastPairs hi sorted pass size.symm]

end MathPapers.Combinatorics.BKWLatinSevenChunks
