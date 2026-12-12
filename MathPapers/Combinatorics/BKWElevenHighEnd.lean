import MathPapers.Combinatorics.BKWHostSixLight

/-! Evaluate the last independent rows by a terminal function. -/
namespace MathPapers.Combinatorics.BKWElevenHighEnd
open BKWHostSixLight

def run (f : List Int → Int) : List Row → List Int → Int
  | [],p => f p
  | row::rs,past => foldSix fun j =>
    let w := factor row past j
    if w=0 then 0 else w * run f rs (j.val :: past)

theorem agree (last : List Row) (f : List Int → Int)
    (ok : ∀ p, scan last p = f p) (xs : List Row) (past : List Int) :
    scan (xs++last) past = run f xs past := by
  induction xs generalizing past with
  | nil => exact ok _
  | cons r rs ih => simp only [List.cons_append,scan,run,ih]

theorem split (f : List Int → Int) (xs ys : List Row) (past : List Int) :
    run f (xs++ys) past = weighted (run f ys) (frontier xs past) := by
  induction xs generalizing past with
  | nil => simp [frontier,weighted]
  | cons r rs ih =>
    have step (j : Fin 6) : (if factor r past j=0 then 0 else factor r past j * run f (rs++ys) (j.val::past)) =
        weighted (run f ys) (next (factor r past j) (frontier rs (j.val::past))) := by
      by_cases zero : factor r past j=0
      · simp [zero,next,weighted]
      · simp [zero,next,weighted_scale,ih]
    simp only [List.cons_append,run,frontier,foldSix,weighted_append,step]

structure Entry (f : List Int → Int) (ys : List Row) where
  weight : Int
  history : List Int
  value : Int
  checked : run f ys history=value

def key {f ys} (b : Entry f ys) : State := (b.weight,b.history)

def contribution {f ys} (b : Entry f ys) := b.weight*b.value

theorem entries (f ys) (data : List (Entry f ys)) :
    weighted (run f ys) (data.map key) = (data.map contribution).sum := by
  induction data with
  | nil => rfl
  | cons x data ih =>
    change x.weight*run f ys x.history + weighted (run f ys) (data.map key) =
      x.weight*x.value + (data.map contribution).sum
    rw [x.checked,ih]

theorem assemble (f : List Int → Int) (xs ys : List Row) (past : List Int) (data : List (Entry f ys))
    (cover : frontier xs past=data.map key) : run f (xs++ys) past=(data.map contribution).sum := by
  rw [split,cover,entries]

end MathPapers.Combinatorics.BKWElevenHighEnd
