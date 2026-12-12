import Init

/-! A small integer evaluator for the finite-difference grid. The bridge
to the existing polynomial proof is in BKWHostSixLightBridge. -/
namespace MathPapers.Combinatorics.BKWHostSixLight

abbrev Row := Nat × List Nat

def weight (d : Nat) (j : Fin 6) : Int :=
  if d=0 then (match j.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0) else
  if d=1 then (match j.val with | 0 => -1 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | _ => 0) else
  if d=2 then (match j.val with | 0 => 1 | 1 => -2 | 2 => 1 | 3 => 0 | 4 => 0 | _ => 0) else
  if d=3 then (match j.val with | 0 => -1 | 1 => 3 | 2 => -3 | 3 => 1 | 4 => 0 | _ => 0) else
  if d=4 then (match j.val with | 0 => 1 | 1 => -4 | 2 => 6 | 3 => -4 | 4 => 1 | _ => 0) else
  (match j.val with | 0 => -1 | 1 => 5 | 2 => -10 | 3 => 10 | 4 => -5 | _ => 1)

def product : List Int → Int
  | [] => 1
  | a::as => a*product as

def factor (row : Row) (past : List Int) (j : Fin 6) :=
  weight row.1 j * product (row.2.map (fun k => (j.val : Int) - past[k]!))

def foldSix (f : Fin 6 → Int) := f 0+f 1+f 2+f 3+f 4+f 5

def scan : List Row → List Int → Int
  | [],_ => 1
  | row::rs,past => foldSix fun j =>
    let w := factor row past j
    if w=0 then 0 else w * scan rs (j.val :: past)

abbrev State := Int × List Int

def scale (w : Int) (p : State) : State := (w*p.1,p.2)

def next (w : Int) (data : List State) : List State := if w=0 then [] else data.map (scale w)

def frontier : List Row → List Int → List State
  | [],past => [(1,past)]
  | row::rs,past =>
    let branch := fun j : Fin 6 => next (factor row past j) (frontier rs (j.val :: past))
    branch 0 ++ branch 1 ++ branch 2 ++ branch 3 ++ branch 4 ++ branch 5

def weighted (f : List Int → Int) : List State → Int
  | [] => 0
  | p::ps => p.1*f p.2 + weighted f ps

theorem weighted_append (f : List Int → Int) (a b : List State) :
    weighted f (a++b) = weighted f a + weighted f b := by
  induction a with
  | nil => simp [weighted]
  | cons x a ih => simp [weighted,ih,Int.add_assoc]

theorem weighted_scale (w : Int) (f : List Int → Int) (a : List State) :
    weighted f (a.map (scale w)) = w*weighted f a := by
  induction a with
  | nil => simp [weighted]
  | cons x a ih => simp [weighted,ih,scale,Int.mul_add,Int.mul_assoc]

theorem cut (xs ys : List Row) (past : List Int) :
    scan (xs++ys) past = weighted (scan ys) (frontier xs past) := by
  induction xs generalizing past with
  | nil => simp [frontier,weighted]
  | cons r rs ih =>
    have step (j : Fin 6) : (if factor r past j=0 then 0 else factor r past j * scan (rs++ys) (j.val::past)) =
        weighted (scan ys) (next (factor r past j) (frontier rs (j.val::past))) := by
      by_cases zero : factor r past j=0
      · simp [zero,next,weighted]
      · simp [zero,next,weighted_scale,ih]
    simp only [List.cons_append,scan,frontier,foldSix,weighted_append,step]

structure Entry (ys : List Row) where
  weight : Int
  history : List Int
  value : Int
  checked : scan ys history=value

def key {ys} (b : Entry ys) : State := (b.weight,b.history)

def contribution {ys} (b : Entry ys) := b.weight*b.value

theorem entries (ys) (data : List (Entry ys)) :
    weighted (scan ys) (data.map key) = (data.map contribution).sum := by
  induction data with
  | nil => rfl
  | cons x data ih =>
    change x.weight*scan ys x.history + weighted (scan ys) (data.map key) =
      x.weight*x.value + (data.map contribution).sum
    rw [x.checked,ih]

theorem assemble (xs ys : List Row) (past : List Int) (data : List (Entry ys))
    (cover : frontier xs past=data.map key) : scan (xs++ys) past=(data.map contribution).sum := by
  rw [cut,cover,entries]

end MathPapers.Combinatorics.BKWHostSixLight
