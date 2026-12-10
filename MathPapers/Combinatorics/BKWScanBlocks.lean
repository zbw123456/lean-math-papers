import MathPapers.Combinatorics.BKWGridDifference

/-! Block certificates for an exact finite grid sum.
A prefix records every surviving history and its incoming weight. Each
certified entry proves the suffix sum at that very history. -/
namespace MathPapers.Combinatorics.BKWScanBlocks

open BKWGridDifference

def frontier : List Row → List ℤ → List (ℤ × List ℤ)
  | [], prev => [(1,prev)]
  | row :: rs, prev =>
      (List.ofFn (fun j : Fin 5 =>
        let w := factor row prev j
        if w = 0 then [] else (frontier rs (j.val :: prev)).map (fun p => (w*p.1,p.2)))).flatten

def weighted (data : List (ℤ × List ℤ)) (f : List ℤ → ℤ) := (data.map (fun p => p.1*f p.2)).sum

theorem cut (xs ys : List Row) (prev : List ℤ) :
    scan (xs++ys) prev = weighted (frontier xs prev) (scan ys) := by
  induction xs generalizing prev with
  | nil => simp [frontier,weighted]
  | cons row rs ih =>
    rw [List.cons_append,scan,foldFive_eq_sum,frontier,weighted]
    simp only [List.map_flatten,List.sum_flatten,List.map_map,List.map_ofFn,List.sum_ofFn,
      Function.comp_def]
    apply Finset.sum_congr rfl
    intro j _
    by_cases zero : factor row prev j = 0
    · simp [zero]
    · simp only [zero,if_false,List.map_map,Function.comp_def,ih,weighted,mul_assoc,List.sum_map_mul_left]

structure Entry (ys : List Row) where
  weight : ℤ
  history : List ℤ
  value : ℤ
  checked : scan ys history = value

def key {ys} (b : Entry ys) := (b.weight,b.history)

def contribution {ys} (b : Entry ys) := b.weight*b.value

theorem assemble (xs ys : List Row) (prev : List ℤ) (data : List (Entry ys))
    (cover : frontier xs prev = data.map key) :
    scan (xs++ys) prev = (data.map contribution).sum := by
  rw [cut,cover,weighted,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  exact congrArg (b.weight * ·) b.checked

end MathPapers.Combinatorics.BKWScanBlocks
