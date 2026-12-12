import MathPapers.Combinatorics.BKWCubicChoiceSearch
import MathPapers.Combinatorics.BKWCubicShores

/-! A bound for the actual branch counter and the number of objects in a simple bipartite input. -/
namespace MathPapers.Combinatorics.BKWCubicSearchTime
open Finset BKWCubicChoiceSearch BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWBalancedOrder BKWRectangleSubgraphs
variable {C : Type} [DecidableEq C]

def branchCharge (slots width : ℕ) := 1+slots*(width+2)

def scale (slots width : ℕ) := 1+width*(branchCharge slots width+2)

omit [DecidableEq C] in
theorem charge_le {n slots width} (L : Fin (n+1) → List C) (count : n≤slots) (len : ∀ i, (L i).length≤width) :
    charge L ≤ branchCharge slots width := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Fin n, (width+2) := sum_le_sum (fun i _ => Nat.add_le_add_right (len i.succ) 2)
    _ = n*(width+2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ count

theorem cost_bound (slots width n : ℕ) (L : Fin n → List C) (adj) (count : n≤slots) (len : ∀ i, (L i).length≤width) :
    (run n L adj).cost ≤ (scale slots width)^(n+1) := by
  induction n with
  | zero => simp [run,scale]
  | succ n ih =>
    let X := (scale slots width)^(n+1)
    let M := branchCharge slots width
    have xpos : 1 ≤ X := by apply Nat.succ_le_of_lt; exact pow_pos (by simp [scale]) _
    have trial (c : C) : (run n (keep L adj c).get (fun i j => adj i.succ j.succ)).cost + charge L ≤ X+M :=
      Nat.add_le_add (ih _ _ (by omega) (fun i => (keep_len L adj c i).trans (len i.succ))) (charge_le L (by omega) len)
    have top := attempt_cost (fun x =>
      let tail := run n (keep L adj x).get (fun i j => adj i.succ j.succ)
      (⟨tail.answer.map (Fin.cons x),tail.cost+charge L⟩ : Result (Fin (n+1) → C))) (L 0) (X+M) trial
    change (run (n+1) L adj).cost ≤ _ at top
    have first : 1 + (L 0).length*(X+M+1) ≤ 1 + width*(X+M+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (len 0)) _
    have terms : X+M+1 ≤ X+X*M+X := by
      have prod := Nat.mul_le_mul_right M xpos
      simp only [one_mul] at prod
      omega
    calc
      _ ≤ _ := top.trans first
      _ ≤ X + width*(X+X*M+X) := Nat.add_le_add xpos (Nat.mul_le_mul_left _ terms)
      _ = X * (1+width*(M+2)) := by ring
      _ = _ := (pow_succ ..).symm

theorem objects_le {n m} (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤8) :
    n+m ≤ 24 := by
  let a := (shoreSet s false).card
  let b := (shoreSet s true).card
  have sum : a+b=n := shore_sum s
  have bound : m≤a*b := by
    rw [←BKWCubicShores.shore_degree_sum G s bp false]
    calc
      _ ≤ ∑ _ ∈ shoreSet s false, b := sum_le_sum (fun x hx => by
        have side : s x=false := (mem_filter.mp hx).2
        simpa [side,b] using degree_le_opposite G hs s bp x)
      _ = a*b := by simp [a]
  have low : a≤8 := by omega
  have product : a*b ≤ 16 := by interval_cases a <;> omega
  omega

end MathPapers.Combinatorics.BKWCubicSearchTime
