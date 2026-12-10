import MathPapers.Combinatorics.BKWFourSchedule
import MathPapers.Combinatorics.BKWFourGuards

/-! A symbolic permutation certifies every factor of the twenty-object
scan, including the squared factors against the four fixed colours. -/
namespace MathPapers.Combinatorics.BKWFourTrace

open Finset BKWGridDifference BKWFourSchedule BKWFourPolynomial BKWFourGuards
open scoped BigOperators

def marked (u v : Node) : Atom Node := Sum.inr (u,some v)

def guards : List (Atom Node) :=
  pairs.map (fun uv => marked (.inl (left uv.1)) (.inl (left uv.2))) ++
    (List.ofFn (fun j : Fin 4 => List.ofFn (fun i : Fin 4 => marked (.inl (edge i j)) (.inr j)))).flatten

def expected : List (Atom Node) :=
  List.ofFn (fun i : Core => Sum.inl (rank i,Sum.inl i)) ++
    conflicts.map (fun uv => marked (.inl uv.1) (.inl uv.2)) ++ guards ++ guards

def colours (c : Core → Fin 5) : Node → Fin 5 := Sum.elim c Fin.castSucc

def fixedNodes : List Node := [.inr 0,.inr 1,.inr 2,.inr 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem trace_permutation : (trace rows fixedNodes (fun i : Core => Sum.inl i)).Perm expected := by decide

theorem guard_value (c : Core → Fin 5) : ((guards.map (value (colours c))).prod) = guard c := by
  simp only [guards,BKWFourGuards.guard,leftGuard,holes,List.map_append,List.prod_append,List.map_map,List.map_flatten,
    List.prod_flatten,List.map_ofFn,List.prod_ofFn,Function.comp_def,marked,value,colours,Sum.elim_inl,
    Sum.elim_inr,Option.map_some,Option.getD_some]
  rfl

theorem sample_eq (c : Core → Fin 5) : sample rows anchors c = coreScore c * guard c ^ 2 := by
  have drawn := trace_correct rows fixedNodes (fun i : Core => Sum.inl i) (colours c)
  rw [(trace_permutation.map (value (colours c))).prod_eq] at drawn
  change sample rows anchors c = _ at drawn
  rw [drawn,expected]
  simp only [List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn,List.map_map,
    Function.comp_def,marked,value,colours,Sum.elim_inl,Option.map_some,Option.getD_some]
  change ((coreWeight c * coreValue (fun i => (c i).val)) * (guards.map (value (colours c))).prod) *
    (guards.map (value (colours c))).prod = coreScore c * guard c ^ 2
  rw [guard_value]
  change (coreScore c * guard c) * guard c = _
  ring

theorem folded_eq : scan rows anchors = ∑ c, coreScore c * guard c ^ 2 := by
  rw [scan_eq_sum]
  change (∑ c : Core → Fin 5, sample rows anchors c) = _
  simp only [sample_eq]

end MathPapers.Combinatorics.BKWFourTrace
