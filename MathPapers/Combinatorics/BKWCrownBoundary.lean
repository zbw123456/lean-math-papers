import MathPapers.Combinatorics.BKWCrownFour
import MathPapers.Combinatorics.BKWForestSharp

/-! Order one gives two isolated vertices and order two gives two independent
edges. Only the latter needs a third colour. -/
namespace MathPapers.Combinatorics.BKWCrownBoundary

open BKWCrownTransport BKWCrownGeneralCoefficient BKWCrownGeneralGraph
  BKWCrownGeneralPolynomial BKWCrownGeneralLists BKWSectionSevenQuestions
  BKWSevenChoice BKWForestLeaves BKWForestSharp BKWVertexGraph Finset

theorem index_eq : ∀ x y : Fin 1, x = y := by decide

def singleton : Idempotent 0 :=
  ⟨⟨fun _ j => j, fun _ => Function.bijective_id,
     fun _ => ⟨fun _ _ _ => index_eq _ _,fun _ => ⟨0,index_eq _ _⟩⟩⟩,
    fun _ => rfl⟩

theorem unique_singleton (a : Idempotent 0) : a = singleton :=
  Subtype.ext (Subtype.ext (funext fun _ => funext fun _ => index_eq _ _))

theorem excess_one : excess 0 = 1 := by
  have eq : (univ : Finset (Idempotent 0)) = {singleton} := by
    ext a
    simp [unique_singleton a]
  have r (i) : BKWLatinBorder.rowPerm singleton.val i = 1 := Equiv.ext fun _ => index_eq _ _
  have c (i) : BKWLatinBorder.colPerm singleton.val i = 1 := Equiv.ext fun _ => index_eq _ _
  rw [excess,eq,sum_singleton]
  simp [BKWLatinSign.sign,r,c]

theorem empty_two : IsEmpty (Idempotent 1) := by
  constructor
  intro a
  have neq : (0 : Fin 2) ≠ 1 := by decide
  have ne0 : a.val.val 0 1 ≠ 0 :=
    fun h => neq ((a.val.property.1 0).1 ((a.property 0).trans h.symm))
  have ne1 : a.val.val 0 1 ≠ 1 :=
    fun h => neq ((a.val.property.2 1).1 (h.trans (a.property 1).symm))
  exact (show ∀ x : Fin 2, x ≠ 0 → x ≠ 1 → False by decide) _ ne0 ne1

theorem excess_two : excess 1 = 0 := by
  letI := empty_two
  simp [excess]

theorem coefficient_one : (poly 0).coeff (target 0) = 1 := by
  rw [BKWCrownExact.exact_coefficient,excess_one]
  rfl

theorem coefficient_two : (poly 1).coeff (target 1) = 0 := by
  rw [BKWCrownExact.exact_coefficient,excess_two,mul_zero]

theorem forest {n : ℕ} (h : n ≤ 1) : IsForest (graph n) := by
  intro x p cycle
  have small : (nbr (graph n) univ x).card ≤ 1 :=
    (BKWTotalColoring.neighbor_degree (graph n) univ x).trans ((degree x).le.trans h)
  exact cycle.snd_ne_penultimate (card_le_one.mp small _
    (mem_filter.mpr ⟨mem_univ _,(row_adj_iff _ _ _).mp (p.adj_snd cycle.not_nil)⟩) _
    (mem_filter.mpr ⟨mem_univ _,(row_adj_iff _ _ _).mp (p.adj_penultimate cycle.not_nil).symm⟩))

theorem one : IsLeast {k | totalChoosable (graph 0) k} 1 := by
  have exactOne := (exact_numbers (graph 0) (forest (by decide))).2
  rw [show number (graph 0) = 1 by decide] at exactOne
  exact ⟨lists_of_excess (n := 0) (by rw [excess_one]; decide),exactOne.2⟩

theorem two : IsLeast {k | totalChoosable (graph 1) k} 3 := by
  have exactTwo := (exact_numbers (graph 1) (forest (by decide))).2
  rw [show number (graph 1) = 3 by decide] at exactTwo
  exact exactTwo

theorem no_two : ¬ totalChoosable (graph 1) 2 := fun h => (by decide : ¬3 ≤ 2) (two.2 h)

theorem small {n : ℕ} (h : n+1 ≤ 5) :
    IsLeast {k | totalChoosable (graph n) k} (if n=1 then 3 else n+1) := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact one
  · exact two
  · exact six_cycle
  · exact BKWCrownFour.list_number
  · letI : Fact (Nat.Prime (4+1)) := ⟨by decide⟩
    exact list_number (n := 4) (by decide)

theorem small_conjecture_C {n : ℕ} (h : n+1 ≤ 5) : mixedChoosable (graph n)
    (BKWShannon.maxDegree (graph n)+2) (BKWShannon.maxDegree (graph n)+1) := by
  by_cases e : n=1
  · exact BKWForestColoring.forest_conjecture_C _ (forest e.le)
  · have upper := (small h).1
    rw [if_neg e] at upper
    rw [maximum]
    intro V E hv he
    exact upper V E (fun i => (Nat.le_succ _).trans (hv i)) he

end MathPapers.Combinatorics.BKWCrownBoundary
