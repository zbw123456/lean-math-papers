import MathPapers.Combinatorics.BKWTheoremCCounterexamples

/-! On K₄,₄, reducing either of the common budgets (6,5) by one
admits bad lists. The (6,4) example pads the two-element obstructions
from three surplus colours on each shore. -/
namespace MathPapers.Combinatorics.BKWFourBoundary

open Finset BKWCompleteBipartite BKWVariableLists BKWTotalColoring BKWSevenChoice
open BKWSectionSevenQuestions BKWTheoremCCounterexamples

def extra : Fin 4 → List ℕ := ![[5,6],[4,6],[4,5],[5,6]]

def vertices : Input 8 ℕ := Vector.ofFn
  (Fin.addCases (motive := fun _ => List ℕ) (fun i => List.range 4 ++ extra i) (fun j => List.range 4 ++ extra j))

def code (z : ℕ) : Fin 3 := ⟨(z-4)%3,Nat.mod_lt _ (by decide)⟩

theorem extras (i : Fin 3) : ∀ z ∈ extra i.castSucc, z = 4+(code z).val ∧ code z ≠ i := by
  fin_cases i <;> simp [extra,code]

theorem impossible_codes : ¬ ∃ f g : Fin 3 → Fin 3, (∀ i, f i ≠ i) ∧ (∀ j, g j ≠ j) ∧
    ∀ i j, f i ≠ g j := by decide

theorem edge_floor : ¬ mixedChoosable (graph 4 4) 6 4 := by
  intro all
  obtain ⟨w,ok⟩ := all vertices (palette 16 4) (by decide) (by decide)
  have pick (i : Fin 3) (x : Fin 8) (eq : vertices.get x = List.range 4 ++ extra i.castSucc) :
      w.1.get x = 4+(code (w.1.get x)).val ∧ code (w.1.get x) ≠ i := by
    have mem := ok.1.1 x
    rw [eq] at mem
    rcases List.mem_append.mp mem with base | add
    · exact False.elim (outside_base ok x (mem_range.mpr (List.mem_range.mp base)))
    · exact extras i _ add
  have lp (i : Fin 3) := pick i (left 4 i.castSucc) (by simp [vertices,BKWRegularize.row_get,left])
  have rp (j : Fin 3) := pick j (right 4 j.castSucc) (by fin_cases j <;> rfl)
  apply impossible_codes
  refine ⟨fun i => code (w.1.get (left 4 i.castSucc)),fun j => code (w.1.get (right 4 j.castSucc)),
    fun i => (lp i).2,fun j => (rp j).2,?_⟩
  intro i j same
  apply ok.1.2 _ _ (cross_linked i.castSucc j.castSucc)
  exact (lp i).1.trans ((congrArg (fun z : Fin 3 => 4+z.val) same).trans (rp j).1.symm)

theorem vertex_floor : ¬ mixedChoosable (graph 4 4) 5 5 := by
  have h := uniform_failure 4 (by decide)
  rwa [maximum] at h

end MathPapers.Combinatorics.BKWFourBoundary
