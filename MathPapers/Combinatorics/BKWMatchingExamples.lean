import MathPapers.Combinatorics.BKWPrimeMatchingLists
import Mathlib.Tactic.FinCases

/-! Empty and one-edge boards, a nonperfect off-diagonal matching with the
smaller vertex lists on the right, and the seven small edges in a bad board. -/
namespace MathPapers.Combinatorics.BKWMatchingExamples

open Finset BKWMatchingBudget BKWMatchingExtension CompleteTotalLists BKWMatchingObstruction

theorem empty : Diagonal 0 := by
  intro L R E _ _ _
  refine ⟨⟨Fin.elim0,Fin.elim0,Fin.elim0,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals intro i; exact i.elim0

theorem one : Diagonal 1 := by
  intro L R E hl hr he
  have large := he 0 0
  simp at large
  obtain ⟨x,hx⟩ := large
  have l := hl 0
  have r := hr 0
  have ls := pred_card_le_card_erase (s:=L 0) (a:=x)
  have rs := pred_card_le_card_erase (s:=R 0) (a:=x)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<((L 0).erase x).card by omega)
  have rrs := pred_card_le_card_erase (s:=(R 0).erase x) (a:=y)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(((R 0).erase x).erase y).card by omega)
  obtain ⟨yx,yl⟩ := mem_erase.mp hy
  obtain ⟨zy,zr⟩ := mem_erase.mp hz
  obtain ⟨zx,zr⟩ := mem_erase.mp zr
  refine ⟨⟨fun _ => y,fun _ => z,fun _ _ => x,?_,?_,?_,fun _ _ => zy.symm,
    fun _ _ => yx.symm,fun _ _ => zx.symm,fun _ => ?_,fun _ => ?_⟩⟩
  · intro i; fin_cases i; exact yl
  · intro j; fin_cases j; exact zr
  · intro i j; fin_cases i; fin_cases j; exact hx
  all_goals exact fun _ _ _ => Subsingleton.elim _ _

def prescribedFive : Finset (Pair 5) := {(0,1),(3,2)}

theorem small_matching : Matching prescribedFive ∧ prescribedFive.card=2 := by
  constructor
  · change ∀ a ∈ prescribedFive, ∀ b ∈ prescribedFive, a≠b → a.1≠b.1 ∧ a.2≠b.2
    decide
  · decide

theorem saving_five (L R : Fin 5 → Finset ℕ) (E : Fin 5 → Fin 5 → Finset ℕ)
    (l : ∀ i, 7≤(L i).card) (r : ∀ j, 6≤(R j).card)
    (budget : ∀ i j, (if (i,j)∈prescribedFive then 5 else 6)≤(E i j).card) :
    Nonempty (Coloring L R E) :=
  BKWPrimeMatchingLists.prescribed (by decide : Nat.Prime 5) prescribedFive small_matching.1 L R E (Or.inr ⟨l,r⟩) budget

theorem seven_of_nine : (stars (0:Fin 3) 1 0).card=7 ∧
    ¬Nonempty (Coloring (leftList (0:Fin 3)) (fun _ : Fin 3 => range 5) (edgeList 0 1 0)) :=
  ⟨stars_card _ _ _ (by decide),impossible _ _ _ (by decide)⟩

end MathPapers.Combinatorics.BKWMatchingExamples
