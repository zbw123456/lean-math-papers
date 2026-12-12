import MathPapers.Combinatorics.BKWCrownGrid
import MathPapers.Combinatorics.BKWCubicPullback
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! Read any proper crown grid on the ten vertices and the twenty
numbered off-diagonal edges, retaining every original list. -/
namespace MathPapers.Combinatorics.BKWCrownEndpoints
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWCrownLatin BKWCrownGrid
set_option Elab.async false

def graph : Multi 10 20 := ⟨#v[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4],#v[6,7,8,9,5,7,8,9,5,6,8,9,5,6,7,9,5,6,7,8],by decide⟩

def uv : Fin 20 → I × I := ![(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,3),(1,4),(2,0),(2,1),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,0),(4,1),(4,2),(4,3)]

def slot : Item 10 20 → Cell := Sum.elim (fun v => (finSumFinEquiv.symm v : Fin 5 ⊕ Fin 5).elim left right)
  (fun e => entry (uv e).1 (uv e).2)

def touches : Cell → Cell → Prop
  | .inl _,.inl _ => False
  | .inl a,.inr (i,j) => if i=j then i≠a else j=a
  | .inr (i,j),.inl a => if i=j then i≠a else j=a
  | .inr (i,j),.inr (k,l) => (i=k ∧ j≠l) ∨ (i≠j ∧ k≠l ∧ j=l ∧ i≠k)

instance (x y : Cell) : Decidable (touches x y) := by
  rcases x with a|⟨i,j⟩ <;> rcases y with b|⟨k,l⟩ <;> unfold touches <;> infer_instance

theorem separate {α : Type*} (c : Cell → α) (h : Good c) (x y : Cell) (adj : touches x y) : c x≠c y := by
  have edgeRight (i j : I) (ne : i≠j) : c (entry i j)≠c (right j) := by
    change c (entry i j)≠c (right j)
    have distinct := fun same : c (column j i)=c (column j j) => ne (h.2.1 j same)
    simpa [column,ne] using distinct
  rcases x with a|⟨i,j⟩ <;> rcases y with b|⟨k,l⟩
  · exact adj.elim
  · by_cases eq : k=l
    · subst k
      exact (h.2.2 l a (by simpa [touches] using adj)).symm
    · have off : l=a := by simpa [touches,eq] using adj
      subst a
      exact (edgeRight k l eq).symm
  · by_cases eq : i=j
    · subst i
      exact h.2.2 j b (by simpa [touches] using adj)
    · have off : j=b := by simpa [touches,eq] using adj
      subst b
      exact edgeRight i j eq
  · rcases adj with ⟨rfl,diff⟩|⟨off,koff,rfl,diff⟩
    · exact fun same => diff (h.1 i same)
    · intro same
      apply diff
      apply h.2.1 j
      simpa [column,off,koff,BKWCrownGrid.entry] using same

theorem injective : Function.Injective slot := by
  change ∀ x y, slot x=slot y → x=y
  decide

theorem link (i j : I) (ne : i≠j) : linked graph (finSumFinEquiv (.inl i : Fin 5 ⊕ Fin 5))
    (finSumFinEquiv (.inr j : Fin 5 ⊕ Fin 5)) := by
  exact (by decide : ∀ i j : I, i≠j → linked graph (finSumFinEquiv (.inl i : Fin 5 ⊕ Fin 5))
    (finSumFinEquiv (.inr j : Fin 5 ⊕ Fin 5))) i j ne

theorem cross_iff (i j : I) :
    linked graph (finSumFinEquiv (.inl i : Fin 5 ⊕ Fin 5))
      (finSumFinEquiv (.inr j : Fin 5 ⊕ Fin 5)) ↔ i ≠ j := by
  refine ⟨?_, link i j⟩
  rintro h rfl
  exact (by decide : ∀ i : I, ¬ linked graph (finSumFinEquiv (.inl i : Fin 5 ⊕ Fin 5))
    (finSumFinEquiv (.inr i : Fin 5 ⊕ Fin 5))) i h

theorem same_shore : ∀ i j : I,
    ¬ linked graph (finSumFinEquiv (.inl i : Fin 5 ⊕ Fin 5)) (finSumFinEquiv (.inl j : Fin 5 ⊕ Fin 5)) ∧
    ¬ linked graph (finSumFinEquiv (.inr i : Fin 5 ⊕ Fin 5)) (finSumFinEquiv (.inr j : Fin 5 ⊕ Fin 5)) := by
  decide

theorem conflicts : ∀ i j, conflict graph i j → touches (slot i) (slot j) := by decide

theorem realize (select : ∀ L : Cell → Finset ℕ, (∀x, 5≤(L x).card) →
    ∃ c : Cell → ℕ, (∀x, c x∈L x) ∧ Good c) : mixedChoosable graph 5 5 := by
  intro V E hv he
  have room (i : Item 10 20) : 5≤(lists V E i).toFinset.card := by
    cases i with
    | inl x => exact hv x
    | inr e => exact he e
  obtain ⟨T,large,old⟩ := BKWCubicPullback.extend_lists ⟨slot,injective⟩ (fun i => (lists V E i).toFinset)
    (fun _ => 5) room
  obtain ⟨c,mem,ok⟩ := select T large
  exact BKWCubicPullback.total_of_items graph V E (fun i => c (slot i))
    (fun i => List.mem_toFinset.mp (old i ▸ mem (slot i)))
    (fun i j h => separate c ok _ _ (conflicts i j h))

end MathPapers.Combinatorics.BKWCrownEndpoints
