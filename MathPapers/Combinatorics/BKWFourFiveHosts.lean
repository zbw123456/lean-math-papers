import MathPapers.Combinatorics.BKWPartialHost
import MathPapers.Combinatorics.BKWFourFivePatterns
import MathPapers.Combinatorics.BKWFourFiveCollision

/-! Independent colourings of all five maximal four-by-five subgraphs
of maximum degree four. -/
set_option Elab.async false

namespace MathPapers.Combinatorics.BKWFourFiveHosts
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWPartialHost BKWFourFivePatterns

def columns : Fin 5 → Vector (Fin 9) 16 := ![
  #v[5,6,7,8,5,6,7,8,5,6,7,8,5,6,7,8],
  #v[5,6,7,8,5,6,7,8,5,6,7,8,4,6,7,8],
  #v[5,6,7,8,5,6,7,8,4,6,7,8,4,6,7,8],
  #v[5,6,7,8,5,6,7,8,4,6,7,8,4,5,7,8],
  #v[5,6,7,8,4,6,7,8,4,5,7,8,4,5,6,8]]

def graph (h : Fin 5) : Multi 9 16 := ⟨#v[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3],columns h,by fin_cases h <;> decide⟩

def place : Fin 4 ⊕ Fin 5 ≃ Fin 9 := finSumFinEquiv

theorem link : ∀ (h : Fin 5) (i : Fin 4) (j : Fin 5), j≠BKWFourFivePatterns.mask h i → linked (graph h) (place (.inl i)) (place (.inr j)) := by decide

def lastItem : Item 9 16 := .inl 4

def merge : Item 9 16 → Item 8 16 := Sum.map ![0,1,2,3,4,4,5,6,7] id

theorem split_lists (h : Fin 5) (first : h.val≤2) : mixedChoosable (graph h) 6 5 := by
  intro V E hv he
  let S := (univ : Active 9 16).erase lastItem
  have cap (i : Item 9 16) : need 6 5 i ≤ (lists V E i).toFinset.card := by
    cases i with
    | inl x => exact hv x
    | inr e => exact he e
  have inj : ∀ i∈S, ∀ j∈S, merge i=merge j → i=j := by decide
  have keep : ∀ i∈S, ∀ j∈S, conflict (graph h) i j → conflict (BKWCompleteBipartite.graph 4 4) (merge i) (merge j) :=
    (by decide : ∀ u : Fin 5, u.val≤2 → ∀ i∈S, ∀ j∈S, conflict (graph u) i j →
      conflict (BKWCompleteBipartite.graph 4 4) (merge i) (merge j)) h first
  obtain ⟨c,ok⟩ := on_subset (graph h) S (fun i => (lists V E i).toFinset) (BKWCompleteBipartite.graph 4 4)
    merge inj keep BKWFourFour.conjecture_C_four_four (fun i _ => by
      cases i with
      | inl x => exact hv x
      | inr e => exact he e)
  apply one_last (graph h) V E lastItem c ok
  have bound : (neighbors (graph h) univ lastItem).card<6 :=
    (by decide : ∀ u : Fin 5, u.val≤2 → (neighbors (graph u) univ lastItem).card<6) h first
  exact bound.trans_le (cap lastItem)

def outer : Active 9 16 := insert (.inl 8) (((univ : Finset (Fin 16)).filter (fun e => (graph 4).second.get e=8)).image Sum.inr)

def cubeSlot : Item 9 16 → Item 8 12 := Sum.map ![0,1,2,3,4,5,6,7,0] ![0,1,2,0,3,4,5,0,6,7,8,0,9,10,11,0]

theorem star_lists : mixedChoosable (graph 4) 6 5 := by
  intro V E hv he
  have cap (i : Item 9 16) : need 6 5 i ≤ (lists V E i).toFinset.card := by
    cases i with
    | inl x => exact hv x
    | inr e => exact he e
  apply first_set (graph 4) V E outer BKWCubicCube.graph cubeSlot (by decide) (by decide) BKWCubicCube.lists
  · intro i hi
    exact (by decide : ∀ i∈outer, outer.card≤need 6 5 i) i hi |>.trans (cap i)
  · intro i hi
    exact (by decide : ∀ i∈outerᶜ, need 4 4 (cubeSlot i)+(neighbors (graph 4) outer i).card≤need 6 5 i) i hi |>.trans (cap i)

theorem lists (h : Fin 5) : mixedChoosable (graph h) 6 5 := by
  by_cases small : h.val≤2
  · exact split_lists h small
  by_cases special : h=3
  · subst h
    intro V E hv he
    exact BKWFourFiveCollision.lists V E (fun x => (by decide : 5≤6).trans (hv x)) he
  · have eq : h=4 := Fin.ext (by omega)
    exact eq ▸ star_lists

end MathPapers.Combinatorics.BKWFourFiveHosts
