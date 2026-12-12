import MathPapers.Combinatorics.BKWElevenFourNormalize
import MathPapers.Combinatorics.BKWTenFiveTransfer

/-! Explicit representatives for the five-by-six reduction. -/
namespace MathPapers.Combinatorics.BKWElevenFourTables
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWTenFourMaximal
open BKWTenFourBoardGraph BKWElevenFourData BKWElevenFourNormalize BKWElevenFourFrame
open BKWTenFiveTransfer (embeds)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def side (x : Fin 11) := decide (5 ≤ x.val)

def rep0 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 8, 5, 6, 9, 10, 7, 8, 9, 10, 7, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep1 : Multi 11 19 := ⟨#v[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 5, 8, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep2 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 8, 5, 7, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep3 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 8, 5, 6, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep4 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 9, 5, 6, 7, 10, 6, 8, 9, 10, 7, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep5 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 7, 8, 9, 5, 7, 8, 10, 6, 7, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep6 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 8, 5, 8, 9, 10, 6, 7, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep7 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 8, 9, 5, 7, 8, 10, 6, 7, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep8 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 8, 5, 7, 8, 10, 6, 7, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep9 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 8, 5, 6, 7, 8, 6, 7, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep10 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 8, 5, 6, 9, 10, 5, 6, 9, 10, 7, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep11 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 9, 5, 6, 8, 10, 5, 6, 9, 10, 7, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep12 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 9, 5, 6, 7, 10, 5, 8, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep13 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 8, 5, 6, 9, 10, 5, 7, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def rep14 : Multi 11 20 := ⟨#v[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4],
  #v[5, 6, 7, 9, 5, 6, 8, 10, 5, 7, 9, 10, 6, 8, 9, 10, 7, 8, 9, 10], by decide⟩

def size (h : Fin 15) := if h=1 then 19 else 20

def table : (h : Fin 15) → Multi 11 (size h)
  | ⟨0,_⟩ => rep0
  | ⟨1,_⟩ => rep1
  | ⟨2,_⟩ => rep2
  | ⟨3,_⟩ => rep3
  | ⟨4,_⟩ => rep4
  | ⟨5,_⟩ => rep5
  | ⟨6,_⟩ => rep6
  | ⟨7,_⟩ => rep7
  | ⟨8,_⟩ => rep8
  | ⟨9,_⟩ => rep9
  | ⟨10,_⟩ => rep10
  | ⟨11,_⟩ => rep11
  | ⟨12,_⟩ => rep12
  | ⟨13,_⟩ => rep13
  | ⟨14,_⟩ => rep14

theorem edges : ∀ (h : Fin 15) (i : I) (j : J), host h i j=false ↔
    linked (table h) (place (.inl i : I ⊕ J)) (place (.inr j : I ⊕ J)) := by
  intro h
  fin_cases h <;> decide

theorem basic (h : Fin 15) : simple (table h) ∧ twoColor (table h) univ side ∧
    maxDegree (table h)=4 := by
  have ends : ∀ e, side ((table h).first.get e) ≠ side ((table h).second.get e) := by
    fin_cases h <;> decide
  refine ⟨?_,?_,?_⟩
  · unfold simple Function.Injective
    fin_cases h <;> decide
  · rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ends e
    · exact (ends e).symm
  · fin_cases h <;> decide

theorem relabel {t : ℕ} (X : Board 5 6) (u : I ≃ I) (v : J ≃ J) (H : Multi 11  t)
    (links : ∀ i j, (u i,v j)∈X → linked H (place (.inl i : I ⊕ J)) (place (.inr j : I ⊕ J))) :
    embeds (graph X) H := by
  let p : I ⊕ J ≃ Fin 11 := place
  let e := (p.symm.trans (Equiv.sumCongr u.symm v.symm)).trans p
  have main (z : Fin X.card) : linked H (e ((graph X).first.get z)) (e ((graph X).second.get z)) := by
    let i := (cells X z).val.1
    let j := (cells X z).val.2
    have mem : (u (u.symm i),v (v.symm j))∈X := by simp [i,j]
    simp only [graph,BKWRegularize.row_get]
    change linked H (e (p (.inl i))) (e (p (.inr j)))
    simpa [e,p] using links _ _ mem
  refine ⟨e.toEmbedding,?_⟩
  rintro x y ⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact main z
  · exact BKWVertexGraph.swap _ (main z)

theorem cover (X : Board 5 6) (mx : maximal 4 X) (low : ∀ j, 2≤(col X j).card) :
    ∃ h, embeds (graph X) (table h) := by
  obtain ⟨h,r,c,eq⟩ := normalized X mx low
  refine ⟨h,relabel X r c (table h) ?_⟩
  intro i j e
  apply (edges h i j).mp
  rw [← eq]
  simp [reads,e]

end MathPapers.Combinatorics.BKWElevenFourTables
