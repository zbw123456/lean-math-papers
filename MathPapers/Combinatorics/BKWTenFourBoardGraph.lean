import MathPapers.Combinatorics.BKWTenFourMaximal
import MathPapers.Combinatorics.BKWCubicTenTransfer

/-! Number a finite board as an endpoint table and retain the actual edge identities
when pulling a colouring back to a graph with arbitrarily ordered endpoints. -/
namespace MathPapers.Combinatorics.BKWTenFourBoardGraph
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWTenFourMaximal
open BKWFourFiveTransfer
variable {a b d n m : ℕ}

def place : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv

noncomputable def cells (X : Board a b) := X.equivFin.symm

noncomputable def graph (X : Board a b) : Multi (a+b) X.card where
  first := Vector.ofFn fun i => place (.inl (cells X i).val.1)
  second := Vector.ofFn fun i => place (.inr (cells X i).val.2)
  distinct := by
    intro i ne
    simp only [BKWRegularize.row_get,EmbeddingLike.apply_eq_iff_eq] at ne
    exact Sum.inl_ne_inr ne

theorem link (X : Board a b) (i : Fin a) (j : Fin b) :
    linked (graph X) (place (.inl i)) (place (.inr j)) ↔ (i,j)∈X := by
  constructor
  · rintro ⟨p,h|h⟩
    · have h₁ : i=(cells X p).val.1 := by simpa [graph,BKWRegularize.row_get] using h.1.symm
      have h₂ : j=(cells X p).val.2 := by simpa [graph,BKWRegularize.row_get] using h.2.symm
      simpa only [h₁,h₂] using (cells X p).property
    · simp [graph,BKWRegularize.row_get] at h
  · intro inside
    let z : ↥X := ⟨(i,j),inside⟩
    refine ⟨(cells X).symm z,Or.inl ⟨?_,?_⟩⟩ <;> simp [graph,z,BKWRegularize.row_get]

theorem simple_graph (X : Board a b) : simple (graph X) := by
  intro i j eq
  rcases Sym2.eq_iff.mp eq with h|h
  · apply (cells X).injective
    apply Subtype.ext
    apply Prod.ext
    · simpa [graph,BKWRegularize.row_get] using h.1
    · simpa [graph,BKWRegularize.row_get] using h.2
  · simp [graph,BKWRegularize.row_get] at h

noncomputable def data (G : Multi n m) (s : Fin n → Bool)
    (l : (shoreSet s false).card=a) (r : (shoreSet s true).card=b) : Board a b :=
  univ.filter fun p => linked G (number s false l p.1).val (number s true r p.2).val

theorem data_bounded (G : Multi n m) (s : Fin n → Bool) (l : (shoreSet s false).card=a) (r : (shoreSet s true).card=b)
    (cap : ∀ x, (star G x).card≤d) : bounded d (data G s l r) := by
  have num (t : Bool) {k} (tk : (shoreSet s t).card=k) (x) :
      (univ.filter (fun i => linked G x (number s t tk i).val)).card≤d := by
    rw [BKWCubicTenTransfer.number_filter s t tk (fun y => linked G x y)]
    apply (card_le_card (t:=nbr G univ x) _).trans ((neighbor_degree G univ x).trans (cap x))
    exact fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  constructor
  · intro i
    simpa [row,data] using num true r (number s false l i).val
  · intro j
    have symm (u w) : linked G u w ↔ linked G w u := ⟨BKWVertexGraph.swap G,BKWVertexGraph.swap G⟩
    simpa only [col,data,mem_filter,mem_univ,true_and,symm (number s true r j).val] using num false l (number s true r j).val

theorem inclusion (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (l : (shoreSet s false).card=a) (r : (shoreSet s true).card=b) (Y : Board a b)
    (sub : data G s l r ⊆ Y) :
    ∃ f : Fin n ↪ Fin (a+b), ∀ x y, linked G x y → linked (graph Y) (f x) (f y) := by
  let u := fun i => (number s false l i).val
  let w := fun j => (number s true r j).val
  let iso := Equiv.ofBijective (Sum.elim u w) (BKWCubicTenTransfer.joined s a b l r)
  let pos := iso.symm.trans (place (a:=a) (b:=b))
  have inv (p) : pos (iso p)=place p := by simp [pos]
  have cell (i j) (rel : linked G (u i) (w j)) : linked (graph Y) (place (.inl i)) (place (.inr j)) :=
    (link Y i j).2 (sub (mem_filter.mpr ⟨mem_univ _,rel⟩))
  refine ⟨pos.toEmbedding,?_⟩
  intro x y rel
  obtain ⟨i,rfl⟩ := iso.surjective x
  obtain ⟨j,rfl⟩ := iso.surjective y
  change linked _ (pos (iso i)) (pos (iso j))
  rw [inv,inv]
  rcases i with i|i <;> rcases j with j|j
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    exact (ne ((side_of s false l i).trans (side_of s false l j).symm)).elim
  · exact cell i j rel
  · exact BKWVertexGraph.swap _ (cell j i (BKWVertexGraph.swap G rel))
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    exact (ne ((side_of s true r i).trans (side_of s true r j).symm)).elim

end MathPapers.Combinatorics.BKWTenFourBoardGraph
