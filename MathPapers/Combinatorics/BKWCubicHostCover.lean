import MathPapers.Combinatorics.BKWCubicTwins
import MathPapers.Combinatorics.BKWCubicTableIndex
import MathPapers.Combinatorics.BKWCubicSubgraph
import MathPapers.Combinatorics.BKWCubicCube
import MathPapers.Combinatorics.BKWCubicSplit

/-! Translate the two forbidden-cell patterns into host embeddings of the actual endpoint graph. -/
namespace MathPapers.Combinatorics.BKWCubicHostCover
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder BKWRectangleSubgraphs
open BKWSectionSevenQuestions BKWCubicPatterns BKWCubicTableIndex
variable {n m : ℕ}

def rows : Bool → ℕ
  | false => 11
  | true => 12

def host : (h : Bool) → Multi 8 (rows h)
  | false => BKWCubicSplit.graph
  | true => BKWCubicCube.graph

def place : Four ⊕ Four ≃ Fin 8 := finSumFinEquiv

theorem has_link (h : Bool) : ∀ i j, missing h i j ≠ true → linked (host h) (place (.inl i)) (place (.inr j)) := by
  cases h <;> decide

theorem paint (h : Bool) : mixedChoosable (host h) 5 4 := by
  cases h with
  | false => exact BKWCubicSplit.lists
  | true => exact fun V E hv he => BKWCubicCube.lists V E (fun x => (by decide : 4≤5).trans (hv x)) he

theorem use_model (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (lh rh) (F : Family) (rep : ∀ i j, j∈F i ↔ ¬linked G (enumerate s false lh i).val (enumerate s true rh j).val)
    (found : model F) : mixedChoosable G 5 4 := by
  classical
  obtain ⟨h,l,r,li,ri,cover⟩ := found
  let a := fun i => (enumerate s false lh (l i)).val
  let b := fun j => (enumerate s true rh (r j)).val
  let iso := Equiv.ofBijective (join a b) (join_bijective s lh rh l r li ri)
  let embed := iso.symm.trans place
  have inv (u) : embed (iso u) = place u := by simp [embed]
  have ok (i j) (e : linked G (a i) (b j)) : linked (host h) (place (.inl i)) (place (.inr j)) :=
    has_link h i j (fun bad => (rep _ _).mp (cover i j bad) e)
  apply BKWCubicSubgraph.subgraph G (host h) embed.toEmbedding hs _ (paint h)
  intro x y rel
  obtain ⟨u,rfl⟩ := iso.surjective x
  obtain ⟨v,rfl⟩ := iso.surjective y
  change linked _ (embed (iso u)) (embed (iso v))
  rw [inv,inv]
  rcases u with i|i <;> rcases v with j|j
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    change s (a i) ≠ s (a j) at ne
    simp [a,side_of] at ne
  · exact ok i j rel
  · exact BKWVertexGraph.swap _ (ok j i (BKWVertexGraph.swap G rel))
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    change s (b i) ≠ s (b j) at ne
    simp [b,side_of] at ne

theorem four_four (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (low : ∀ x, 2 ≤ (star G x).card) (cap : ∀ x, (star G x).card ≤ 3)
    (lh : (shoreSet s false).card=4) (rh : (shoreSet s true).card=4) : mixedChoosable G 5 4 := by
  let a := fun i => (enumerate s false lh i).val
  let b := fun j => (enumerate s true rh j).val
  let F := family G a b
  have rep (i j) : j∈F i ↔ ¬linked G (a i) (b j) := by simp [F,family]
  have row (i) : (F i).card + (star G (a i)).card = 4 :=
    missing_count G hs s bp true rh (a i) (side_of ..)
  have col (j) : (trans F j).card + (star G (b j)).card = 4 := by
    rw [show trans F j = family G b a j from transpose ..]
    exact missing_count G hs s bp false lh (b j) (side_of ..)
  apply use_model G hs s bp lh rh F rep
  apply BKWCubicTwins.classify F
  · intro i
    exact card_pos.mp (by have := row i; have := cap (a i); omega)
  · intro j
    exact card_pos.mp (by have := col j; have := cap (b j); omega)
  · intro i; have := row i; have := low (a i); omega
  · intro j; have := col j; have := low (b j); omega

end MathPapers.Combinatorics.BKWCubicHostCover
