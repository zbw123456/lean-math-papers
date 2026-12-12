import MathPapers.Combinatorics.BKWFourFiveHosts
import MathPapers.Combinatorics.BKWCubicHostCover

/-! Any simple four-by-five board of maximum degree four embeds into one
of the five verified hosts, with the original edge identities retained. -/
namespace MathPapers.Combinatorics.BKWFourFiveTransfer
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWFourFivePatterns
variable {n m k : ℕ}

noncomputable def number (s : Fin n → Bool) (b : Bool) (h : (shoreSet s b).card=k) : Fin k ≃ ↥(shoreSet s b) :=
  ((shoreSet s b).equivFin.trans (finCongr h)).symm

theorem side_of (s : Fin n → Bool) (b : Bool) (h : (shoreSet s b).card=k) (i) : s (number s b h i).val = b :=
  (mem_filter.mp (number s b h i).property).2

theorem covered (s : Fin n → Bool) (b : Bool) (h : (shoreSet s b).card=k) {x} (hx : s x=b) :
    ∃ i, (number s b h i).val=x := by
  let v : ↥(shoreSet s b) := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨(number s b h).symm v,congrArg Subtype.val ((number s b h).apply_symm_apply v)⟩

theorem joined (s : Fin n → Bool) (lh : (shoreSet s false).card=4) (rh : (shoreSet s true).card=5) :
    Function.Bijective (Sum.elim (fun i => (number s false lh i).val) (fun j => (number s true rh j).val)) := by
  refine ⟨?_,?_⟩
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl ((number s false lh).injective (Subtype.ext h))
    · have eq := congrArg s h
      simp [side_of] at eq
    · have eq := congrArg s h
      simp [side_of] at eq
    · exact congrArg Sum.inr ((number s true rh).injective (Subtype.ext h))
  · intro x
    cases hx : s x with
    | false =>
        obtain ⟨i,hi⟩ := covered s false lh hx
        exact ⟨.inl i,hi⟩
    | true =>
        obtain ⟨i,hi⟩ := covered s true rh hx
        exact ⟨.inr i,hi⟩

theorem missing (G : Multi n m) (a : Fin 4 → Fin n) (b : Fin 5 ↪ Fin n)
    (cap : ∀ i, (star G (a i)).card≤4) (i : Fin 4) : ∃ j, ¬linked G (a i) (b j) := by
  by_contra! all
  have sub : univ.image b ⊆ nbr G univ (a i) := by
    rintro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,all j⟩
  have count := (card_le_card sub).trans ((neighbor_degree G univ _).trans (cap i))
  rw [card_image_of_injective _ b.injective] at count
  simp at count

theorem mixed (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤4) (lh : (shoreSet s false).card=4) (rh : (shoreSet s true).card=5) :
    mixedChoosable G 6 5 := by
  classical
  let a := fun i => (number s false lh i).val
  let b : Fin 5 ↪ Fin n := (number s true rh).toEmbedding.trans (Function.Embedding.subtype _)
  choose f hf using missing G a b (fun i => (BKWSectionSeven.degree_le_max G _).trans cap)
  let iso := Equiv.ofBijective (Sum.elim a b) (joined s lh rh)
  obtain ⟨h,rows,cols,li,ri,matchRow⟩ := classify f
  let l := Equiv.ofBijective rows ⟨li,Finite.surjective_of_injective li⟩
  let r := Equiv.ofBijective cols ⟨ri,Finite.surjective_of_injective ri⟩
  let target := (Equiv.sumCongr l r).trans BKWFourFiveHosts.place
  let embed := iso.symm.trans target
  have inv (u) : embed (iso u)=target u := by simp [embed]
  have ok (i j) (rel : linked G (a i) (b j)) :
      linked (BKWFourFiveHosts.graph h) (target (.inl i)) (target (.inr j)) := by
    apply BKWFourFiveHosts.link h (rows i) (cols j)
    rw [matchRow i]
    exact fun eq => hf i ((ri eq) ▸ rel)
  apply BKWCubicSubgraph.subgraph G (BKWFourFiveHosts.graph h) embed.toEmbedding hs _
    (BKWFourFiveHosts.lists h)
  intro x y rel
  obtain ⟨u,rfl⟩ := iso.surjective x
  obtain ⟨v,rfl⟩ := iso.surjective y
  change linked _ (embed (iso u)) (embed (iso v))
  rw [inv,inv]
  rcases u with i|i <;> rcases v with j|j
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    change s (a i)≠s (a j) at ne
    exact (ne ((side_of s false lh i).trans (side_of s false lh j).symm)).elim
  · exact ok i j rel
  · exact BKWVertexGraph.swap _ (ok j i (BKWVertexGraph.swap G rel))
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    change s (number s true rh i).val≠s (number s true rh j).val at ne
    exact (ne ((side_of s true rh i).trans (side_of s true rh j).symm)).elim

end MathPapers.Combinatorics.BKWFourFiveTransfer
