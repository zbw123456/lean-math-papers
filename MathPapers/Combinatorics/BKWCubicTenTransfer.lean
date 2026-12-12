import MathPapers.Combinatorics.BKWCubicTenHostFamily
import MathPapers.Combinatorics.BKWCubicTenBoardCover
import MathPapers.Combinatorics.BKWCubicTenShores

/-! Convert an arbitrary balanced simple endpoint graph of minimum
degree two and maximum degree three to the five-by-five certificate. -/
namespace MathPapers.Combinatorics.BKWCubicTenTransfer
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWRectangleComponents BKWFourFiveTransfer
open BKWCubicTenBoardData BKWCubicTenBoardProof
variable {n m k : ℕ}

theorem joined (s : Fin n → Bool) (a b : ℕ) (lh : (shoreSet s false).card=a) (rh : (shoreSet s true).card=b) :
    Function.Bijective (Sum.elim (fun i => (number s false lh i).val) (fun j => (number s true rh j).val)) := by
  refine ⟨?_,?_⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl ((number s false lh).injective (Subtype.ext h))
    · have eq := congrArg s h; simp [side_of] at eq
    · have eq := congrArg s h; simp [side_of] at eq
    · exact congrArg Sum.inr ((number s true rh).injective (Subtype.ext h))
  · intro x
    cases hx : s x with
    | false =>
        obtain ⟨i,hi⟩ := covered s false lh hx
        exact ⟨.inl i,hi⟩
    | true =>
        obtain ⟨i,hi⟩ := covered s true rh hx
        exact ⟨.inr i,hi⟩

theorem number_filter (s : Fin n → Bool) (b : Bool) (h : (shoreSet s b).card=k)
    (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter (fun i => P (number s b h i).val)).card=((shoreSet s b).filter P).card := by
  let f (i) := (number s b h i).val
  let T := univ.filter (fun i => P (f i))
  have eq : T.image f=(shoreSet s b).filter P := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨(number s b h i).property,(mem_filter.mp hi).2⟩
    · intro hy
      obtain ⟨h0,h1⟩ := mem_filter.mp hy
      obtain ⟨i,rfl⟩ := covered s b h (mem_filter.mp h0).2
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h1⟩,rfl⟩
  exact (card_image_of_injective T (Subtype.val_injective.comp (number s b h).injective)).symm.trans (congrArg Finset.card eq)

theorem degree_count (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (h : (shoreSet s b).card=5) (x) (op : s x= !b) :
    count (fun i => decide (linked G x (number s b h i).val))=(star G x).card := by
  rw [count_eq]
  simp only [decide_eq_true_eq]
  rw [number_filter s b h (fun y => linked G x y)]
  have eq : (shoreSet s b).filter (fun y => linked G x y)=nbr G univ x := by
    ext y
    simp only [mem_filter,shoreSet,nbr,mem_univ,true_and]
    constructor
    · exact And.right
    · intro link
      have ne := bp x (mem_univ _) y (mem_univ _) link
      exact ⟨by cases b <;> cases a : s y <;> simp_all,link⟩
  rw [eq]
  exact BKWEightConfigurations.neighbor_count (BKWCubicTableIndex.key_simple G hs) x

theorem transfer (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (lh : (shoreSet s false).card=5) (rh : (shoreSet s true).card=5)
    (h : Fin 5) (rows cols : Fin 5 → Fin 5) (li : Function.Injective rows) (ri : Function.Injective cols)
    (cells : ∀ i j, linked G (number s false lh i).val (number s true rh j).val →
      target h (rows i) (cols j)=true) : mixedChoosable G 5 4 := by
  let a := fun i => (number s false lh i).val
  let b := fun i => (number s true rh i).val
  let iso := Equiv.ofBijective (Sum.elim a b) (joined s 5 5 lh rh)
  let l := Equiv.ofBijective rows ⟨li,Finite.surjective_of_injective li⟩
  let r := Equiv.ofBijective cols ⟨ri,Finite.surjective_of_injective ri⟩
  let dest := (Equiv.sumCongr l r).trans BKWCubicTenHostFamily.place
  let embed := iso.symm.trans dest
  have inv (u) : embed (iso u)=dest u := by simp [embed]
  have ok (i j) (rel : linked G (a i) (b j)) :
      linked (BKWCubicTenHostFamily.graph h) (dest (.inl i)) (dest (.inr j)) :=
    BKWCubicTenHostFamily.link h (rows i) (cols j) (cells i j rel)
  apply BKWCubicSubgraph.subgraph G (BKWCubicTenHostFamily.graph h) embed.toEmbedding hs _ (BKWCubicTenHostFamily.lists h)
  intro x y rel
  obtain ⟨u,rfl⟩ := iso.surjective x
  obtain ⟨v,rfl⟩ := iso.surjective y
  change linked _ (embed (iso u)) (embed (iso v))
  rw [inv,inv]
  rcases u with i|i <;> rcases v with j|j
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    exact (ne ((side_of s false lh i).trans (side_of s false lh j).symm)).elim
  · exact ok i j rel
  · exact BKWVertexGraph.swap _ (ok j i (BKWVertexGraph.swap G rel))
  · have ne := bp _ (mem_univ _) _ (mem_univ _) rel
    exact (ne ((side_of s true rh i).trans (side_of s true rh j).symm)).elim

theorem balanced (checked : BKWCubicTenBoardCover.Checked) (G : Multi n m) (hs : simple G)
    (s : Fin n → Bool) (bp : twoColor G univ s) (low : ∀ x, 2≤(star G x).card)
    (cap : ∀ x, (star G x).card≤3) (lh : (shoreSet s false).card=5) (rh : (shoreSet s true).card=5) :
    mixedChoosable G 5 4 := by
  let a := fun i => (number s false lh i).val
  let b := fun i => (number s true rh i).val
  let R (i j : Fin 5) := decide (linked G (a i) (b j))
  have rowDegree (i) : count (R i)=(star G (a i)).card := degree_count G hs s bp true rh _ (side_of s false lh i)
  have colDegree (j) : count (fun i => R i j)=(star G (b j)).card := by
    have eq : (fun i => R i j)=(fun i => decide (linked G (b j) (a i))) := by
      funext i
      simp only [R,decide_eq_decide]
      exact ⟨BKWVertexGraph.swap G,BKWVertexGraph.swap G⟩
    rw [eq]
    exact degree_count G hs s bp false lh _ (side_of s true rh j)
  have hardCount : count (fun i => decide (count (R i)=3))=(BKWTwoHighShore.hard G (fun x => !(s x))).card := by
    rw [count_eq]
    simp only [decide_eq_true_eq,rowDegree]
    have eq : (univ.filter (fun i => (star G (a i)).card=3))=univ.filter (fun i => 3≤(star G (a i)).card) := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      have := cap (a i); omega
    rw [eq]
    change (univ.filter (fun i => 3≤(star G (number s false lh i).val).card)).card=_
    rw [number_filter s false lh (fun x => 3≤(star G x).card)]
    simp [BKWTwoHighShore.hard,shoreSet]
  by_cases high : 3≤count (fun i => decide (count (R i)=3))
  · have degrees (i) : count (R i)=2 ∨ count (R i)=3 := by rw [rowDegree]; have := low (a i); have := cap (a i); omega
    have columns (j) : 2≤count (fun i => R i j) ∧ count (fun i => R i j)≤3 := by rw [colDegree]; exact ⟨low _,cap _⟩
    obtain ⟨h,l,r,li,ri,sub⟩ := BKWCubicTenBoardCover.cover checked R degrees columns high
    exact transfer G hs s bp lh rh h l r li ri (fun i j edge => sub i j (decide_eq_true edge))
  · rw [hardCount] at high
    intro V E hv he
    exact BKWTwoHighShore.mixed G (fun x => !(s x)) (flip G bp) cap (by omega) V E hv
      (fun e => (by decide : 3≤4).trans (he e))

end MathPapers.Combinatorics.BKWCubicTenTransfer
