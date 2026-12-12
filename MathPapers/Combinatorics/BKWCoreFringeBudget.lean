import MathPapers.Combinatorics.BKWCoreListProfile

/-! A simple fringe vertex has at most one surviving edge when peeled.
Parallel rows can alternatively be bounded by the multiplicity to its parent. -/
namespace MathPapers.Combinatorics.BKWCoreFringeBudget

open Finset BKWCut BKWShannon BKWVertexGraph BKWSevenPaint BKWCoreSets BKWCoreLeaf
open BKWForestRank BKWCoreFill BKWCoreListProfile BKWRectangleSubgraphs
variable {n m : ℕ}

def bundle (G : Multi n m) (x y : Fin n) :=
  univ.filter (fun e => s(G.first.get e,G.second.get e) = s(x,y))

theorem row_mem {G : Multi n m} {S : Nodes n} {x e} (he : e ∈ survivingRows G S x) :
    addRow G S x e := ⟨(mem_filter.mp (mem_filter.mp he).1).2.1,
      (mem_filter.mp (mem_filter.mp he).1).2.2,(mem_filter.mp he).2⟩

theorem bundle_bound (G : Multi n m) (S : Nodes n) (x : Fin n) (leaf : (nbr G S x).card ≤ 1) {k : ℕ}
    (cap : ∀ y, (bundle G x y).card ≤ k) : (survivingRows G S x).card ≤ k := by
  by_cases some : (survivingRows G S x).Nonempty
  · obtain ⟨e,he⟩ := some
    have le : survivingRows G S x ⊆ bundle G x (BKWSevenState.opposite G x e) := by
      intro f hf
      have a := row_mem he
      have b := row_mem hf
      have eq := card_le_one.mp leaf _ (other_mem G a) _ (other_mem G b)
      apply mem_filter.mpr
      refine ⟨mem_univ _,Sym2.eq_iff.mpr ?_⟩
      rcases BKWSevenAlternator.ends G b.2.2 with ⟨hf,ho⟩ | ⟨hf,ho⟩
      · exact Or.inl ⟨hf.symm,(eq.trans ho).symm⟩
      · exact Or.inr ⟨(eq.trans ho).symm,hf.symm⟩
    exact (card_le_card le).trans (cap _)
  · rw [not_nonempty_iff_eq_empty.mp some,card_empty]
    exact Nat.zero_le _

theorem simple_bundle (G : Multi n m) (hs : simple G) (x y : Fin n) :
    (bundle G x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  exact hs ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

theorem enough (G : Multi n m) (L : Item n m → List ℕ) {S : Nodes n} {x : Fin n} {k : ℕ}
    (leaf : (nbr G S x).card ≤ 1) (cap : ∀ y, (bundle G x y).card ≤ k)
    (budget : k+2 ≤ (L (.inl x)).toFinset.card) : room G L S x := by
  have b := bundle_bound G S x leaf cap
  unfold room
  omega

theorem simple_room (G : Multi n m) (L : Item n m → List ℕ) (hs : simple G) {S : Nodes n} {x : Fin n}
    (leaf : (nbr G S x).card ≤ 1) (budget : 3 ≤ (L (.inl x)).toFinset.card) : room G L S x :=
  enough G L leaf (simple_bundle G hs x) budget


end MathPapers.Combinatorics.BKWCoreFringeBudget
