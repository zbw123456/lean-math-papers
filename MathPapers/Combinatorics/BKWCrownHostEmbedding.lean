import MathPapers.Combinatorics.BKWCrownGeneralGraph
import MathPapers.Combinatorics.BKWCubicSubgraph
import MathPapers.Combinatorics.BKWBalancedOrder

/-! A perfect matching of nonedges identifies the two shores. Label the
matched pairs by a common index and embed into the indexed crown. -/
namespace MathPapers.Combinatorics.BKWCrownHostEmbedding

open Finset BKWCut BKWBalancedOrder BKWVertexGraph BKWCrownGeneralGraph
  BKWRectangleSubgraphs BKWSectionSevenQuestions
variable {n m d : ℕ}

abbrev Side (s : Fin n → Bool) (b : Bool) := ↥(shoreSet s b)

def MissingMatching (G : Multi n m) (s : Fin n → Bool) :=
  ∃ σ : Side s false ≃ Side s true, ∀ x, ¬linked G x.val (σ x).val

theorem side_of {s : Fin n → Bool} {b : Bool} (x : Side s b) : s x.val = b :=
  (mem_filter.mp x.property).2

def join (s : Fin n → Bool) (e : Fin (d+1) ≃ Side s false) (σ : Side s false ≃ Side s true) :
    Fin (d+1) ⊕ Fin (d+1) → Fin n :=
  Sum.elim (fun i => (e i).val) (fun i => (σ (e i)).val)

theorem join_bijective (s : Fin n → Bool) (e : Fin (d+1) ≃ Side s false)
    (σ : Side s false ≃ Side s true) : Function.Bijective (join s e σ) := by
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (e.injective (Subtype.ext h))
    · have eq := congrArg s h
      simp only [join,Sum.elim_inl,Sum.elim_inr,side_of] at eq
      contradiction
    · have eq := congrArg s h
      simp only [join,Sum.elim_inl,Sum.elim_inr,side_of] at eq
      contradiction
    · exact congrArg Sum.inr (e.injective (σ.injective (Subtype.ext h)))
  · intro x
    cases h : s x with
    | false =>
      let y : Side s false := ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      exact ⟨.inl (e.symm y),congrArg Subtype.val (e.apply_symm_apply y)⟩
    | true =>
      let y : Side s true := ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      exact ⟨.inr (e.symm (σ.symm y)),congrArg Subtype.val ((e.trans σ).apply_symm_apply y)⟩

theorem embed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (size : (shoreSet s false).card = d+1) (matchable : MissingMatching G s) :
    ∃ v : Fin n ≃ Vertex d, ∀ x y, linked G x y → linked (graph d) (v x) (v y) := by
  obtain ⟨σ,miss⟩ := matchable
  let e := ((shoreSet s false).equivFin.trans (finCongr size)).symm
  let iso := Equiv.ofBijective (join s e σ) (join_bijective s e σ)
  let v : Fin n ≃ Vertex d := iso.symm.trans finSumFinEquiv
  have inv (u) : v (iso u) = finSumFinEquiv u := by simp [v]
  have ok (i j : Fin (d+1)) (h : linked G (e i).val (σ (e j)).val) :
      linked (graph d) (L i) (R j) :=
    (cross_iff i j).mpr fun eq => miss (e i) (eq ▸ h)
  refine ⟨v,?_⟩
  intro x y h
  obtain ⟨a,rfl⟩ := iso.surjective x
  obtain ⟨b,rfl⟩ := iso.surjective y
  rw [inv,inv]
  have diff := bp _ (mem_univ _) _ (mem_univ _) h
  change s (join s e σ a) ≠ s (join s e σ b) at diff
  rcases a with i|i <;> rcases b with j|j
  · exact (diff ((side_of (e i)).trans (side_of (e j)).symm)).elim
  · exact ok i j h
  · exact BKWVertexGraph.swap _ (ok j i (BKWVertexGraph.swap _ h))
  · exact (diff ((side_of (σ (e i))).trans (side_of (σ (e j))).symm)).elim

theorem restrict (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (size : (shoreSet s false).card = d+1) (matchable : MissingMatching G s)
    {a b : ℕ} (host : mixedChoosable (graph d) a b) : mixedChoosable G a b := by
  obtain ⟨v,links⟩ := embed G s bp size matchable
  exact BKWCubicSubgraph.subgraph G (graph d) v.toEmbedding hs links host

end MathPapers.Combinatorics.BKWCrownHostEmbedding
