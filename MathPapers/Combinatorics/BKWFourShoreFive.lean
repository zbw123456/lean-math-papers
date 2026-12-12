import MathPapers.Combinatorics.ACKFourPairBoundary
import MathPapers.Combinatorics.BKWHardShore

/-! Four vertices on the first shore suffice at maximum degree five,
regardless of the number of vertices on the other shore. -/
namespace MathPapers.Combinatorics.BKWFourShoreFive
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs
variable {n m : ℕ}

def fullColumns (G : Multi n m) (s : Fin n → Bool) := (shoreSet s true).filter (fun x => 4≤(star G x).card)

theorem universal (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) {y} (hy : y∈fullColumns G s) : nbr G univ y=shoreSet s false := by
  obtain ⟨yr,degree⟩ := mem_filter.mp hy
  have py : s y=true := (mem_filter.mp yr).2
  apply eq_of_subset_of_card_le
  · intro x hx
    have diff := bp y (mem_univ _) x (mem_univ _) (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,by cases a : s x <;> simp_all⟩
  · rw [width,BKWEightConfigurations.neighbor_count (BKWCubicTableIndex.key_simple G hs)]
    exact degree

theorem full_bound (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (cap : maxDegree G≤5) : (fullColumns G s).card<6 := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(shoreSet s false).card)
  have sub : fullColumns G s ⊆ nbr G univ x := by
    intro y hy
    have linked := (mem_filter.mp ((universal G hs s bp width hy).symm ▸ hx : x∈nbr G univ y)).2
    exact mem_filter.mpr ⟨mem_univ _,BKWVertexGraph.swap G linked⟩
  have bound := (card_le_card sub).trans ((neighbor_degree G univ x).trans ((BKWSectionSeven.degree_le_max G x).trans cap))
  omega

theorem local_profile (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (cap : maxDegree G≤5) (V : Input n ℕ) (E : Input m ℕ)
    (hl : ∀ x∈shoreSet s false, (star G x).card+2≤(V.get x).toFinset.card)
    (hf : ∀ y∈fullColumns G s, (star G y).card+3≤(V.get y).toFinset.card)
    (ht : ∀ y∈shoreSet s true, y∉fullColumns G s → 2*(star G y).card+1≤(V.get y).toFinset.card)
    (he : ∀ e, endpointMax G e≤(E.get e).toFinset.card) : ∃ z, totalLegal G V E z := by
  apply BKWHardShore.local_edges_first G s bp (fullColumns G s) V E _ hl hf _ he
  · rw [width]
    exact ACKFourPairThreshold.positive (full_bound G hs s bp width cap)
  · intro y hy out
    have := ht y hy out
    have := neighbor_degree G univ y
    omega

theorem mixed (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (cap : maxDegree G≤5) : mixedChoosable G 7 5 := by
  intro V E hv he
  apply local_profile G hs s bp width cap V E
  · intro x _
    have := (BKWSectionSeven.degree_le_max G x).trans cap
    have := hv x
    omega
  · intro y hy
    have sy : s y=true := (mem_filter.mp (mem_filter.mp hy).1).2
    have deg := degree_le_opposite G hs s bp y
    simp only [sy,Bool.not_true,width] at deg
    have := hv y
    omega
  · intro y hy h
    have deg : (star G y).card<4 := by by_contra! h'; exact h (mem_filter.mpr ⟨hy,h'⟩)
    have := hv y
    omega
  · exact fun e => (max_le ((BKWSectionSeven.degree_le_max G _).trans cap)
      ((BKWSectionSeven.degree_le_max G _).trans cap)).trans (he e)

end MathPapers.Combinatorics.BKWFourShoreFive
