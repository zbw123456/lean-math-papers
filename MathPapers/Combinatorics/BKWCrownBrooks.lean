import MathPapers.Combinatorics.BKWCrownBrooksPaint

/-! A conflict-degree list bound via precolouring. -/
namespace MathPapers.Combinatorics.BKWCrownBrooks
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWSevenChoice
  BKWShannon BKWCrownBrooksPaint BKWCrownNumbers BKWCrownNumbersPalette CGMNColorGap
  BKWCrownSplit BKWCrownSplitTable BKWCrownSplitFirst BKWCoreReduction BKWCoreInduced
variable {n m k : ℕ}

theorem conflict_bound (G : Multi n m) (t : Item n m) :
    (neighbors G univ t).card ≤ 2*maxDegree G := by
  let U : Active n m := univ
  cases t with
  | inl v =>
    exact (vertex_neighbors G U (fun _ _ _ => mem_univ _) (x := v) (mem_univ _)).trans
      (Nat.mul_le_mul_left _ (degree_le G _ _))
  | inr e =>
    have le := edge_neighbors G U (e := e) (mem_univ _)
    have cap : (verticesOn U (G.first.get e) (G.second.get e)).card ≤ 2 := by
      unfold verticesOn
      apply (card_le_card (inter_subset_left ..)).trans
      exact (card_insert_le ..).trans (by simp)
    have := degree_le G (edges U) (G.first.get e)
    have := degree_le G (edges U) (G.second.get e)
    change (neighbors G U _).card ≤ _
    omega

theorem connected_upper (G : Multi n m) (con : connected G univ)
    (ord : totalNumber G ≤ k) (lim : 2*maxDegree G ≤ k) : totalChoosable G k := by
  cases n with
  | zero => exact BKWCrownNumbersThreshold.no_vertices G
  | succ n =>
    intro V E hv he
    have cap (a : Item (n+1) m) : (neighbors G univ a).card ≤ (lists V E a).toFinset.card := by
      apply ((conflict_bound G a).trans lim).trans
      cases a with
      | inl v => exact hv v
      | inr e => exact he e
    obtain ⟨w,ok⟩ := colour G con (lists V E) (.inl 0) (ordinary_mono _ (ordinary_min G).1 ord) (hv 0) cap
    obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result G V E w ok
    exact ⟨(a,b),legal⟩

theorem upper (G : Multi n m) (ord : totalNumber G ≤ k) (lim : 2*maxDegree G ≤ k) :
    totalChoosable G k := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases con : connected G univ
    · exact connected_upper G con ord lim
    unfold connected at con
    push_neg at con
    obtain ⟨S,_,ne,proper,no⟩ := con
    have closed : Closed G S := by
      intro x hx y link
      exact by_contradiction fun hy => no x hx y (mem_univ _) hy link
    have other : Sᶜ ≠ univ := by
      intro he
      obtain ⟨x,hx⟩ := ne
      exact (mem_compl.mp (show x ∈ Sᶜ by rw [he]; exact mem_univ _)) hx
    rw [ordinary_max G closed,max_le_iff] at ord
    exact (BKWCrownSplit.list_iff G closed).mpr
      ⟨ih _ (size_lt S proper) _ ord.1 ((Nat.mul_le_mul_left _ (max_induced G S)).trans lim),
       ih _ (size_lt Sᶜ other) _ ord.2 ((Nat.mul_le_mul_left _ (max_induced G Sᶜ)).trans lim)⟩

theorem list_bound (G : Multi n m) :
    totalListNumber G ≤ max (totalNumber G) (2*maxDegree G) :=
  (list_min G).2 (upper G (le_max_left ..) (le_max_right ..))

theorem positive_gap (G : Multi n m) (h : totalNumber G < totalListNumber G) :
    totalListNumber G ≤ 2*maxDegree G := by
  have := list_bound G
  omega

end MathPapers.Combinatorics.BKWCrownBrooks
