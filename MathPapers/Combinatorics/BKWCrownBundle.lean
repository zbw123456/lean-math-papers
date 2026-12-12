import MathPapers.Combinatorics.BKWCrownBundleRoom

/-! No pair joined by Δ−1 rows in a lexicographically minimal gap-two witness. -/
namespace MathPapers.Combinatorics.BKWCrownBundle
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWCrownWitness BKWCrownEdge
  BKWCrownEdgeRows CGMNColorGap BKWCrownNumbers BKWCrownNumbersPalette
  BKWCoreInduced BKWNineRestriction BKWCrownSplitFirst BKWSevenChoice
variable {n m : ℕ} {strict : Bool}

theorem row_subset (G : Multi n m) (ok : Critical strict G) (A : Nodes m) (proper : A ≠ univ) :
    totalChoosable (select G A) (totalNumber G + 1) := by
  have gap : totalListNumber (select G A) ≤ totalNumber (select G A) + 1 := by
    by_contra! h
    exact not_le_of_gt (size_lt _ proper) (ok.2 _ (select G A)
      ⟨fun hs => select_simple G A (ok.1.1.1 hs),by omega⟩)
  have le : totalNumber (select G A) ≤ totalNumber G :=
    (ordinary_min _).2 (select_ordinary G A (ordinary_min G).1)
  exact lists_mono _ (list_min _).1 (gap.trans (Nat.add_le_add_right le 1))

theorem holds (G : Multi n m) {x y e} (hit : incident G x e) :
    held G (insert (Sum.inr e) (cluster G x y))ᶜ := by
  intro f a b
  have clear : ¬ incident G x f := by
    intro inc
    rcases inc with rfl|rfl
    · simp [cluster] at a
    · simp [cluster] at b
  exact mem_compl.mpr (by
    simp [cluster,mem_bundle,clear]
    rintro rfl
    exact clear hit)

theorem external (G : Multi n m) (ok : Critical strict G) {x y} (link : linked G x y) :
    ∃ e, incident G x e ∧ ¬ incident G y e := by
  have two := first_degree G ok.1 x (mem_univ _)
  have ne : x ≠ y := by rintro rfl; exact BKWVertexGraph.no_self G x link
  have bound := distinct_bound G ne
  by_contra! h
  have eq : bundle G x y = BKWCut.star G x :=
    filter_true_of_mem fun e he => h e (mem_filter.mp he).2
  have same : mult G x y = d G x := congrArg Finset.card eq
  change 2 ≤ sdeg G x at two
  omega

theorem pair_bound (G : Multi n m) (ok : Critical strict G) {x y} (link : linked G x y) :
    mult G x y + 2 ≤ max (d G x) (d G y) := by
  by_contra! no
  obtain ⟨e,hit,far⟩ := external G ok link
  have ne : x ≠ y := by rintro rfl; exact BKWVertexGraph.no_self G x link
  have two := first_degree G ok.1 x (mem_univ _)
  change 2 ≤ sdeg G x at two
  have bound := distinct_bound G ne
  have le : d G x ≤ maxDegree G := star_le G x
  have base := CGMNBipartiteGap.degree_plus_one G (Fin.pos x)
  let S : Active n m := (insert (Sum.inr e) (cluster G x y))ᶜ
  have proper : edges S ≠ univ := by
    intro eq
    have mem : e ∈ edges S := by rw [eq]; exact mem_univ _
    simp [edges,S] at mem
  have possible : totalChoosable G (totalNumber G+1) := by
    intro V E hv he
    obtain ⟨⟨v,c⟩,good⟩ := row_subset G ok _ proper V (takeInput (edges S) E) hv
      (by simpa using fun i => he (embed (edges S) i))
    have valid := back G S (holds G hit) V E v c good
    have supply (i : Item n m) : totalNumber G+1 ≤ (lists V E i).toFinset.card := by
      cases i with
      | inl a => exact hv a
      | inr b => exact he b
    obtain ⟨w,done⟩ := BKWCrownBundleRoom.finish G link hit far (by omega) (by omega)
      (by omega) (by omega) _ supply _ valid
    obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result G V E w done
    exact ⟨(a,b),legal⟩
  have num : totalListNumber G ≤ totalNumber G + 1 := (list_min G).2 possible
  have := ok.1.1.2
  omega

theorem multiplicity (G : Multi n m) (ok : Critical strict G) {x y} (link : linked G x y) :
    mult G x y + 2 ≤ maxDegree G :=
  (pair_bound G ok link).trans (max_le (star_le G x) (star_le G y))

theorem subcubic (G : Multi n m) (ok : Critical strict G) (low : maxDegree G ≤ 3) {x y}
    (link : linked G x y) : mult G x y ≤ 1 := by
  have := multiplicity G ok link
  omega

theorem subcubic_simple (G : Multi n m) (ok : Critical strict G) (low : maxDegree G ≤ 3) :
    BKWRectangleSubgraphs.simple G := by
  intro e f eq
  have link : linked G (G.first.get e) (G.second.get e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  apply card_le_one.mp (subcubic G ok low link) e ((mem_bundle G).mpr ⟨Or.inl rfl,Or.inr rfl⟩) f
  apply (mem_bundle G).mpr
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨Or.inl a,Or.inr b⟩
  · exact ⟨Or.inr a,Or.inl b⟩

theorem cubic_case (G : Multi n m) (ok : Critical strict G) (low : maxDegree G ≤ 3) :
    BKWRectangleSubgraphs.simple G ∧ (∀ x, d G x = 3) ∧ totalNumber G = 4 ∧ totalListNumber G = 6 := by
  have h := ok.1.1.2
  have non : 0 < n := by
    by_contra! no
    have eq : n = 0 := by omega
    subst n
    have := CGMNBipartiteGap.no_vertices G
    omega
  have := CGMNBipartiteGap.degree_plus_one G non
  have := BKWCrownBrooks.positive_gap G (by omega)
  refine ⟨subcubic_simple G ok low,fun x => ?_,by omega,by omega⟩
  exact le_antisymm ((star_le G x).trans low) (BKWCrownBrooksCritical.minimum_three G ok x)

end MathPapers.Combinatorics.BKWCrownBundle
