import MathPapers.Combinatorics.JMSBoundRows

/-! A repeated pair in the support core is a double pair with an external row. -/
namespace MathPapers.Combinatorics.JMSBoundParallel
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenChoice BKWCrownEdgeRows
  BKWCrownEdgeFill BKWCoreSets BKWShannon JMSPasteCubic BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWSevenPaint BKWSevenState
variable {n m : ℕ}

theorem duplicate (G : Multi n m) (hs : ¬ BKWRectangleSubgraphs.simple G) :
    ∃ x y, linked G x y ∧ 2 ≤ mult G x y := by
  by_contra! h
  apply hs
  intro e f eq
  have link : linked G (G.first.get e) (G.second.get e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  have one : (bundle G (G.first.get e) (G.second.get e)).card ≤ 1 :=
    Nat.le_of_lt_succ (h _ _ link)
  apply card_le_one.mp one e ((mem_bundle G).mpr ⟨Or.inl rfl,Or.inr rfl⟩) f
  apply (mem_bundle G).mpr
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨Or.inl a,Or.inr b⟩
  · exact ⟨Or.inr a,Or.inl b⟩

theorem spare (G : Multi n m) (two : minTwo G univ) {x y}
    (link : linked G x y) : ∃ e, incident G x e ∧ ¬ incident G y e := by
  have pair : 2 ≤ sdeg G x := two x (mem_univ _)
  have ne : x ≠ y := by rintro rfl; exact BKWVertexGraph.no_self G x link
  have bound := distinct_bound G ne
  by_contra! h
  have eq : bundle G x y = BKWCut.star G x :=
    filter_true_of_mem fun e he => h e (mem_filter.mp he).2
  have same : mult G x y = d G x := congrArg Finset.card eq
  omega

theorem repeated (G : Multi n m) (cap : maxDegree G ≤ 3) (two : minTwo G univ)
    (small : Smaller G) (hs : ¬ BKWRectangleSubgraphs.simple G) : totalChoosable G 5 := by
  obtain ⟨x,y,link,many⟩ := duplicate G hs
  obtain ⟨e,hit,far⟩ := spare G two link
  have ne : x ≠ y := by rintro rfl; exact BKWVertexGraph.no_self G x link
  have pair : 2 ≤ sdeg G x := two x (mem_univ _)
  have bound := distinct_bound G ne
  have dx : d G x ≤ 3 := (star_le G x).trans cap
  have dy : d G y ≤ 3 := (star_le G y).trans cap
  let D : Active n m := insert (Sum.inr e) (cluster G x y)
  have proper : edges Dᶜ ≠ univ := by
    intro eq
    have mem : e ∈ edges Dᶜ := by rw [eq]; exact mem_univ _
    simp [edges,D] at mem
  apply JMSPasteCubic.reduce G small D (BKWCrownBundle.holds G hit) proper
  intro L supply w ok
  exact BKWCrownBundleRoom.finish G (k := 5) link hit far (by omega) (by omega)
    (by omega) (by omega) L supply w ok

end MathPapers.Combinatorics.JMSBoundParallel
