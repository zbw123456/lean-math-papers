import MathPapers.Combinatorics.BKWMixedPackShore

namespace MathPapers.Combinatorics.BKWMixedPackLight
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWThresholdDense BKWThresholdCross

theorem absent (G : Multi n m) (S : Nodes n) {i}
    (hi : i ∉ afterRows G S) : G.first.get i ∉ S ∧ G.second.get i ∉ S := by
  by_cases a : G.first.get i ∈ S <;> by_cases b : G.second.get i ∈ S <;>
    simp [afterRows,BKWThresholdCross.cross,rows,a,b] at hi ⊢

theorem light (G : Multi n m) (cap : maxDegree G ≤ 3) (stop : IrreducibleCut G 3)
    {a c} (ac : linked G a c) (da : d G a ≤ 2) (dc : d G c ≤ 2) : False := by
  let S : Nodes n := {a,c}ᶜ
  have bound {u} (hu : u ∉ S) : degree G univ u ≤ 2 := by
    have q : u=a ∨ u=c := by simp [S] at hu; tauto
    rcases q with rfl|rfl
    · exact da
    · exact dc
  obtain ⟨i,p⟩ := ac
  have ni : i ∉ BKWThresholdCross.cross G S := by
    rcases p with ⟨p,q⟩|⟨p,q⟩ <;> simp [BKWThresholdCross.cross,S,p,q]
  have side {u} (hu : u ∉ S) : degree G (BKWThresholdCross.cross G S) u ≤ 1 := by
    have hit : incident G u i := by
      have q : u=a ∨ u=c := by simp [S] at hu; tauto
      rcases q with rfl|rfl <;> rcases p with ⟨p,q⟩|⟨p,q⟩ <;> simp [incident,p,q]
    have sub : insert i (incidentRows G (BKWThresholdCross.cross G S) u) ⊆ incidentRows G univ u :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,hit⟩)
        (filter_subset_filter _ (subset_univ _))
    have r := (card_le_card sub).trans (bound hu)
    rw [card_insert_of_not_mem (show i ∉ incidentRows G (BKWThresholdCross.cross G S) u from fun j => ni (mem_filter.mp j).1)] at r
    exact Nat.le_of_succ_le_succ r
  have yes : Admissible G 3 S := by
    refine ⟨?_,?_,?_⟩
    · intro u hu
      have := bound hu
      have := BKWThresholdAlternating.few G u
      omega
    · intro j hj
      have := bound (absent G S hj).1
      have := bound (absent G S hj).2
      omega
    · intro j hj x y r hx _
      have hit : incident G y j := by
        rcases r with ⟨_,q⟩|⟨_,q⟩
        · exact .inr q
        · exact .inl q
      have miss : j ∉ rows G S := fun k => disjoint_left.mp (BKWThresholdCross.disjoint G S) k hj
      have sub : insert j (incidentRows G (rows G S) y) ⊆ BKWCut.star G y :=
        insert_subset (mem_filter.mpr ⟨mem_univ _,hit⟩) (filter_subset_filter _ (subset_univ _))
      have sz := (card_le_card sub).trans ((star_le G y).trans cap)
      rw [card_insert_of_not_mem (show j ∉ incidentRows G (rows G S) y from fun k => miss (mem_filter.mp k).1)] at sz
      have := side hx
      unfold degree at *
      omega
  have ha : a ∉ S := by simp [S]
  exact ha (by rw [stop _ yes]; exact mem_univ _)

end MathPapers.Combinatorics.BKWMixedPackLight
