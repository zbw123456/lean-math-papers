import MathPapers.Combinatorics.BKWCrownSplit

/-! Connectivity of every minimum-order witness for a gap of at least two. -/
namespace MathPapers.Combinatorics.BKWCrownSplitFirst
open Finset BKWCut BKWVertexGraph BKWCoreInduced BKWCoreSets BKWNineRestriction
  BKWCrownSplitTable BKWCrownSplit BKWCrownWitness CGMNColorGap
variable {n m : ℕ} {strict : Bool}

theorem size_lt (S : Nodes n) (proper : S ≠ univ) : size S < n := by
  have sub : S ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,proper⟩
  have strict : S.card < n := by simpa using card_lt_card sub
  let f : Fin (size S) → ↥S := fun x => ⟨embed _ x,member ..⟩
  have inj : Function.Injective f := fun _ _ h => (embed _).injective (congrArg Subtype.val h)
  exact lt_of_le_of_lt (by simpa using Fintype.card_le_of_injective f inj) strict

theorem first_connected (G : Multi n m) (first : First strict G) : connected G univ := by
  intro S _ ne proper
  by_contra no
  have closed : Closed G S := by
    intro x hx y link
    exact by_contradiction fun hy => no ⟨x,hx,y,mem_univ _,hy,link⟩
  have other : Sᶜ ≠ univ := by
    intro he
    obtain ⟨x,hx⟩ := ne
    exact (mem_compl.mp (show x ∈ Sᶜ by rw [he]; exact mem_univ _)) hx
  have a := first_induced G first S (size_lt S proper)
  have b := first_induced G first Sᶜ (size_lt Sᶜ other)
  have := either_side G closed first.1.2
  omega

theorem connected_iff : (∃ n, AtOrder strict n) ↔
    ∃ n m, ∃ G : Multi n m, First strict G ∧ connected G univ ∧ minTwo G univ ∧
      (¬ ∃ s, twoColor G univ s) ∧ totalNumber G ≤ edgeListNumber G ∧
      ∀ S : Nodes n, size S < n → totalListNumber (induced G S) ≤ totalNumber (induced G S) + 1 := by
  constructor
  · intro h
    obtain ⟨n,m,G,ok,rest⟩ := reduction.mp h
    exact ⟨n,m,G,ok,first_connected G ok,rest⟩
  · rintro ⟨n,m,G,ok,_⟩
    exact ⟨n,m,G,ok.1⟩

end MathPapers.Combinatorics.BKWCrownSplitFirst
