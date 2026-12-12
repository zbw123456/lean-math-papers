import MathPapers.Combinatorics.JMSPasteCubic

/-! Reduction along proper subsets of rows. This step keeps isolated vertices. -/
namespace MathPapers.Combinatorics.JMSBoundRows
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenChoice BKWCrownEdgeRows
  BKWCrownEdgeFill BKWCoreSets BKWShannon JMSPasteCubic BKWForestBundles
variable {n m : ℕ}

theorem select_bound (G : Multi n m) (A : Nodes m) : maxDegree (select G A) ≤ maxDegree G := by
  apply Finset.sup_le
  intro x _
  have sub : (BKWCut.star (select G A) x).image (embed A) ⊆ BKWCut.star G x := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    simpa [BKWCut.star,incident] using hi
  have le := card_le_card sub
  rw [card_image_of_injective _ (embed A).injective] at le
  exact le.trans (star_le G x)

theorem low (G : Multi n m) (cap : maxDegree G ≤ 3) (two : minTwo G univ)
    (small : Smaller G) {x} (hx : (BKWCut.star G x).card ≤ 2) : totalChoosable G 5 := by
  have pair := two x (mem_univ _)
  obtain ⟨y,mem⟩ := card_pos.mp (show 0 < (nbr G univ x).card from by omega)
  obtain ⟨e,ends⟩ := (mem_filter.mp mem).2
  have inc : incident G x e := ends.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.2.symm)
  have hy := (star_le G y).trans cap
  have proper : univ.erase e ≠ (univ : Nodes m) := by
    intro eq
    exact not_mem_erase e univ (eq.symm ▸ mem_univ _)
  apply light G inc (by omega) _ (small _ proper)
  rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> omega

end MathPapers.Combinatorics.JMSBoundRows
