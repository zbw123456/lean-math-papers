import MathPapers.Combinatorics.BKWThresholdObstruction

/-! Restore all rows touching the omitted independent set by one BKW batch. -/
namespace MathPapers.Combinatorics.BKWThresholdCut
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWSevenState BKWSevenPaint
  BKWSevenBlock BKWSevenBatch BKWSevenAlternator BKWBipartitePart BKWThresholdPeel
variable {n m D : ℕ}

def middle (S : Nodes n) : Active n m := S.disjSum univ

def batchRows (G : Multi n m) (S : Nodes n) := univ \ rows G S

def Condition (G : Multi n m) (D : ℕ) (S : Nodes n) :=
  (∀ x ∉ S, (nbr G univ x).card + degree G univ x < D+2) ∧
  ∀ e ∈ batchRows G S, ∃ x y,
    ((x = G.first.get e ∧ y = G.second.get e) ∨ (x = G.second.get e ∧ y = G.first.get e)) ∧
    x ∉ S ∧ y ∈ S ∧ degree G univ x + degree G univ y ≤ D + degree G (batchRows G S) y

theorem before (G : Multi n m) (S : Nodes n) :
    middle S \ tags (batchRows G S) = active G S := by
  ext (v|e)
  · simp [middle,tags]
  · simp [middle,mem_tags,batchRows,active]

theorem all_rows (S : Nodes n) : edges (middle S : Active n m) = univ := by
  ext e
  simp [edges,middle]

theorem touching (G : Multi n m) {S : Nodes n} {x} (hx : x ∉ S) :
    incidentRows G univ x ⊆ batchRows G S := by
  intro e he
  refine mem_sdiff.mpr ⟨mem_univ _,fun bad => ?_⟩
  have ends := (mem_filter.mp bad).2
  rcases (mem_filter.mp he).2 with eq|eq
  · exact hx (eq.symm ▸ ends.1)
  · exact hx (eq.symm ▸ ends.2)

theorem separated_rows (G : Multi n m) {S : Nodes n} (ok : Condition G D S) :
    separated G (mark (batchRows G S)) (sideOf S) := by
  intro e he
  obtain ⟨x,y,a,hx,hy,_⟩ := ok.2 e ((marked ..).mp he)
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [BKWSevenBlock.side_get,hx,hy]

theorem room (G : Multi n m) (cap : maxDegree G ≤ D) {S : Nodes n} (ok : Condition G D S)
    (L : Item n m → List ℕ) (budget : ∀ e, D+1 ≤ (L (.inr e)).toFinset.card) :
    enough G L (middle S) (batchRows G S) := by
  intro e he
  obtain ⟨x,y,a,hx,_,slack⟩ := ok.2 e he
  have miss : Sum.inl x ∉ (middle S : Active n m) := by simp [middle,hx]
  have sub : batchRows G S ⊆ edges (middle S) := by rw [all_rows]; exact subset_univ _
  have all : incidentRows G (edges (middle S)) x ⊆ batchRows G S := by
    rw [all_rows]; exact touching G hx
  have lost := residual_count G (middle S) (batchRows G S) (eps := 1) (fun _ _ => rfl) a miss all sub
  rw [all_rows] at lost
  have hi := (degree_le G univ y).trans cap
  have lo : degree G (batchRows G S) x ≤ degree G univ x :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  have amount := budget e
  have bound : max (degree G (batchRows G S) x) (degree G (batchRows G S) y) +
      (neighbors G (middle S \ tags (batchRows G S)) (.inr e)).card ≤ (L (.inr e)).toFinset.card := by omega
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bound
  · simpa only [max_comm] using bound

end MathPapers.Combinatorics.BKWThresholdCut
