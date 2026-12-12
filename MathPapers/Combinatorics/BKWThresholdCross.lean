import MathPapers.Combinatorics.BKWThresholdAlternating

/-! A mixed cut with an arbitrary omitted side. -/
namespace MathPapers.Combinatorics.BKWThresholdCross
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWSevenState BKWSevenPaint
  BKWSevenBlock BKWSevenBatch BKWSevenAlternator BKWBipartitePart BKWThresholdPeel
variable {n m D : ℕ}

def cross (G : Multi n m) (S : Nodes n) := univ.filter fun e =>
  (G.first.get e ∉ S ∧ G.second.get e ∈ S) ∨ (G.second.get e ∉ S ∧ G.first.get e ∈ S)

def afterRows (G : Multi n m) (S : Nodes n) := rows G S ∪ cross G S

def visible (G : Multi n m) (S : Nodes n) : Active n m := S.disjSum (afterRows G S)

def Admissible (G : Multi n m) (D : ℕ) (S : Nodes n) :=
  (∀ x ∉ S, (nbr G univ x).card + degree G univ x < D+2) ∧
  (∀ e ∉ afterRows G S, degree G univ (G.first.get e) + degree G univ (G.second.get e) ≤ D+2) ∧
  ∀ e ∈ cross G S, ∀ x y,
    ((x = G.first.get e ∧ y = G.second.get e) ∨ (x = G.second.get e ∧ y = G.first.get e)) →
    x ∉ S → y ∈ S → degree G (cross G S) x + degree G (rows G S) y ≤ D

theorem disjoint (G : Multi n m) (S : Nodes n) : Disjoint (rows G S) (cross G S) := by
  apply disjoint_left.mpr
  intro e h hc
  obtain ⟨a,b⟩ := (mem_filter.mp h).2
  exact (mem_filter.mp hc).2.elim (fun t => t.1 a) (fun t => t.1 b)

theorem before (G : Multi n m) (S : Nodes n) :
    visible G S \ tags (cross G S) = active G S := by
  ext (v|e)
  · simp [visible,tags]
  · have : e ∈ rows G S → e ∉ cross G S := fun he => disjoint_left.mp (disjoint G S) he
    simp [visible,mem_tags,afterRows,active]
    tauto

theorem after (G : Multi n m) (S : Nodes n) : edges (visible G S) = afterRows G S := by
  ext e
  simp [edges,visible]

theorem sum (G : Multi n m) (S : Nodes n) (x) :
    degree G (afterRows G S) x = degree G (rows G S) x + degree G (cross G S) x := by
  unfold degree incidentRows afterRows
  rw [filter_union,card_union_of_disjoint]
  exact (disjoint G S).mono (filter_subset ..) (filter_subset ..)

theorem touching (G : Multi n m) {S : Nodes n} {x} (hx : x ∉ S) :
    incidentRows G (afterRows G S) x ⊆ cross G S := by
  intro e he
  obtain ⟨h,i⟩ := mem_filter.mp he
  rcases mem_union.mp h with h|h
  · have f := (mem_filter.mp h).2
    exact (i.elim (fun e => hx (e.symm ▸ f.1)) (fun e => hx (e.symm ▸ f.2))).elim
  · exact h

theorem ends (G : Multi n m) {S : Nodes n} {e} (h : e ∈ cross G S) :
    ∃ x y, ((x = G.first.get e ∧ y = G.second.get e) ∨ (x = G.second.get e ∧ y = G.first.get e)) ∧
      x ∉ S ∧ y ∈ S := by
  rcases (mem_filter.mp h).2 with p|p
  · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,p⟩
  · exact ⟨_,_,Or.inr ⟨rfl,rfl⟩,p⟩

theorem separated_rows (G : Multi n m) (S : Nodes n) :
    separated G (mark (cross G S)) (sideOf S) := by
  intro e he
  obtain ⟨x,y,a,hx,hy⟩ := ends G ((marked ..).mp he)
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [BKWSevenBlock.side_get,hx,hy]

theorem room (G : Multi n m) (cap : maxDegree G ≤ D) {S : Nodes n} (ok : Admissible G D S)
    (L : Item n m → List ℕ) (budget : ∀ e, D+1 ≤ (L (.inr e)).toFinset.card) :
    enough G L (visible G S) (cross G S) := by
  intro e he
  obtain ⟨x,y,a,hx,hy⟩ := ends G he
  have slack := ok.2.2 e he x y a hx hy
  have miss : Sum.inl x ∉ visible G S := by simp [visible,hx]
  have sub : cross G S ⊆ edges (visible G S) := by rw [after]; exact subset_union_right
  have all : incidentRows G (edges (visible G S)) x ⊆ cross G S := by
    rw [after]; exact touching G hx
  have lost := residual_count G (visible G S) (cross G S) (eps := 1) (fun _ _ => rfl) a miss all sub
  rw [after] at lost
  have hi := (degree_le G (afterRows G S) y).trans cap
  have eq := sum G S y
  have amount := budget e
  have bound : max (degree G (cross G S) x) (degree G (cross G S) y) +
      (neighbors G (visible G S \ tags (cross G S)) (.inr e)).card ≤ (L (.inr e)).toFinset.card := by omega
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bound
  · simpa only [max_comm] using bound

end MathPapers.Combinatorics.BKWThresholdCross
