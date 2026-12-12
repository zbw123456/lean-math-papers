import MathPapers.Combinatorics.BKWThresholdTransfer

/-! Compare the mixed kernel with the simple-support two-core.
At equal budgets one extra colour allows support-two vertices of row degree two as well. -/
namespace MathPapers.Combinatorics.BKWThresholdSupport
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWCoreLeaf BKWSevenState
  BKWThresholdPeel BKWThresholdKernel BKWForestBundles
variable {n m D : ℕ}

theorem degree_cap (G : Multi n m) (S : Nodes n) (x) : (atVertex G S x).card ≤ maxDegree G := by
  apply (card_le_card _).trans (star_le G x)
  exact fun e h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

theorem pair_eq (G : Multi n m) (S : Nodes n) {x e} (hit : incident G x e) :
    pair G S e = atVertex G S x ∪ atVertex G S (opposite G x e) := by
  rcases BKWSevenAlternator.ends G hit with ⟨u,v⟩|⟨u,v⟩
  · rw [pair,v,u]
  · rw [pair,v,u,union_comm]

theorem leaf (G : Multi n m) (cap : maxDegree G ≤ D) (S : Nodes n) {x}
    (low : (nbr G S x).card ≤ 1) : Safe G (D+2) (D+1) S x := by
  have := degree_cap G S x
  refine ⟨by omega,fun e he => ?_⟩
  let y := opposite G x e
  have sub : atVertex G S x ⊆ atVertex G S y := by
    intro f hf
    have row := (BKWThresholdRoom.mem_rows G ..).mp hf
    have eq : y = opposite G x f := card_le_one.mp low _ (other_mem G he) _ (other_mem G row)
    rw [eq]
    exact (BKWThresholdRoom.mem_rows G ..).mpr ⟨row.1,row.2.1,(BKWSevenAlternator.reverse_end G row.2.2).1⟩
  rw [pair_eq G S he.2.2,union_eq_right.mpr sub]
  exact Nat.lt_succ_of_le ((degree_cap G S y).trans cap)

theorem inside (G : Multi n m) (cap : maxDegree G ≤ D) :
    kernel G (D+2) (D+1) ⊆ core G := by
  apply (core_greatest G).2
  intro x hx
  by_contra! h
  exact (greatest G (D+2) (D+1)).1 x hx (leaf G cap _ (by omega))

theorem uniform (G : Multi n m) (cap : maxDegree G ≤ D) (large : 3 ≤ D)
    (S : Nodes n) {x} (low : (atVertex G S x).card ≤ 2) (few : (nbr G S x).card ≤ 2) :
    Safe G (D+2) (D+2) S x := by
  refine ⟨by omega,fun e he => ?_⟩
  let y := opposite G x e
  have member : e ∈ atVertex G S x ∩ atVertex G S y :=
    mem_inter.mpr ⟨(BKWThresholdRoom.mem_rows G ..).mpr he,
      (BKWThresholdRoom.mem_rows G ..).mpr ⟨he.1,he.2.1,(BKWSevenAlternator.reverse_end G he.2.2).1⟩⟩
  have pos := card_pos.mpr ⟨e,member⟩
  have := card_union_add_card_inter (atVertex G S x) (atVertex G S y)
  have := (degree_cap G S y).trans cap
  rw [pair_eq G S he.2.2]
  change (atVertex G S x ∪ atVertex G S y).card < _
  omega

theorem neighbors (G : Multi n m) (S : Nodes n) {x} (hx : x ∈ S) :
    (nbr G S x).card ≤ (atVertex G S x).card := by
  apply le_trans _ (card_image_le (s := atVertex G S x) (f := opposite G x))
  apply card_le_card
  intro y h
  obtain ⟨hy,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := mem_filter.mp h
  · exact mem_image.mpr ⟨e,(BKWThresholdRoom.mem_rows G ..).mpr ⟨hx,hy,Or.inl rfl⟩,by simp [opposite]⟩
  · exact mem_image.mpr ⟨e,(BKWThresholdRoom.mem_rows G ..).mpr ⟨hy,hx,Or.inr rfl⟩,by simp [opposite,G.distinct]⟩

theorem minimum (G : Multi n m) (cap : maxDegree G ≤ D) (large : 3 ≤ D)
    {S} (stable : Stable G (D+2) (D+2) S) {x} (hx : x ∈ S) :
    3 ≤ (atVertex G S x).card := by
  by_contra! h
  have low : (atVertex G S x).card ≤ 2 := by omega
  exact stable x hx (uniform G cap large S low ((neighbors G S hx).trans low))

theorem tight (G : Multi n m) (cap : maxDegree G ≤ D) (large : 3 ≤ D)
    {S} (stable : Stable G (D+2) (D+1) S) {x} (hx : x ∈ S)
    (low : (atVertex G S x).card ≤ 2) :
    ∃ e, addRow G S x e ∧ (atVertex G S (opposite G x e)).card = D ∧
      (atVertex G S x ∩ atVertex G S (opposite G x e)).card = 1 := by
  by_contra! h
  apply stable x hx
  have := neighbors G S hx
  refine ⟨by omega,fun e he => ?_⟩
  let y := opposite G x e
  have member : e ∈ atVertex G S x ∩ atVertex G S y :=
    mem_inter.mpr ⟨(BKWThresholdRoom.mem_rows G ..).mpr he,
      (BKWThresholdRoom.mem_rows G ..).mpr ⟨he.1,he.2.1,(BKWSevenAlternator.reverse_end G he.2.2).1⟩⟩
  have pos := card_pos.mpr ⟨e,member⟩
  have := card_union_add_card_inter (atVertex G S x) (atVertex G S y)
  have := (degree_cap G S y).trans cap
  rw [pair_eq G S he.2.2]
  change (atVertex G S x ∪ atVertex G S y).card < _
  have bad : (atVertex G S y).card = D → (atVertex G S x ∩ atVertex G S y).card ≠ 1 := h e he
  omega

end MathPapers.Combinatorics.BKWThresholdSupport
