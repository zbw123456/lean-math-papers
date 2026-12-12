import MathPapers.Combinatorics.BKWFourBankGap

namespace MathPapers.Combinatorics.BKWFourBankBarrier
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankCases BKWFourBankGap

def constrained (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ) (E : Input m ℕ) :=
  univ.filter fun e => ∃ y∈tight G s V, incident G y e ∧ (E.get e).toFinset⊆(V.get y).toFinset

theorem volume (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (hv : budget G s V) (Y : Nodes n) (subY : Y⊆tight G s V) :
    (Y.biUnion (star G)).card=Y.card*maxDegree G := by
  have dis : Y.toSet.PairwiseDisjoint (star G) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro i hi hj
    have same (u) (hu : u∈Y) : s u=true :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp (subY hu)).1).1).2
    exact bp x (mem_univ _) y (mem_univ _)
      ⟨i,ends G x y i ne (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩ ((same x hx).trans (same y hy).symm)
  rw [card_biUnion dis]
  calc
    _ = ∑ _ ∈ Y, maxDegree G := sum_congr rfl fun y hy => (saturated G s V hv y (subY hy)).1
    _ = _ := by simp

theorem contained (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ) (E : Input m ℕ)
    (Y : Nodes n) (subY : Y⊆tight G s V) :
    Y.biUnion (star G)⊆(Y.biUnion (exits G V E)).biUnion (star G) ∪ constrained G s V E := by
  intro i hi
  obtain ⟨y,hy,hyi⟩ := mem_biUnion.mp hi
  have inc := (mem_filter.mp hyi).2
  by_cases sub : (E.get i).toFinset⊆(V.get y).toFinset
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,y,subY hy,inc,sub⟩)
  obtain ⟨c,hc,no⟩ := not_subset.mp sub
  obtain ⟨x,ne,hx⟩ : ∃ x, x≠y ∧ incident G x i := by
    rcases inc with h|h
    · exact ⟨G.second.get i,fun a => G.distinct i (h.symm.trans a.symm),.inr rfl⟩
    · exact ⟨G.first.get i,fun a => G.distinct i (a.trans h),.inl rfl⟩
  have mem : x∈exits G V E y := mem_filter.mpr ⟨mem_univ _,ne,i,hx,inc,c,mem_sdiff.mpr ⟨hc,no⟩⟩
  exact mem_union_left _ (mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨y,hy,mem⟩,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)

theorem deficiency (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : budget G s V) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t) :
    ∃ Y : Nodes n, Y⊆tight G s V ∧ (Y.biUnion (exits G V E)).card+allowance G s<Y.card := by
  have miss : ¬gap G V E (tight G s V) (allowance G s) := fun h =>
    bad (by_gap G s bp width V E hv he h)
  unfold gap at miss
  push_neg at miss
  obtain ⟨S,h⟩ := miss
  refine ⟨S.image Subtype.val,?_,?_⟩
  · intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact a.property
  · rw [card_image_of_injective _ Subtype.val_injective,image_biUnion]
    exact h

theorem lower (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (V : Input n ℕ) (E : Input m ℕ)
    (hv : budget G s V) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t) :
    (allowance G s+1)*maxDegree G≤(constrained G s V E).card := by
  obtain ⟨Y,subY,short⟩ := deficiency G s bp width V E hv he bad
  let X := Y.biUnion (exits G V E)
  have cap : (X.biUnion (star G)).card≤X.card*maxDegree G := calc
    _ ≤ ∑ x ∈ X, (star G x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ X, maxDegree G := sum_le_sum (fun x _ => degree_le_max G x)
    _ = _ := by simp
  have bound := (card_le_card (contained G s V E Y subY)).trans (card_union_le _ _)
  rw [volume G s bp V hv Y subY] at bound
  have more := Nat.mul_le_mul_right (maxDegree G) (show X.card+(allowance G s+1)≤Y.card by
    rw [←Nat.add_assoc]; exact short)
  rw [Nat.add_mul] at more
  change _≤(X.biUnion (star G)).card+_ at bound
  omega

end MathPapers.Combinatorics.BKWFourBankBarrier
