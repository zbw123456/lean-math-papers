import MathPapers.Combinatorics.BKWMixedFifteenSmall

namespace MathPapers.Combinatorics.BKWMixedFifteenCount
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
  BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
  BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse BKWBalancedOrder
variable {n m : ℕ} {G : Multi n m} {b : Fin n → Bool}


open BKWMixedFifteenSmall

theorem degree_bound (G : Multi n m) (S : Nodes n) {x} (hx : x ∈ S) :
    (nbr G S x).card ≤ degree G (rows G S) x := by
  have sub : nbr G S x ⊆ (incidentRows G (rows G S) x).image (opposite G x) := by
    intro c hc
    obtain ⟨p,e,l⟩ := mem_filter.mp hc
    have d : x ≠ c := by rintro rfl; exact no_self G _ ⟨e,l⟩
    rcases l with ⟨a,b⟩|⟨a,b⟩
    · exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a ▸ hx,b ▸ p⟩,
        .inl a.symm⟩,by simp [opposite,a,b]⟩
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a ▸ p,b ▸ hx⟩,
      .inr b.symm⟩,by simp [opposite,a,b,d,d.symm]⟩
  exact (card_le_card sub).trans card_image_le

theorem volume (G : Multi n m) {S : Nodes n} (p : minTwo G S) : S.card ≤ (rows G S).card := by
  have sub : S ⊆ support G (rows G S) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (by decide : 0 < 2)
      ((p _ hx).trans (degree_bound G S hx))⟩
  have big : ∑ _ ∈ S, 2 ≤ ∑ v ∈ support G (rows G S), degree G (rows G S) v :=
    (sum_le_sum (fun v hv => (p v hv).trans (degree_bound G S hv))).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  rw [BKWSevenDensity.handshake] at big
  simp at big
  omega

theorem budget (h : Setting G b) (stop : BKWThresholdDense.IrreducibleCut G 3)
    {S : Nodes n} (high : ∀ a ∈ S, 3 ≤ d G a) :
    (rows G S).card + 6*n ≤ 5*m := by
  have ind (a) (ha : a ∈ lows G) (c) (hc : c ∈ lows G) :=
    BKWMixedPackSparse.independent h stop (mem_union_left _ ha) (mem_union_left _ hc)
  have out (a) (ha : a ∈ lows G) (i) (hi : i ∈ rows G S) : ¬ incident G a i := by
    obtain ⟨_,u,v⟩ := mem_filter.mp hi
    have lo := (mem_filter.mp ha).2
    rintro (rfl|rfl)
    · have := high _ u; omega
    have := high _ v; omega
  have le := independent_count G (lows G) (rows G S) ind out
  have eq : ∑ a ∈ lows G, d G a = (lows G).card * 2 := by
    calc
      _ = ∑ _ ∈ lows G, 2 := sum_congr rfl fun _ q => (mem_filter.mp q).2
      _ = _ := by simp
  rw [eq,card_compl,Fintype.card_fin] at le
  have lower := num_low h
  have := (rows G S).card_le_univ
  rw [Fintype.card_fin] at this
  omega

end MathPapers.Combinatorics.BKWMixedFifteenCount
