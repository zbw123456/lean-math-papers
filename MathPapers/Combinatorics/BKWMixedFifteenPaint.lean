import MathPapers.Combinatorics.BKWMixedFifteenCount

namespace MathPapers.Combinatorics.BKWMixedFifteenPaint
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
  BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
  BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse BKWBalancedOrder
variable {n m : ℕ} {G : Multi n m} {b : Fin n → Bool}


open BKWMixedFifteenSmall BKWMixedFifteenCount BKWTotalColoring BKWSectionSevenQuestions
  MZNCompleteBipartite HMTPartitionLayers BKWVariableLists

theorem peel (G : Multi n m) (P : Fin n → Finset ℕ) (S : Nodes n) {a}
    (_ha : a ∈ S) (slack : (nbr G S a).card < (P a).card) (col : Colorable G P (S.erase a)) :
    Colorable G P S := by
  obtain ⟨C,p,q⟩ := col
  obtain ⟨t,ht,avoid⟩ := BKWTwoHighShore.unused (P a) (nbr G S a) C slack
  let D := Function.update C a t
  refine ⟨D,?_,?_⟩
  · intro x hx
    by_cases h : x = a
    · subst x; simpa [D] using ht
    simpa [D,h] using p x (mem_erase.mpr ⟨h,hx⟩)
  intro x hx y hy k
  by_cases u : x = a
  · subst x
    have d : y ≠ a := by rintro rfl; exact no_self G _ k
    simpa [D,d] using avoid y (mem_filter.mpr ⟨hy,k⟩)
  by_cases w : y = a
  · subst y
    simpa [D,u] using (avoid x (mem_filter.mpr ⟨hx,swap G k⟩)).symm
  simpa [D,u,w] using q x (mem_erase.mpr ⟨u,hx⟩) y (mem_erase.mpr ⟨w,hy⟩) k

def Thin (G : Multi n m) :=
  ∀ S : Nodes n, (∀ a ∈ S, 3 ≤ d G a) → minTwo G S → S.card ≤ 5

theorem few_rows (G : Multi n m) (few : (rows G (lows G)ᶜ).card ≤ 5) : Thin G := by
  intro S high stable
  have sub : S ⊆ (lows G)ᶜ := by
    intro a ha
    apply mem_compl.mpr
    intro q
    have := (mem_filter.mp q).2
    have := high a ha
    omega
  apply (volume G stable).trans
  apply le_trans _ few
  apply card_le_card
  intro k hk
  obtain ⟨p,q,r⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨p,sub q,sub r⟩

theorem thin (h : Setting G b) (stop : BKWThresholdDense.IrreducibleCut G 3)
    (few : 5*m < 6*n + 6) : Thin G := by
  intro S high stable
  have := budget h stop high
  have := volume G stable
  omega

theorem paint (side : twoColor G univ b) (deg : maxDegree G ≤ 3) (few : Thin G) (P : Fin n → Finset ℕ)
    (room : ∀ a, 5 ≤ (P a).card + d G a) (S : Nodes n) : Colorable G P S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases slack : ∃ a ∈ S, (nbr G S a).card < (P a).card
    · obtain ⟨a,p,q⟩ := slack
      exact peel G P S p q (ih _ (erase_ssubset p))
    push_neg at slack
    have high (a) (ha : a ∈ S) : 3 ≤ d G a := by
      have count : (nbr G S a).card ≤ d G a := neighbor_degree G S a
      have := room a
      have := slack a ha
      omega
    have two (a) (_ : a ∈ S) : 2 ≤ (P a).card := by
      have cap : d G a ≤ 3 := (star_le G a).trans deg
      have := room a
      omega
    have stable : minTwo G S := fun a ha => (two a ha).trans (slack a ha)
    exact BKWMixedFifteenSmall.small side P S two stable (few S high stable)

theorem local_lists (side : twoColor G univ b) (deg : maxDegree G ≤ 3) (few : Thin G)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ a, 5 ≤ (V.get a).toFinset.card)
    (he : ∀ e, endpointMax G e ≤ (E.get e).toFinset.card) : ∃ t, totalLegal G V E t := by
  obtain ⟨w,_,hw⟩ := BKWShorePrecolor.local_edges G E ⟨b,side⟩ he
  let Z := residual G V w
  have remain (x) : 5 ≤ (Z.get x).toFinset.card + d G x :=
    (hv x).trans (residual_count G V w x)
  obtain ⟨C,p,q⟩ := BKWMixedFifteenPaint.paint side deg few (fun x => (Z.get x).toFinset) remain univ
  refine ⟨(Vector.ofFn C,w),extend_edges G V E _ w hw ?_⟩
  constructor
  · intro x
    simpa only [BKWRegularize.row_get] using List.mem_toFinset.mp (p x (mem_univ _))
  intro x y l
  simpa only [BKWRegularize.row_get] using q x (mem_univ _) y (mem_univ _) l

theorem uniform (side : twoColor G univ b) (deg : maxDegree G ≤ 3) (few : Thin G) :
    mixedChoosable G 5 3 := by
  intro V E hv he
  have cap (x) : (BKWCut.star G x).card ≤ 3 := (star_le G x).trans deg
  exact local_lists side deg few V E hv
    (fun e => (max_le (cap _) (cap _)).trans (he e))

theorem solve (h : Setting G b) (stop : BKWThresholdDense.IrreducibleCut G 3)
    (few : 5*m < 6*n + 6) : mixedChoosable G 5 3 :=
  uniform h.side h.cap (thin h stop few)

end MathPapers.Combinatorics.BKWMixedFifteenPaint
