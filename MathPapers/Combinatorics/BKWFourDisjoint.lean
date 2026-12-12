import MathPapers.Combinatorics.BKWFourDisjointTwo

namespace MathPapers.Combinatorics.BKWFourDisjoint
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
open BKWFourDisjointTwo

theorem reserve (G : Multi n m) (V : Input n ℕ) (w : Vector ℕ m) (c)
    (avoid : ∀ i, w.get i≠c) (y) (hy : c∈(V.get y).toFinset) : c∈paletteAt G V w y := by
  apply List.mem_toFinset.mpr
  refine (residual_mem ..).mpr ⟨List.mem_toFinset.mp hy,?_⟩
  intro h
  obtain ⟨i,_,eq⟩ := mem_image.mp h
  exact avoid i eq

theorem solve (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (dis : apart G s V) (big : 3≤maxDegree G) :
    ∃ t, totalLegal G V E t := by
  by_contra bad
  obtain ⟨Y,z,subY,zh,out,eq,rows⟩ := reduction G s bp width num V E hv he dis bad
  let X := shoreSet s false
  let Z := (V.get z).toFinset
  let loss (x) := (V.get x).toFinset ∩ Z
  have tiny (x) (hx : x∈X) : (loss x).card≤1 := by
    obtain ⟨miss,one⟩ := rows x hx
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(nbr G Y x).card)
    obtain ⟨ym,adj⟩ := mem_filter.mp hy
    obtain ⟨small,large⟩ := BKWFourDisjointRigid.close G s bp width num V E hv he dis bad x hx y
      (subY ym) adj (fun h => miss (mem_biUnion.mpr ⟨y,ym,h⟩))
    have sep := dis y (mem_filter.mp (subY ym)).1 z zh (fun h => out (h ▸ ym))
    have bound := card_le_card (union_subset
      (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := (V.get y).toFinset))
      (inter_subset_left (s₁ := (V.get x).toFinset) (s₂ := Z)))
    rw [card_union_of_disjoint (sep.mono (inter_subset_right) (inter_subset_right))] at bound
    unfold loss Z
    omega
  have cap : (X.biUnion loss).card≤4 := calc
    _ ≤ ∑ x ∈ X, (loss x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ X, 1 := sum_le_sum tiny
    _ = _ := by simp [X,width]
  have wide : maxDegree G+2≤Z.card := hv.2 z (mem_filter.mp zh).1
  obtain ⟨c,hc,fresh⟩ := exists_mem_not_mem_of_card_lt_card
    (by omega : (X.biUnion loss).card<Z.card)
  obtain ⟨w,ok,avoid⟩ := BKWFourBankPair.avoid G s bp E he c
  choose baseCol chooseCol using fun y => card_pos.mp
    (lt_of_lt_of_le (by decide : 0<2) (two G s V hv w y))
  let right (y) := if y=z then c else baseCol y
  have good (y) (_ : y∈hard G s) : right y∈paletteAt G V w y := by
    unfold right
    split
    · subst y; exact reserve G V w c avoid z hc
    · exact chooseCol y
  obtain ⟨x,hx,block⟩ := blocker G s bp V E hv bad w ok right good
  have sub : paletteAt G V w x⊆(nbr G Y x).image right := by
    intro a ha
    obtain ⟨v,hv',rfl⟩ := mem_image.mp (block ha)
    obtain ⟨mem,adj⟩ := mem_filter.mp hv'
    rw [eq] at mem
    rcases mem_insert.mp mem with rfl|h
    · have h : right v=c := by simp [right]
      rw [h] at ha
      exact (fresh (mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨sub_list G V w x ha,hc⟩⟩)).elim
    · exact mem_image.mpr ⟨v,mem_filter.mpr ⟨h,adj⟩,rfl⟩
  have := (two G s V hv w x).trans ((card_le_card sub).trans card_image_le)
  have := (rows x hx).2
  omega

theorem local_lists (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (dis : apart G s V) :
    ∃ t, totalLegal G V E t := by
  by_cases high : 3≤maxDegree G
  · exact solve G s bp width num V E
      ⟨fun x _ => (Nat.add_le_add_right (degree_le_max G x) 2).trans (hv x),fun y _ => hv y⟩ he dis high
  have shape : BKWTwoBank.shape G s := fun y _ => .inl
    (((neighbor_degree G univ y).trans (degree_le_max G y)).trans (by omega))
  obtain ⟨t,_,ok⟩ := BKWTwoBank.solve_correct G s bp shape V E hv he
  exact ⟨t,ok⟩

end MathPapers.Combinatorics.BKWFourDisjoint
