import MathPapers.Combinatorics.BKWElevenCubicWidth
import MathPapers.Combinatorics.BKWMixedPackCount

namespace MathPapers.Combinatorics.BKWMixedPackShore
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWBalancedOrder BKWRectangleSubgraphs

theorem no_double (h : Setting G b) (empty : (pairs G b).card = 0) : simple G := by
  intro i j eq
  let a := G.first.get i
  let c := G.second.get i
  have link : linked G a c := ⟨i,.inl ⟨rfl,rfl⟩⟩
  have neq : a ≠ c := G.distinct i
  have low : mult G a c ≤ 1 := by
    by_contra! p
    obtain ⟨z,e,t⟩ := BKWMixedPackPair.outer h neq p
    have d := h.side _ (mem_univ _) _ (mem_univ _) link
    have present : (pairs G b).Nonempty := by
      cases ha : b a
      · exact ⟨(a,c),mem_filter.mpr ⟨mem_univ _,ha,by cases hc : b c <;> simp_all,t.2.1⟩⟩
      · exact ⟨(c,a),mem_filter.mpr ⟨mem_univ _,by cases hc : b c <;> simp_all,ha,
          (BKWMixedPackPair.reverse G a c).trans t.2.1⟩⟩
    exact (card_pos.mpr present).ne' empty
  apply card_le_one.mp low i ((mem_bundle G).mpr ⟨Or.inl rfl,Or.inr rfl⟩) j
  apply (mem_bundle G).mpr
  rcases Sym2.eq_iff.mp eq with ⟨r,s⟩|⟨r,s⟩
  · exact ⟨Or.inl r,Or.inr s⟩
  · exact ⟨Or.inr r,Or.inl s⟩

theorem opposite_width (h : Setting G b) {a c v t} (k : Corner G a c v t) :
    3 ≤ (shoreSet b (!(b v))).card := by
  obtain ⟨dv,thin⟩ := h.sep _ _ _ _ k
  let A := BKWCut.star G v
  have hit {i} (hi : i ∈ A) : incident G v i := (mem_filter.mp hi).2
  have inj : Set.InjOn (opposite G v) A := by
    intro i hi j hj eq
    have q := BKWSevenDiamond.opposite_ne G (hit hi)
    have r := BKWSevenSurface.other_incident G (hit hj)
    rw [←eq] at r
    exact card_le_one.mp (thin _ q.symm) i
      ((mem_bundle G).mpr ⟨hit hi,BKWSevenSurface.other_incident G (hit hi)⟩)
      j ((mem_bundle G).mpr ⟨hit hj,r⟩)
  have ss : A.image (opposite G v) ⊆ shoreSet b (!(b v)) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have q := BKWSevenDiamond.opposite_ne G (hit hi)
    have r := h.side _ (mem_univ _) _ (mem_univ _)
      (shared_link G q.symm (hit hi) (BKWSevenSurface.other_incident G (hit hi)))
    exact mem_filter.mpr ⟨mem_univ _,by
      cases e : b v <;> cases f : b (opposite G v i) <;> simp [e,f] at r ⊢⟩
  have le := card_le_card ss
  rw [card_image_of_injOn inj] at le
  exact dv ▸ le

theorem width (h : Setting G b) (i : Idx G b) :
    3 ≤ (shoreSet b false).card ∧ 3 ≤ (shoreSet b true).card := by
  have p := opposite_width h (first h i)
  have q := opposite_width h (second h i)
  rw [(colors h i).2.2.1] at p
  rw [(colors h i).2.2.2] at q
  exact ⟨p,q⟩

theorem minimum (h : Setting G b) (a) : 2 ≤ d G a := by
  have q : 2 ≤ (nbr G univ a).card := h.min a (mem_univ _)
  rw [BKWEightConfigurations.neighbors_eq] at q
  exact q.trans card_image_le

theorem bounds (h : Setting G b) (side : Bool) :
    2 * (pairs G b).card ≤ (shoreSet b side).card ∧
    2 * (shoreSet b side).card + 2 * (pairs G b).card ≤ m ∧
    m ≤ 3 * (shoreSet b side).card := by
  let S := shoreSet b side
  let T := if side then east h else west h
  have subset : T ⊆ S := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases side
    · exact west_color h ha
    · exact east_color h ha
  have size : T.card = 2 * (pairs G b).card := by
    cases side
    · exact west_size h
    · exact east_size h
  have three (a) (ha : a ∈ T) : d G a = 3 := by
    apply degree_three h
    cases side
    · exact mem_union_left _ ha
    · exact mem_union_right _ ha
  have sum : ∑ a ∈ S, d G a = m := BKWCubicShores.shore_degree_sum G b h.side side
  refine ⟨size ▸ card_le_card subset,?_,?_⟩
  · have le : (∑ _ ∈ S, 2) + (∑ _ ∈ T, (1 : ℕ)) ≤ ∑ a ∈ S, d G a := by
      rw [←show S.filter (· ∈ T) = T by ext; simp; exact fun h => subset h,
        sum_filter,←sum_add_distrib]
      exact sum_le_sum (fun a _ => by
        split
        next k => rw [three a k]
        next => simpa using minimum h a)
    rw [sum_const,sum_const,size,sum] at le
    simpa [S,Nat.mul_comm] using le
  · have le : ∑ a ∈ S, d G a ≤ ∑ _ ∈ S, 3 :=
      sum_le_sum (fun a _ => (star_le G a).trans h.cap)
    rw [sum] at le
    simpa [S,Nat.mul_comm] using le

end MathPapers.Combinatorics.BKWMixedPackShore
