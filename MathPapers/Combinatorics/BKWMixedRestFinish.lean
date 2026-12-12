import MathPapers.Combinatorics.BKWMixedRestFill

namespace MathPapers.Combinatorics.BKWMixedRestFinish
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal

open BKWMixedRestSet BKWMixedRestFill BKWMixedChainRoom BKWMixedTightRoom BKWMixedTightFinish
  BKWSectionSevenQuestions

theorem more (h : Setting G b) (L : Item n m → List ℕ) (s : Supply L) (v : Table n m ℕ)
    (a) (_ : a ∈ rest h) : 2 ≤ (free G L (base h) v (.inl a)).toFinset.card := by
  have sub : neighbors G (base h) (.inl a) ⊆ (∅ : Nodes n).disjSum (BKWCut.star G a) := by
    intro t ht
    obtain ⟨p,q⟩ := mem_filter.mp ht
    obtain ⟨i,rfl,_⟩ := old h p
    exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,q⟩)
  have size := card_le_card sub
  rw [card_disjSum,card_empty,zero_add] at size
  have := size.trans ((star_le G a).trans h.cap)
  have := (s.1 a).trans (free_card G L (base h) v (.inl a))
  omega

theorem merge (h : Setting G b) (light : Light h) (L : Item n m → List ℕ) (s : Supply L) (v : Table n m ℕ)
    (ok : valid G L (base h) v) : ∃ t, valid G L (base h ∪ (region h ∪ extras h)) t := by
  obtain ⟨F,a,c⟩ := BKWMixedRestFill.fill h light _ (BKWMixedTightRoom.room h L s v) (more h L s v)
  have dis : Disjoint (base h) (region h ∪ extras h) := by
    refine disjoint_left.mpr ?_
    intro u hu
    obtain ⟨k,rfl,_⟩ := old h hu
    simpa [BKWMixedTightRoom.base,edges,extras] using hu
  let t := table fun i => some (F i)
  apply BKWElevenCubicFinish.merge G L _ _ v t dis ok
  constructor
  · intro i hi
    exact ⟨F i,List.mem_toFinset.mp (a i hi),by simp [t,lookup]⟩
  · intro i hi j hj rel
    simpa [t,lookup] using c i hi j hj rel

theorem solve (h : Setting G b) (light : Light h) : mixedChoosable G 5 4 := by
  intro V E hv he
  obtain ⟨v,p⟩ := initial h V E he
  obtain ⟨u,q⟩ := BKWMixedRestFinish.merge h light _ ⟨hv,he⟩ v p
  have room (i) (no : i ∉ base h ∪ (region h ∪ extras h)) :
      (neighbors G univ i).card < ((lists V E) i).toFinset.card := by
    rcases i with a|k
    · have low : d G a ≤ 2 := by
        have cap : d G a ≤ 3 := (star_le G a).trans h.cap
        by_contra neg
        apply no
        apply mem_union_right
        by_cases c : a ∈ cover h
        · exact mem_union_left _ (embedded h c)
        exact mem_union_right _ (inl_mem_disjSum.mpr ((BKWMixedRestSet.member h).mpr ⟨by omega,c⟩))
      have le : sdeg G a ≤ d G a := BKWThresholdAlternating.few G a
      rw [vertex_count]
      change _ < (V.get a).toFinset.card
      have := hv a
      omega
    · simp [BKWMixedTightRoom.base,edges,extras] at no
  obtain ⟨t,done⟩ := BKWElevenCubicFinish.finish G _ _ u q room
  obtain ⟨r,c,_,_,good⟩ := BKWTheoremSeven.total_result G V E t (by
    simpa [BKWTheoremSeven.start] using done)
  exact ⟨(r,c),good⟩

end MathPapers.Combinatorics.BKWMixedRestFinish
