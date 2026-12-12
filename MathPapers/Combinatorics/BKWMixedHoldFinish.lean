import MathPapers.Combinatorics.BKWMixedHoldSync

namespace MathPapers.Combinatorics.BKWMixedHoldFinish
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeArm BKWMixedCubeReserve BKWMixedCubeRows BKWMixedCubeBatch
variable {h : Setting G b} {i : Idx G b}

open BKWMixedRestChoice BKWMixedCornerLocal BKWMixedChainRoom BKWMixedTightFinish
  BKWSectionSevenQuestions BKWMixedHoldLate BKWMixedCubePalette
theorem fill (h : Setting G b) (i : Idx G b) (flex : Flexible h i) (P : Item n m → Finset ℕ)
    (room : BKWMixedTightRoom.Room h P) (rob : Robust h i P) (more : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card) :
    Local G (region h ∪ extras h) P := by
  obtain ⟨r,s,p,q,a,C,ready,good,adj,out⟩ := BKWMixedHoldSync.sync h i flex P room rob more
  choose A v using fun i => values h i (r i) (s i) (p i) (q i) (a i)
  obtain ⟨F,agree⟩ := BKWMixedTightPaste.glue h A
  apply BKWMixedRestFill.join G P _ _ F C (BKWMixedRestFill.disjoint h) _ _ ready.1 ready.2.1
  · intro t ht u hu rel
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    rw [agree i t hi]
    rcases BKWMixedRestSync.touch_rest h hu hi rel with rfl|rfl
    · rw [(v i).1]; exact (ready.2.2 _ hu i (swap G rel)).symm
    rw [(v i).2.1]; exact out i _ hu rel
  · intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    rw [agree i t hi]
    exact BKWMixedTightInternal.member h (good i) (v i) hi
  · intro t ht u hu rel
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    rw [agree i t hi,agree j u hj]
    by_cases eq : i = j
    · subst j
      exact proper h (good i) (v i) (adj i i) hi hj rel
    rcases BKWMixedTightCross.cross h eq hi hj rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [(v i).1,(v j).2.1]; exact (adj j i (swap G rel)).symm
    · rw [(v i).2.1,(v j).1]; exact adj i j rel

theorem merge (h : Setting G b) (i : Idx G b) (flex : Flexible h i) (L : Item n m → List ℕ) (s : Supply L) (v : Table n m ℕ)
    (rob : Robust h i (fun k => (free G L (base h) v k).toFinset)) (ok : valid G L (base h) v) : ∃ t, valid G L (base h ∪ (region h ∪ extras h)) t := by
  obtain ⟨F,a,c⟩ := BKWMixedHoldFinish.fill h i flex _ (BKWMixedTightRoom.room h L s v) rob (BKWMixedRestFinish.more h L s v)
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

theorem solve (h : Setting G b) (i : Idx G b) (flex : Flexible h i) : mixedChoosable G 5 4 := by
  intro V E hv he
  obtain ⟨v,p,rob⟩ := BKWMixedHoldPalette.prepare h i (lists V E) ⟨hv,he⟩
  obtain ⟨u,q⟩ := BKWMixedHoldFinish.merge h i flex _ ⟨hv,he⟩ v rob p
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

end MathPapers.Combinatorics.BKWMixedHoldFinish
