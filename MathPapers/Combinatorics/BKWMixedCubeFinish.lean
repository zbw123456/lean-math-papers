import MathPapers.Combinatorics.BKWMixedCubeVertices

namespace MathPapers.Combinatorics.BKWMixedCubeFinish
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWMixedCubeShape
variable {h : Setting G b} {i : Idx G b}

open BKWMixedCubeArm BKWMixedCubePalette BKWMixedChainRoom BKWMixedTightFinish
  BKWSectionSevenQuestions BKWMixedCornerLocal

theorem fill (g : Cubic h i) (P : Item n m → Finset ℕ)
    (room : BKWMixedTightRoom.Room h P) (more : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card)
    (safe : Robust h i P) : Local G (region h ∪ extras h) P := by
  obtain ⟨r,s,p,q,a,C,good,memC,ok,az,aw⟩ := BKWMixedCubeVertices.sync g P room more safe
  obtain ⟨F,v⟩ := values h i r s p q a
  have piece {t} (ht : t ∈ region h) : t ∈ pieces h i := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
    rwa [BKWMixedCubeShape.unique g j] at hj
  apply BKWMixedRestFill.join G P _ _ F C (BKWMixedRestFill.disjoint h) _ _ memC ok
  · intro t ht u hu rel
    rcases BKWMixedRestSync.touch_rest h hu (piece ht) rel with rfl|rfl
    · rw [v.1]; exact az _ hu rel
    rw [v.2.1]; exact aw _ hu rel
  · intro t ht
    exact BKWMixedTightInternal.member h good v (piece ht)
  · intro t ht u hu rel
    exact proper h good v (fun k => (gap g (swap G k)).elim) (piece ht) (piece hu) rel

theorem merge (g : Cubic h i) (L : Item n m → List ℕ) (s : Supply L) (v : Table n m ℕ)
    (ok : valid G L (base h) v) (robust : Robust h i (fun k => (free G L (base h) v k).toFinset)) : ∃ t, valid G L (base h ∪ (region h ∪ extras h)) t := by
  obtain ⟨F,a,c⟩ := BKWMixedCubeFinish.fill g _ (BKWMixedTightRoom.room h L s v) (BKWMixedRestFinish.more h L s v) robust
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

theorem solve (g : Cubic h i) : mixedChoosable G 5 4 := by
  intro V E hv he
  obtain ⟨v,p,safe⟩ := prepare g (lists V E) ⟨hv,he⟩
  obtain ⟨u,q⟩ := BKWMixedCubeFinish.merge g _ ⟨hv,he⟩ v p safe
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

end MathPapers.Combinatorics.BKWMixedCubeFinish
