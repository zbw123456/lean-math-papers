import MathPapers.Combinatorics.BKWMixedTightPaste

namespace MathPapers.Combinatorics.BKWMixedTightFinish
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse

open BKWMixedTightBlock BKWMixedChainRoom BKWMixedTightRoom BKWSectionSevenQuestions
  BKWVariableLists

def AllHigh (h : Setting G b) := ∀ a, d G a = 3 → a ∈ cover h

theorem initial (h : Setting G b) (V : Input n ℕ) (E : Input m ℕ)
    (he : ∀ i, 4 ≤ (E.get i).toFinset.card) : ∃ t, valid G (lists V E) (base h) t := by
  obtain ⟨c,_,mem,ok⟩ := MZNCompleteBipartite.edgeStage_correct G E ⟨b,h.side⟩
    (fun i => h.cap.trans ((by decide : 3 ≤ 4).trans (he i)))
  let t : Table n m ℕ := table (Sum.elim (fun _ => none) (fun i => some (c.get i)))
  have get (i) : entry t (.inr i) = some (c.get i) := by simp [t,lookup]
  refine ⟨t,?_,?_⟩
  · intro a ha
    obtain ⟨k,rfl,_⟩ := old h ha
    exact ⟨c.get k,mem k,get k⟩
  · intro a ha u hu rel
    obtain ⟨i,rfl,_⟩ := old h ha
    obtain ⟨j,rfl,_⟩ := old h hu
    rw [get,get]
    exact fun eq => rel.1 (ok i j rel.2 (Option.some.inj eq))

theorem embedded (h : Setting G b) {a} (p : a ∈ cover h) : Sum.inl a ∈ region h := by
  rcases mem_union.mp p with q|q <;> rcases mem_union.mp q with t|t <;>
    obtain ⟨i,_,rfl⟩ := mem_image.mp t <;>
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [pieces,points]⟩

theorem merge (h : Setting G b) (L : Item n m → List ℕ) (s : Supply L) (v : Table n m ℕ)
    (ok : valid G L (base h) v) : ∃ t, valid G L (base h ∪ region h) t := by
  obtain ⟨F,a,c⟩ := BKWMixedTightPaste.fill h _ (BKWMixedTightRoom.room h L s v)
  have dis : Disjoint (base h) (region h) := by
    refine disjoint_left.mpr ?_
    intro u hu
    obtain ⟨k,rfl,_⟩ := old h hu
    simpa [BKWMixedTightRoom.base,edges] using hu
  let t := table fun i => some (F i)
  apply BKWElevenCubicFinish.merge G L _ _ v t dis ok
  constructor
  · intro i hi
    exact ⟨F i,List.mem_toFinset.mp (a i hi),by simp [t,lookup]⟩
  · intro i hi j hj rel
    simpa [t,lookup] using c i hi j hj rel

theorem solve (h : Setting G b) (all : AllHigh h) : mixedChoosable G 5 4 := by
  intro V E hv he
  obtain ⟨v,p⟩ := initial h V E he
  obtain ⟨u,q⟩ := merge h _ ⟨hv,he⟩ v p
  have room (i) (no : i ∉ base h ∪ region h) :
      (neighbors G univ i).card < ((lists V E) i).toFinset.card := by
    rcases i with a|k
    · have low : d G a ≤ 2 := by
        have cap : d G a ≤ 3 := (star_le G a).trans h.cap
        by_contra neg
        exact no (mem_union_right _ (embedded h (all a (by omega))))
      have le : sdeg G a ≤ d G a := BKWThresholdAlternating.few G a
      rw [vertex_count]
      change _ < (V.get a).toFinset.card
      have := hv a
      omega
    · simp [BKWMixedTightRoom.base,edges] at no
  obtain ⟨t,done⟩ := BKWElevenCubicFinish.finish G _ _ u q room
  obtain ⟨r,c,_,_,good⟩ := BKWTheoremSeven.total_result G V E t (by
    simpa [BKWTheoremSeven.start] using done)
  exact ⟨(r,c),good⟩

theorem tight (h : Setting G b) (eq : 4*(pairs G b).card = n) : mixedChoosable G 5 4 :=
  solve h (fun a _ => by rw [(equality h).mp eq]; exact mem_univ _)

end MathPapers.Combinatorics.BKWMixedTightFinish
