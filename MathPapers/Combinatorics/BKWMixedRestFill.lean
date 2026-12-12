import MathPapers.Combinatorics.BKWMixedRestSync

namespace MathPapers.Combinatorics.BKWMixedRestFill
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal

open BKWMixedRestSet BKWMixedRestChoice BKWMixedCornerLocal

noncomputable def extras (h : Setting G b) : Active n m := (rest h).disjSum (∅ : Nodes m)

theorem disjoint (h : Setting G b) : Disjoint (region h) (extras h) := by
  apply disjoint_left.mpr
  rintro (a|k) ha he
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact ((BKWMixedRestSet.member h).mp (inl_mem_disjSum.mp he)).2
      (in_cover h i (inl_mem_disjSum.mp hi))
  simp [extras] at he

theorem join (G : Multi n m) (P : Item n m → Finset ℕ) (D : Active n m) (T : Nodes n)
    (F : Item n m → ℕ) (C : Fin n → ℕ) (sep : Disjoint D (T.disjSum (∅ : Nodes m)))
    (dMem : ∀ i ∈ D, F i ∈ P i)
    (dOk : ∀ i ∈ D, ∀ j ∈ D, conflict G i j → F i ≠ F j)
    (tMem : ∀ a ∈ T, C a ∈ P (.inl a))
    (tOk : ∀ a ∈ T, ∀ b ∈ T, linked G a b → C a ≠ C b)
    (across : ∀ i ∈ D, ∀ a ∈ T, conflict G i (.inl a) → F i ≠ C a) :
    Local G (D ∪ T.disjSum (∅ : Nodes m)) P := by
  let A (t) := if t ∈ D then F t else Sum.elim C (fun _ => 0) t
  have inside {i} (p : i ∈ D) : A i = F i := if_pos p
  have outside {i} (p : i ∈ T) : A (.inl i) = C i :=
    if_neg (fun m => disjoint_left.mp sep m (inl_mem_disjSum.mpr p))
  have convert {t} (p : t ∈ T.disjSum (∅ : Nodes m)) : ∃ a ∈ T, t = .inl a := by
    rcases t with a|k
    · exact ⟨a,inl_mem_disjSum.mp p,rfl⟩
    simp at p
  refine ⟨A,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with a|b
    · rw [inside a]; exact dMem i a
    obtain ⟨x,hx,rfl⟩ := convert b
    rw [outside hx]; exact tMem x hx
  intro i hi j hj rel
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
  · rw [inside a,inside b]; exact dOk i a j b rel
  · obtain ⟨x,hx,rfl⟩ := convert b
    rw [inside a,outside hx]; exact across i a x hx rel
  · obtain ⟨x,hx,rfl⟩ := convert a
    rw [outside hx,inside b]; exact (across j b x hx (flip_conflict G rel)).symm
  obtain ⟨x,hx,rfl⟩ := convert a
  obtain ⟨y,hy,rfl⟩ := convert b
  rw [outside hx,outside hy]; exact tOk x hx y hy rel

theorem fill (h : Setting G b) (light : Light h) (P : Item n m → Finset ℕ)
    (room : BKWMixedTightRoom.Room h P) (more : ∀ a ∈ rest h, 2 ≤ (P (.inl a)).card) :
    Local G (region h ∪ extras h) P := by
  obtain ⟨r,s,p,q,a,C,ready,good,adj,out⟩ := BKWMixedRestSync.sync h light P room more
  choose A v using fun i => values h i (r i) (s i) (p i) (q i) (a i)
  obtain ⟨F,agree⟩ := BKWMixedTightPaste.glue h A
  apply join G P _ _ F C (BKWMixedRestFill.disjoint h) _ _ ready.1 ready.2.1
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

end MathPapers.Combinatorics.BKWMixedRestFill
