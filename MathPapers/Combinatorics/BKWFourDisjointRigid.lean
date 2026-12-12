import MathPapers.Combinatorics.BKWFourDisjointBlock

namespace MathPapers.Combinatorics.BKWFourDisjointRigid
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
def apart (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ) :=
  ∀ y∈hard G s, ∀ z∈hard G s, y≠z → Disjoint (V.get y).toFinset (V.get z).toFinset

theorem always (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (dis : apart G s V) (bad : ¬∃ t, totalLegal G V E t)
    (w) (hw : coloring G E w) (x) (hx : x∈shoreSet s false) :
    (paletteAt G V w x).card=2 ∧ 2≤(nbr G (hard G s) x).card := by
  let X := shoreSet s false
  let Y := hard G s
  let u := X.equivFin.trans (finCongr width)
  let v := Y.equivFin.trans (finCongr num)
  let idx (y) := if h : y∈Y then v ⟨y,h⟩ else 0
  let L (i) := paletteAt G V w (v.symm i).val
  let R (j) := paletteAt G V w (u.symm j).val
  let D (j) := (nbr G Y (u.symm j).val).image idx
  have sep (i j) (ne : i≠j) : Disjoint (L i) (L j) := by
    have d := dis _ (v.symm i).property _ (v.symm j).property
      (fun h => ne (v.symm.injective (Subtype.ext h)))
    exact d.mono (sub_list ..) (sub_list ..)
  have no (f : Fin 3 → ℕ) (mem : ∀ i, f i∈L i) : ∃ j, R j⊆(D j).image f := by
    have available (y) (hy : y∈Y) : (f ∘ idx) y∈paletteAt G V w y := by
      simpa [idx,hy,L] using mem (v ⟨y,hy⟩)
    obtain ⟨a,ha,block⟩ := blocker G s bp V E hv bad w hw (f ∘ idx) available
    exact ⟨u ⟨a,ha⟩,by simpa [R,D,Y,image_image,Function.comp_def] using block⟩
  have r := BKWFourDisjointPacking.rigid L R D (fun _ => two G s V hv w _)
    (fun _ => two G s V hv w _) sep no (u ⟨x,hx⟩)
  have d : 2≤(nbr G Y (u.symm (u ⟨x,hx⟩)).val).card := r.2.trans card_image_le
  exact ⟨by simpa [R] using r.1,by simpa [Y] using d⟩

theorem close (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (V : Input n ℕ) (E : Input m ℕ) (hv : budget G s V)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (dis : apart G s V) (bad : ¬∃ t, totalLegal G V E t)
    (x) (hx : x∈shoreSet s false) (y) (hy : y∈tight G s V) (adj : linked G x y)
    (out : x∉exits G V E y) :
    (V.get x).toFinset.card≤maxDegree G+2 ∧
    maxDegree G+1≤((V.get x).toFinset ∩ (V.get y).toFinset).card := by
  have tx := BKWFourBankPair.forced G s bp V E hv he x
    (fun w hw => (always G s bp width num V E hv dis bad w hw x hx).1)
  have ne : x≠y := fun h => bp x (mem_univ _) y (mem_univ _) adj (congrArg s h)
  obtain ⟨i,hix,hiy⟩ : ∃ i, incident G x i ∧ incident G y i := by
    obtain ⟨i,h|h⟩ := adj
    · exact ⟨i,.inl h.1.symm,.inr h.2.symm⟩
    · exact ⟨i,.inr h.2.symm,.inl h.1.symm⟩
  have sub : (E.get i).toFinset⊆(V.get y).toFinset := by
    intro c hc
    by_contra miss
    exact out (mem_filter.mpr ⟨mem_univ _,ne,i,hix,hiy,c,mem_sdiff.mpr ⟨hc,miss⟩⟩)
  have le : (star G y).card≤endpointMax G i := by
    unfold endpointMax
    rcases hiy with h|h
    · rw [h]; exact le_max_left ..
    · rw [h]; exact le_max_right ..
  rw [(saturated G s V hv y hy).1] at le
  exact ⟨tx.1,(Nat.add_le_add_right le 1).trans ((he i).trans
    (card_le_card (subset_inter (tx.2 i hix) sub)))⟩

end MathPapers.Combinatorics.BKWFourDisjointRigid
