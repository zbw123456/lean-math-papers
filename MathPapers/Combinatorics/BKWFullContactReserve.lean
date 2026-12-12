import MathPapers.Combinatorics.BKWFullContactDisjoint

namespace MathPapers.Combinatorics.BKWFullContactReserve
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeBankVolume BKWFourBankLists BKWFourBankHall BKWFourBankGap BKWFourBankBarrier
open BKWFourDisjointBlock
open BKWFourDisjointRigid
open BKWFourDisjoint
open BKWFourDisjointShared
open BKWFourDisjointOpposite
open BKWFourDisjointProfile
open BKWFourDisjointFourth
open BKWFourDisjointWide
open BKWFourDisjointCases
open BKWFourTwoOverlap
open BKWFourTwoReserve
open BKWFourTwoTriple
open BKWFourTwoExact
open BKWFourTwo
open BKWFourMixedLast
open BKWFourMixedHall
open BKWFourMixedSlack
open BKWFourMixedCluster
open BKWFourMixed
open BKWThreeFullForce BKWThreeFullShared BKWThreeFullResidual
open BKWTripleContactEmbed BKWTripleContactTwin BKWContactStarTree BKWContactStarFault
open BKWFullContactSingle
open BKWFullContactDisjoint

theorem unique_colour (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (E : Input m ℕ) (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (e) (c) (hc : c∈(E.get e).toFinset) :
    ∃ w, coloring G E w ∧ w.get e=c ∧ ∀ i, w.get i=c → i=e := by
  obtain ⟨w,ok,avoid⟩ := BKWFourBankPair.avoid G s bp E he c
  let v := Vector.ofFn fun i => if i=e then c else w.get i
  refine ⟨v,⟨fun i => ?_,fun i j adj eq => ?_⟩,by simp [v,BKWRegularize.row_get],?_⟩
  · by_cases h : i=e
    · simpa [v,BKWRegularize.row_get,h] using List.mem_toFinset.mp hc
    · simpa [v,BKWRegularize.row_get,h] using ok.1 i
  · simp only [v,BKWRegularize.row_get] at eq
    split at eq <;> split at eq
    · exact ‹i=e›.trans ‹j=e›.symm
    · exact (avoid j eq.symm).elim
    · exact (avoid i eq).elim
    · exact ok.2 i j adj eq
  · intro i eq
    by_contra ne
    exact avoid i (by simpa [v,BKWRegularize.row_get,ne] using eq)

theorem required (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4)
    (y) (hy : y∈hard G s) (x) (hx : x∈shoreSet s false)
    (u) (hu : u∈(shoreSet s false).erase x) (e) (ue : incident G u e) (ye : incident G y e)
    (c) (hc : c∈(E.get e).toFinset) (all : ∀ v∈(hard G s).erase y, c∈(V.get v).toFinset) :
    c∈(V.get x).toFinset := by
  by_contra miss
  have no : c∉(V.get y).toFinset := by
    intro hit
    exact bad (BKWFourDisjointShared.common G s bp V E hv he c
      (fun v mv => by by_cases h : v=y; exact h.symm ▸ hit; exact all v (mem_erase.mpr ⟨h,mv⟩)))
  obtain ⟨w,ok,eq,unique⟩ := unique_colour G s bp E he e c hc
  have big : 3≤(paletteAt G V w y).card :=
    BKWFourBankHall.extra G V w y e ye (by rw [eq]; exact no)
      (by have := hv y; have := degree_le_max G y; omega)
  have su := (mem_filter.mp (mem_of_mem_erase hu)).2
  have sy := (mem_filter.mp (mem_filter.mp hy).1).2
  have ne : u≠y := by intro p; rw [p,sy] at su; contradiction
  have avail (v) (mv : v∈(hard G s).erase y) : c∈paletteAt G V w v := by
    refine List.mem_toFinset.mpr ((residual_mem ..).mpr ⟨List.mem_toFinset.mp (all v mv),?_⟩)
    intro used
    obtain ⟨i,hi,e'⟩ := mem_image.mp used
    have vi : incident G v e := unique i e' ▸ (mem_filter.mp hi).2
    have sv := (mem_filter.mp (mem_filter.mp (mem_of_mem_erase mv)).1).2
    have vu : v≠u := by intro p; rw [p,su] at sv; contradiction
    have vy := (mem_erase.mp mv).1
    rcases BKWFourBankHall.ends G u y e ne ue ye with ⟨p,q⟩|⟨p,q⟩ <;>
      simp only [incident,p,q] at vi <;> tauto
  let I := ((shoreSet s false).erase x).erase u
  have few : I.card=2 := by unfold I; rw [card_erase_of_mem hu,card_erase_of_mem hx,width]
  have supply (a) (ma : a∈paletteAt G V w y) : ∃ i∈I, paletteAt G V w i⊆{a,c} := by
    let f (i) := if i=y then a else c
    have pick (i) (mi : i∈hard G s) : f i∈paletteAt G V w i := by
      by_cases h : i=y
      · subst i; simpa [f] using ma
      · simpa [f,h] using avail i (mem_erase.mpr ⟨h,mi⟩)
    obtain ⟨i,mi,sub⟩ := blocker G s bp V E (standard G s V hv) bad w ok f pick
    have p : paletteAt G V w i⊆{a,c} := by
      intro b mb
      obtain ⟨j,_,rfl⟩ := mem_image.mp (sub mb)
      unfold f; split <;> simp
    have ci : c∈paletteAt G V w i := by
      rw [(BKWTripleContactSlots.pair _ (two G s V (standard G s V hv) w i) _ _ p).1]; simp
    obtain ⟨mem,out⟩ := (residual_mem ..).mp (List.mem_toFinset.mp ci)
    have ix : i≠x := fun h => miss (h ▸ List.mem_toFinset.mpr mem)
    have iu : i≠u := fun h => out (mem_image.mpr
      ⟨e,mem_filter.mpr ⟨mem_univ _,h.symm ▸ ue⟩,eq⟩)
    exact ⟨i,mem_erase.mpr ⟨iu,mem_erase.mpr ⟨ix,mi⟩⟩,p⟩
  have cap := (BKWTripleContactSlots.slots I _ (fun _ => c) _ (two G s V (standard G s V hv) w) supply).1
  omega

end MathPapers.Combinatorics.BKWFullContactReserve
