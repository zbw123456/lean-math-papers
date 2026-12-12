import MathPapers.Combinatorics.BKWFourTwoOverlap

namespace MathPapers.Combinatorics.BKWFourTwoReserve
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
theorem first (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (w) (ok : coloring G E w)
    (y z t : Fin n) (c : ℕ) (shape : hard G s={t,y,z}) (ty : t≠y) (tz : t≠z)
    (cy : c∈paletteAt G V w y) (cz : c∈paletteAt G V w z) (_ct : c∉paletteAt G V w t) (d) (hd : d∈paletteAt G V w t) :
    ∃ x∈saturatedRows G s, paletteAt G V w x={c,d} := by
  let f (v : Fin n) := if v=t then d else c
  have pick (v) (h : v∈hard G s) : f v∈paletteAt G V w v := by
    rw [shape] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · simpa [f] using hd
    · simpa [f,Ne.symm ty] using cy
    · simpa [f,Ne.symm tz] using cz
  have room := standard G s V hv
  obtain ⟨x,hx,block⟩ := blocker G s bp V E room bad w ok f pick
  have sub : paletteAt G V w x⊆{c,d} := by
    intro a ha
    obtain ⟨_,_,eq⟩ := mem_image.mp (block ha)
    rw [←eq]; unfold f; split <;> simp
  have size := (card_le_card sub).trans Finset.card_le_two
  refine ⟨x,?_,eq_of_subset_of_card_le sub (Finset.card_le_two.trans (two G s V room w x))⟩
  by_contra out
  have := loose G s V hv w x (mem_sdiff.mpr ⟨hx,out⟩)
  omega

theorem all_rows (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (sat : (saturatedRows G s).card=2) (w) (ok : coloring G E w)
    (y z t : Fin n) (c : ℕ) (shape : hard G s={t,y,z}) (ty : t≠y) (tz : t≠z)
    (cy : c∈paletteAt G V w y) (cz : c∈paletteAt G V w z) (ct : c∉paletteAt G V w t) :
    (paletteAt G V w t).card=2 ∧ ∀ x∈saturatedRows G s, c∈paletteAt G V w x := by
  let L := paletteAt G V w t
  choose x hit row using fun d : ↥L => first G s bp V E hv bad w ok y z t c shape ty tz cy cz ct
    d.val d.property
  let f (d : ↥L) : ↥(saturatedRows G s) := ⟨x d,hit d⟩
  have inj : Function.Injective f := by
    intro a b same
    have eq : x a=x b := congrArg Subtype.val same
    have e := (row a).symm.trans ((congrArg (paletteAt G V w) eq).trans (row b))
    have mem : a.val∈({c,b.val} : Finset ℕ) := e ▸ (by simp : a.val∈({c,a.val} : Finset ℕ))
    have ne : a.val≠c := fun h => ct (h ▸ a.property)
    exact Subtype.ext (mem_singleton.mp ((mem_insert.mp mem).resolve_left ne))
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe,sat] at card
  have size : L.card=2 := le_antisymm card (two G s V (standard G s V hv) w _)
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,size,sat]⟩).surjective
  refine ⟨size,fun u hu => ?_⟩
  obtain ⟨a,h⟩ := onto ⟨u,hu⟩
  have eq : x a=u := congrArg Subtype.val h
  rw [←eq,row]
  simp

end MathPapers.Combinatorics.BKWFourTwoReserve
