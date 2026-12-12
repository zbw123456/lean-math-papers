import MathPapers.Combinatorics.BKWFourDisjointProfile

namespace MathPapers.Combinatorics.BKWFourDisjointFourth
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
def picked (G : Multi n m) (x y z : Fin n) (a b : ℕ) :=
  (nbr G {y,z} x).image (fun t => if t=y then a else b)

theorem necessary (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4)
    (y z t) (shape : hard G s={t,y,z}) (ty : t≠y) (tz : t≠z) (yz : y≠z)
    (w) (ok : coloring G E w) (four : 4≤(paletteAt G V w t).card)
    (dis : Disjoint (paletteAt G V w y) (paletteAt G V w z))
    (a b) (ha : a∈paletteAt G V w y) (hb : b∈paletteAt G V w z) :
    ∃ x∈shoreSet s false, paletteAt G V w x⊆picked G x y z a b := by
  by_contra! no
  let L := paletteAt G V w
  have room := standard G s V hv
  have ask (d) (hd : d∈L t) : ∃ x∈shoreSet s false, L x⊆insert d (picked G x y z a b) := by
    let r (i : Fin n) := if i=t then d else if i=y then a else b
    have read (i) (hi : i∈hard G s) : r i∈L i := by
      rw [shape] at hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · simpa [r] using hd
      · simpa [r,Ne.symm ty] using ha
      · simpa [r,Ne.symm tz,Ne.symm yz] using hb
    obtain ⟨x,hx,block⟩ := blocker G s bp V E room bad w ok r read
    refine ⟨x,hx,fun u hu => ?_⟩
    obtain ⟨v,hv',rfl⟩ := mem_image.mp (block hu)
    obtain ⟨h,adj⟩ := mem_filter.mp hv'
    rw [shape] at h
    by_cases ne : v=t
    · simp [r,ne]
    exact mem_insert_of_mem (mem_image.mpr
      ⟨v,mem_filter.mpr ⟨(mem_insert.mp h).resolve_left ne,adj⟩,by simp [r,ne]⟩)
  choose x hit sub using fun d : ↥(L t) => ask d.val d.property
  have fresh (d : ↥(L t)) : d.val∈L (x d) ∧ d.val∉picked G (x d) y z a b := by
    obtain ⟨u,hu,out⟩ := not_subset.mp (no (x d) (hit d))
    have eq := (mem_insert.mp (sub d hu)).resolve_right out
    exact ⟨eq ▸ hu,eq ▸ out⟩
  let f (d : ↥(L t)) : ↥(shoreSet s false) := ⟨x d,hit d⟩
  have inj : Function.Injective f := by
    intro d e h
    have eq : x d=x e := congrArg Subtype.val h
    have b' := sub e (show d.val∈L (x e) from eq ▸ (fresh d).1)
    exact Subtype.ext ((mem_insert.mp b').resolve_right (eq ▸ (fresh d).2))
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe,width] at card
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,width]; exact le_antisymm card four⟩).surjective
  let P : Finset ℕ := {a,b}
  have ab (j i) (hi : i∈picked G (x j) y z a b) : i∈P := by
    obtain ⟨_,_,eq⟩ := mem_image.mp hi
    rw [←eq]; split <;> simp [P]
  have next (i) (hi : i∈hard G s) : ∃ u∈L i, u∉P := by
    rw [shape] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact exists_mem_not_mem_of_card_lt_card (Finset.card_le_two.trans_lt (lt_of_lt_of_le (by decide : 2<4) four))
    · obtain ⟨d,h⟩ := card_pos.mp (by have := two G s V room w i; have := pred_card_le_card_erase (s:=paletteAt G V w i) (a:=a); omega : 0<((paletteAt G V w i).erase a).card)
      obtain ⟨ne,inside⟩ := mem_erase.mp h
      exact ⟨d,inside,fun h => disjoint_left.mp dis
        ((mem_singleton.mp ((mem_insert.mp h).resolve_left ne)) ▸ inside) hb⟩
    · obtain ⟨d,h⟩ := card_pos.mp (by have := two G s V room w i; have := pred_card_le_card_erase (s:=paletteAt G V w i) (a:=b); omega : 0<((paletteAt G V w i).erase b).card)
      obtain ⟨ne,inside⟩ := mem_erase.mp h
      exact ⟨d,inside,fun h => disjoint_left.mp dis ha
        (((mem_insert.mp h).resolve_right (fun e => ne (mem_singleton.mp e))) ▸ inside)⟩
  let r (i) := if hi : i∈hard G s then (next i hi).choose else 0
  have read (i) (hi : i∈hard G s) : r i∈L i ∧ r i∉P := by
    simpa [r,hi] using (next i hi).choose_spec
  obtain ⟨v,hv',block⟩ := blocker G s bp V E room bad w ok r (fun i hi => (read i hi).1)
  obtain ⟨d,eq⟩ := onto ⟨v,hv'⟩
  have same : x d=v := congrArg Subtype.val eq
  subst v
  have sm : L (x d)⊆{d.val} := by
    intro u hu
    rcases mem_insert.mp (sub d hu) with e|e
    · exact mem_singleton.mpr e
    obtain ⟨i,hi,eq'⟩ := mem_image.mp (block hu)
    exact ((read i (mem_filter.mp hi).1).2 (eq'.symm ▸ ab d u e)).elim
  have := (two G s V room w (x d)).trans (card_le_card sm)
  simp at this

end MathPapers.Combinatorics.BKWFourDisjointFourth
