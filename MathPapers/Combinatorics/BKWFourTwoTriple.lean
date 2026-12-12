import MathPapers.Combinatorics.BKWFourTwoReserve

namespace MathPapers.Combinatorics.BKWFourTwoTriple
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
theorem triple (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (num : (hard G s).card=3)
    (w) (ok : coloring G E w)
    (y z t : Fin n) (c : ℕ) (shape : hard G s={t,y,z}) (ty : t≠y) (tz : t≠z) (yz : y≠z)
    (ct : c∉paletteAt G V w t) (all : ∀ x∈saturatedRows G s, c∈paletteAt G V w x)
    (a b) (ha : a∈(paletteAt G V w y).erase c) (hb : b∈(paletteAt G V w z).erase c) (d) (hd : d∈paletteAt G V w t) :
    a≠b ∧ d≠a ∧ d≠b ∧ ∃ x∈unsat G s, nbr G (hard G s) x=hard G s ∧ paletteAt G V w x={d,a,b} := by
  let f (v : Fin n) := if v=t then d else if v=y then a else b
  obtain ⟨ac,ay⟩ := mem_erase.mp ha
  obtain ⟨bc,bz⟩ := mem_erase.mp hb
  have dc : d≠c := fun eq => ct (eq ▸ hd)
  have pick (v) (h : v∈hard G s) : f v∈paletteAt G V w v := by
    rw [shape] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · simpa [f] using hd
    · simpa [f,Ne.symm ty] using ay
    · simpa [f,Ne.symm tz,Ne.symm yz] using bz
  obtain ⟨x,hx,block⟩ := blocker G s bp V E (standard G s V hv) bad w ok f pick
  have out : x∈unsat G s := by
    refine mem_sdiff.mpr ⟨hx,fun h => ?_⟩
    obtain ⟨_,_,eq⟩ := mem_image.mp (block (all x h))
    unfold f at eq
    split at eq
    · contradiction
    · split at eq <;> contradiction
  have size := loose G s V hv w x out
  have count := size.trans ((card_le_card block).trans card_image_le)
  have eq : nbr G (hard G s) x=hard G s := eq_of_subset_of_card_le (filter_subset _ _) (num.le.trans count)
  have sub : paletteAt G V w x⊆{d,a,b} := by
    intro u hu
    obtain ⟨_,_,e⟩ := mem_image.mp (block hu)
    rw [←e]; unfold f; split_ifs <;> simp
  have cap : ({d,a,b} : Finset ℕ).card≤3 := (card_insert_le ..).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have full := size.trans (card_le_card sub)
  refine ⟨?_,?_,?_,x,out,eq,eq_of_subset_of_card_le sub (cap.trans size)⟩
  · intro h; subst b
    rw [insert_eq_of_mem (mem_singleton_self a)] at full
    exact (by decide : ¬3≤2) (full.trans Finset.card_le_two)
  · intro h; subst d
    rw [insert_eq_of_mem (mem_insert_self a {b})] at full
    exact (by decide : ¬3≤2) (full.trans Finset.card_le_two)
  · intro h; subst d
    rw [insert_eq_of_mem (show b∈({a,b} : Finset ℕ) by simp)] at full
    exact (by decide : ¬3≤2) (full.trans Finset.card_le_two)

theorem every (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (num : (hard G s).card=3)
    (sat : (saturatedRows G s).card=2) (w) (ok : coloring G E w)
    (y z t : Fin n) (c : ℕ) (shape : hard G s={t,y,z}) (ty : t≠y) (tz : t≠z) (yz : y≠z)
    (ct : c∉paletteAt G V w t) (all : ∀ x∈saturatedRows G s, c∈paletteAt G V w x)
    (a b) (ha : a∈(paletteAt G V w y).erase c) (hb : b∈(paletteAt G V w z).erase c) :
    a≠b ∧ (∀ d∈paletteAt G V w t, d≠a ∧ d≠b) ∧
    ∀ x∈unsat G s, nbr G (hard G s) x=hard G s ∧ ∃ d∈paletteAt G V w t, paletteAt G V w x={d,a,b} := by
  let L := paletteAt G V w t
  have h := triple G s bp V E hv bad num w ok y z t c shape ty tz yz ct all a b ha hb
  have low : 2≤L.card := two G s V (standard G s V hv) w _
  obtain ⟨d,hd⟩ := card_pos.mp ((by decide : 0<2).trans_le low)
  choose x hit row using fun i : ↥L => (h i.val i.property).2.2.2
  let f (i : ↥L) : ↥(unsat G s) := ⟨x i,hit i⟩
  have inj : Function.Injective f := by
    intro i j same
    have eq : x i=x j := congrArg Subtype.val same
    have e := (row i).2.symm.trans ((congrArg (paletteAt G V w) eq).trans (row j).2)
    have mem : i.val∈({j.val,a,b} : Finset ℕ) := e ▸ (by simp : i.val∈({i.val,a,b} : Finset ℕ))
    have no := h i.val i.property
    simp only [mem_insert,mem_singleton,no.2.1,no.2.2.1,or_false] at mem
    exact Subtype.ext mem
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe,count G s width sat] at card
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,count G s width sat]; exact le_antisymm card low⟩).surjective
  refine ⟨(h d hd).1,fun v hv' => ⟨(h v hv').2.1,(h v hv').2.2.1⟩,fun u hu => ?_⟩
  obtain ⟨i,e⟩ := onto ⟨u,hu⟩
  have eq : x i=u := congrArg Subtype.val e
  rw [←eq]
  exact ⟨(row i).1,i.val,i.property,(row i).2⟩

end MathPapers.Combinatorics.BKWFourTwoTriple
