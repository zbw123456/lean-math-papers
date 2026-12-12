import MathPapers.Combinatorics.BKWFourDisjoint

namespace MathPapers.Combinatorics.BKWFourDisjointShared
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
def active (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ) (z : Fin n) (c : ℕ) :=
  (shoreSet s false).filter fun x => (star G x).card=maxDegree G ∧
    (V.get x).toFinset.card=maxDegree G+2 ∧ c∈(V.get x).toFinset ∧ linked G x z ∧
    ∃ y∈hard G s, y≠z ∧ linked G x y

theorem standard (G : Multi n m) (s : Fin n → Bool) (V : Input n ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card) : budget G s V :=
  ⟨fun x _ => (Nat.add_le_add_right (degree_le_max G x) 2).trans (hv x),fun y _ => hv y⟩

theorem common (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (c) (all : ∀ y∈hard G s, c∈(V.get y).toFinset) :
    ∃ t, totalLegal G V E t := by
  by_contra bad
  obtain ⟨w,ok,avoid⟩ := BKWFourBankPair.avoid G s bp E he c
  have room := standard G s V hv
  obtain ⟨x,_,block⟩ := blocker G s bp V E room bad w ok (fun _ => c)
    (fun y hy => reserve G V w c avoid y (all y hy))
  have sub : paletteAt G V w x⊆{c} := by
    intro a ha
    obtain ⟨_,_,eq⟩ := mem_image.mp (block ha)
    exact mem_singleton.mpr eq.symm
  have := (two G s V room w x).trans (card_le_card sub)
  simp at this

theorem mandatory (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (z : Fin n) (_hz : z∈hard G s) (c) (shared : ∀ y∈hard G s, y≠z → c∈(V.get y).toFinset)
    (w) (ok : coloring G E w) (avoid : ∀ i, w.get i≠c)
    (a) (ha : a∈paletteAt G V w z) :
    ∃ x∈active G s V z c, paletteAt G V w x={c,a} := by
  have no : c∉(V.get z).toFinset := by
    intro inside
    exact bad (common G s bp V E hv he c
      (fun y hy => if h : y=z then h.symm ▸ inside else shared y hy h))
  have ne : a≠c := fun eq => no (eq ▸ sub_list G V w z ha)
  let r (y : Fin n) := if y=z then a else c
  have ready (y) (hy : y∈hard G s) : r y∈paletteAt G V w y := by
    unfold r
    split
    · subst y; exact ha
    · exact reserve G V w c avoid y (shared y hy ‹y≠z›)
  have room := standard G s V hv
  obtain ⟨x,hx,block⟩ := blocker G s bp V E room bad w ok r ready
  have sub : paletteAt G V w x⊆{c,a} := by
    intro u hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp (block hu)
    simp only [r,mem_insert,mem_singleton]
    split <;> simp
  have eq := eq_of_subset_of_card_le sub (Finset.card_le_two.trans (two G s V room w x))
  have size := card_le_card sub
  have small := size.trans Finset.card_le_two
  unfold paletteAt at small
  have := residual_count G V w x
  have := hv x
  have := degree_le_max G x
  have cm : c∈paletteAt G V w x := eq.symm ▸ mem_insert_self ..
  have am : a∈paletteAt G V w x := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨y,hy,cy⟩ := mem_image.mp (block cm)
  obtain ⟨j,hj,aj⟩ := mem_image.mp (block am)
  have yz : y≠z := by intro h; exact ne (by simpa [r,h] using cy)
  have jz : j=z := by by_contra h; exact ne (by simpa [r,h] using aj.symm)
  subst j
  exact ⟨x,mem_filter.mpr ⟨hx,by omega,by omega,sub_list G V w x cm,(mem_filter.mp hj).2,
    y,(mem_filter.mp hy).1,yz,(mem_filter.mp hy).2⟩,eq⟩

theorem bound (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (z : Fin n) (hz : z∈hard G s) (c) (shared : ∀ y∈hard G s, y≠z → c∈(V.get y).toFinset) :
    (V.get z).toFinset.card≤(star G z).card+(active G s V z c).card := by
  obtain ⟨w,ok,avoid⟩ := BKWFourBankPair.avoid G s bp E he c
  let L := paletteAt G V w z
  choose x hx eq using fun a : ↥L => mandatory G s bp V E hv he bad z hz c shared w ok avoid a.val a.property
  have inj : Function.Injective x := by
    intro a b same
    have e := (eq a).symm.trans ((congrArg (paletteAt G V w) same).trans (eq b))
    have mem : a.val∈({c,b.val} : Finset ℕ) := e ▸ (by simp : a.val∈({c,a.val} : Finset ℕ))
    rcases mem_insert.mp mem with ac|ab
    · have h := two G s V (standard G s V hv) w (x a)
      rw [eq a,ac] at h
      simp at h
    · exact Subtype.ext (mem_singleton.mp ab)
  let f (a : ↥L) : ↥(active G s V z c) := ⟨x a,hx a⟩
  have count := Fintype.card_le_of_injective f (fun _ _ h => inj (congrArg Subtype.val h))
  rw [Fintype.card_coe,Fintype.card_coe] at count
  have rem : (V.get z).toFinset.card≤L.card+(star G z).card := residual_count G V w z
  omega

end MathPapers.Combinatorics.BKWFourDisjointShared
