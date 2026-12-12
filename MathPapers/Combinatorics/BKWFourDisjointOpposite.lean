import MathPapers.Combinatorics.BKWFourDisjointShared

namespace MathPapers.Combinatorics.BKWFourDisjointOpposite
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
theorem left_block (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (w) (ok : coloring G E w) (f : Fin n → ℕ)
    (pick : ∀ x∈shoreSet s false, f x∈paletteAt G V w x) :
    ∃ y∈hard G s, paletteAt G V w y⊆(shoreSet s false).image f := by
  by_contra! h
  apply bad
  exact BKWFourBankPair.finish G s bp V E (standard G s V hv) w ok
    ⟨_,fun x hx => ⟨f x,pick x hx,mem_image.mpr ⟨x,hx,rfl⟩⟩,fun y hy => not_subset.mp (h y hy)⟩

theorem upper (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ i, endpointMax G i+1≤(E.get i).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (width : (shoreSet s false).card=4) (z : Fin n) (c) :
    (active G s V z c).card≤3 := by
  by_contra! large
  have eq : active G s V z c=shoreSet s false :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact bad (BKWThreeBankCommon.common G s bp V E hv he c
    (fun x hx => List.mem_toFinset.mp (mem_filter.mp
      (show x∈active G s V z c by rwa [eq])).2.2.2.1))

theorem reverse_bound (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (bad : ¬∃ t, totalLegal G V E t)
    (w) (ok : coloring G E w) (c) (avoid : ∀ i, w.get i≠c)
    (r : Fin n) (absent : c∉(V.get r).toFinset)
    (hits : ∀ x∈shoreSet s false, x≠r → c∈(V.get x).toFinset) :
    (V.get r).toFinset.card≤(star G r).card+
      ((tight G s V).filter fun y => c∈(V.get y).toFinset).card := by
  let L := paletteAt G V w r
  let T := (tight G s V).filter fun y => c∈(V.get y).toFinset
  have force (a : ↥L) : ∃ y∈T, paletteAt G V w y={c,a.val} := by
    let f (x : Fin n) := if x=r then a.val else c
    have pick (x) (hx : x∈shoreSet s false) : f x∈paletteAt G V w x := by
      unfold f
      split
      · subst x; exact a.property
      · exact reserve G V w c avoid x (hits x hx ‹x≠r›)
    obtain ⟨y,hy,block⟩ := left_block G s bp V E hv bad w ok f pick
    have sub : paletteAt G V w y⊆{c,a.val} := by
      intro b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp (block hb)
      unfold f
      split <;> simp
    have eq := eq_of_subset_of_card_le sub (Finset.card_le_two.trans (two G s V (standard G s V hv) w y))
    have cap := (card_le_card sub).trans Finset.card_le_two
    unfold paletteAt at cap
    have := residual_count G V w y
    exact ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,by omega⟩,
      sub_list G V w y (eq.symm ▸ mem_insert_self ..)⟩,eq⟩
  choose y mem row using force
  let f (a : ↥L) : ↥T := ⟨y a,mem a⟩
  have count : L.card≤T.card := by
    suffices Function.Injective f by simpa using Fintype.card_le_of_injective f this
    intro a b same
    have hy : y a=y b := congrArg Subtype.val same
    have e := (row a).symm.trans ((congrArg (paletteAt G V w) hy).trans (row b))
    have hit : a.val∈({c,b.val} : Finset ℕ) := e ▸ (by simp : a.val∈({c,a.val} : Finset ℕ))
    rcases mem_insert.mp hit with ac|ab
    · exact (absent (ac ▸ sub_list G V w r a.property)).elim
    · exact Subtype.ext (mem_singleton.mp ab)
  have rem : (V.get r).toFinset.card≤L.card+(star G r).card := residual_count G V w r
  change _≤_+T.card
  omega

end MathPapers.Combinatorics.BKWFourDisjointOpposite
