import MathPapers.Combinatorics.BKWMixedCubePair

namespace MathPapers.Combinatorics.BKWMixedCubeShape
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

open BKWMixedPackPort BKWMixedPackCount BKWMixedPackSparse
open BKWMixedTightBlock BKWMixedTightSync BKWMixedTightLocal BKWMixedTightInternal
open BKWMixedRestSet BKWMixedTightRoom BKWMixedRestFill

open BKWBalancedOrder

structure Cubic (h : Setting G b) (i : Idx G b) : Prop where
  one : (pairs G b).card = 1
  side : ∀ t, (shoreSet b t).card = 4
  reg : ∀ a, d G a = 3

variable {h : Setting G b} {i : Idx G b}

theorem unique (g : Cubic h i) (j : Idx G b) : j = i :=
  Subtype.ext (card_le_one.mp g.one.le _ j.property _ i.property)

theorem local_rest (g : Cubic h i) {a} : a ∈ rest h ↔ a ∉ points h i := by
  constructor
  · intro p k
    exact ((BKWMixedRestSet.member h).mp p).2 (in_cover h i k)
  intro k
  refine (BKWMixedRestSet.member h).mpr ⟨g.reg _,?_⟩
  intro p
  have t := BKWMixedTightFinish.embedded h p
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp t
  rw [unique g j] at hj
  exact k (inl_mem_disjSum.mp hj)

theorem two (g : Cubic h i) (t : Bool) : ((rest h).filter (fun a => b a = t)).card = 2 := by
  obtain ⟨a,c,v,r⟩ := colors h i
  cases t
  · have eq : (rest h).filter (fun a => b a = false) =
        ((shoreSet b false).erase (x i)).erase (w h i) := by
      ext u
      simp only [mem_filter,local_rest g,points,mem_insert,mem_singleton,mem_erase,
        shoreSet,mem_univ,true_and]
      by_cases k : b u = false
      · have uy : u ≠ y i := by intro e; rw [e,c] at k; contradiction
        have uz : u ≠ z h i := by intro e; rw [e,v] at k; contradiction
        simp [uy,uz,k,and_comm]
      simp [k]
    have p : x i ∈ shoreSet b false := mem_filter.mpr ⟨mem_univ _,a⟩
    have q : w h i ∈ (shoreSet b false).erase (x i) :=
      mem_erase.mpr ⟨(disjoint_xw h i i).symm,mem_filter.mpr ⟨mem_univ _,r⟩⟩
    rw [eq,card_erase_of_mem q,card_erase_of_mem p,g.side]
  · have eq : (rest h).filter (fun a => b a = true) =
        ((shoreSet b true).erase (y i)).erase (z h i) := by
      ext u
      simp only [mem_filter,local_rest g,points,mem_insert,mem_singleton,mem_erase,
        shoreSet,mem_univ,true_and]
      by_cases k : b u = true
      · have ux : u ≠ x i := by intro e; rw [e,a] at k; contradiction
        have uw : u ≠ w h i := by intro e; rw [e,r] at k; contradiction
        simp [ux,uw,k,and_comm]
      simp [k]
    have p : y i ∈ shoreSet b true := mem_filter.mpr ⟨mem_univ _,c⟩
    have q : z h i ∈ (shoreSet b true).erase (y i) :=
      mem_erase.mpr ⟨(disjoint_yz h i i).symm,mem_filter.mpr ⟨mem_univ _,v⟩⟩
    rw [eq,card_erase_of_mem q,card_erase_of_mem p,g.side]

theorem thin (g : Cubic h i) {a} (p : a ∈ rest h) {c} (ac : a ≠ c) : mult G a c ≤ 1 := by
  have miss := (local_rest g).mp p
  by_contra! r
  obtain ⟨v,t,l⟩ := BKWMixedPackPair.outer h ac r
  have diff := h.side _ (mem_univ _) _ (mem_univ _) l.1
  cases ha : b a
  · have hc : b c = true := by cases he : b c <;> simp [ha,he] at diff ⊢
    let j : Idx G b := ⟨(a,c),mem_filter.mpr ⟨mem_univ _,ha,hc,l.2.1⟩⟩
    have q : a = x i := congrArg x (unique g j)
    exact miss (by rw [q]; simp [points])
  · have hc : b c = false := by cases he : b c <;> simp [ha,he] at diff ⊢
    let j : Idx G b := ⟨(c,a),mem_filter.mpr ⟨mem_univ _,hc,ha,(BKWMixedPackPair.reverse G a c).trans l.2.1⟩⟩
    have q : a = y i := congrArg y (unique g j)
    exact miss (by rw [q]; simp [points])

theorem three (g : Cubic h i) {a} (thin : ∀ c, a ≠ c → mult G a c ≤ 1) :
    (nbr G univ a).card = 3 := by
  have inj : Set.InjOn (opposite G a) (BKWCut.star G a) := by
    intro j hj k hk eq
    have r := (mem_filter.mp hj).2
    have s := (mem_filter.mp hk).2
    have p := BKWSevenSurface.other_incident G s
    rw [←eq] at p
    exact card_le_one.mp (thin _ (BKWSevenDiamond.opposite_ne G r).symm)
      j ((mem_bundle G).mpr ⟨r,BKWSevenSurface.other_incident G r⟩)
      k ((mem_bundle G).mpr ⟨s,p⟩)
  rw [BKWEightConfigurations.neighbors_eq,card_image_of_injOn inj]
  exact g.reg _

theorem adjacent (g : Cubic h i) {a u v} (p : a ∈ rest h)
    (miss : ¬ linked G a u) (cu : b u = !(b a)) (cv : b v = !(b a)) (vu : v ≠ u) :
    linked G a v := by
  have sub : nbr G univ a ⊆ (shoreSet b (!(b a))).erase u := by
    intro c hc
    have k := (mem_filter.mp hc).2
    have d := h.side _ (mem_univ _) _ (mem_univ _) k
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,
      mem_filter.mpr ⟨mem_univ _,by cases s : b a <;> cases t : b c <;> simp [s,t] at d ⊢⟩⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (show u ∈ shoreSet b (!(b a)) from mem_filter.mpr ⟨mem_univ _,cu⟩),
      g.side,three g (fun _ => thin g p)])
  have : v ∈ nbr G univ a := by
    rw [eq]; exact mem_erase.mpr ⟨vu,mem_filter.mpr ⟨mem_univ _,cv⟩⟩
  exact (mem_filter.mp this).2

end MathPapers.Combinatorics.BKWMixedCubeShape
