import MathPapers.Combinatorics.BKWCrownHost
import Mathlib.Combinatorics.Hall.Finite

/-! Hall witnesses for the missing-edge family are exactly complete
rectangles on more vertices than a single shore. -/
namespace MathPapers.Combinatorics.BKWCrownHall

open Finset BKWCut BKWBalancedOrder BKWVertexGraph BKWCrownHostEmbedding
  BKWRectangleSubgraphs BKWSectionSevenQuestions BKWShannon BKWSevenChoice
  BKWCrownHost
variable {n m d : ℕ}

def Rectangle (G : Multi n m) {s : Fin n → Bool}
    (X : Finset (Side s false)) (Y : Finset (Side s true)) :=
  ∀ x ∈ X, ∀ y ∈ Y, linked G x.val y.val

def NoLarge (G : Multi n m) (s : Fin n → Bool) (k : ℕ) :=
  ∀ X : Finset (Side s false), ∀ Y : Finset (Side s true), Rectangle G X Y → X.card + Y.card ≤ k

def missing (G : Multi n m) (s : Fin n → Bool) (x : Side s false) : Finset (Side s true) :=
  univ.filter (fun y => ¬ linked G x.val y.val)

theorem mem_missing (G : Multi n m) (s : Fin n → Bool) (x : Side s false) (y : Side s true) :
    y ∈ missing G s x ↔ ¬ linked G x.val y.val := by simp [missing]

theorem outside (G : Multi n m) (s : Fin n → Bool) (X : Finset (Side s false)) :
    Rectangle G X (univ \ X.biUnion (missing G s)) := by
  intro x hx y hy
  by_contra no
  exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,(mem_missing G s x y).mpr no⟩)

theorem into_hall (G : Multi n m) (s : Fin n → Bool) (right : (shoreSet s true).card = d+1)
    (small : NoLarge G s (d+1)) (X : Finset (Side s false)) :
    X.card ≤ (X.biUnion (missing G s)).card := by
  have cap := small _ _ (outside G s X)
  rw [card_sdiff (subset_univ _),card_univ,Fintype.card_coe,right] at cap
  omega

theorem matching (G : Multi n m) (s : Fin n → Bool)
    (left : (shoreSet s false).card = d+1) (right : (shoreSet s true).card = d+1)
    (small : NoLarge G s (d+1)) : MissingMatching G s := by
  obtain ⟨f,inj,select⟩ := (all_card_le_biUnion_card_iff_existsInjective' (missing G s)).mp
    (into_hall G s right small)
  let e : Side s false ≃ Side s true := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,left,right])
  have sur : Function.Surjective f := (Finite.injective_iff_surjective_of_equiv e).mp inj
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun x => (mem_missing G s x (f x)).mp (select x)⟩

theorem no_large (G : Multi n m) (s : Fin n → Bool) (right : (shoreSet s true).card = d+1)
    (h : MissingMatching G s) : NoLarge G s (d+1) := by
  obtain ⟨σ,avoid⟩ := h
  intro X Y rect
  have dis : Disjoint (X.image σ) Y := by
    refine disjoint_left.mpr ?_
    intro y hy mem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact avoid x (rect x hx _ mem)
  have bound := card_le_univ (X.image σ ∪ Y)
  rw [card_union_of_disjoint dis,card_image_of_injective X σ.injective,Fintype.card_coe,right] at bound
  exact bound

theorem matching_iff (G : Multi n m) (s : Fin n → Bool)
    (left : (shoreSet s false).card = d+1) (right : (shoreSet s true).card = d+1) :
    MissingMatching G s ↔ NoLarge G s (d+1) :=
  ⟨no_large G s right, matching G s left right⟩

theorem exact_no_large (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (left : (shoreSet s false).card = d+1)
    (right : (shoreSet s true).card = d+1) (small : NoLarge G s (d+1))
    (max : maxDegree G = d) (ok : Covered d) :
    IsLeast {k | totalChoosable G k} (budget d) :=
  exact_matching G hs s bp left ((matching_iff G s left right).mpr small) max ok

theorem mixed_no_large (G : Multi n m) (hs : simple G) (s : Fin n → Bool)
    (bp : twoColor G univ s) (left : (shoreSet s false).card = d+1)
    (right : (shoreSet s true).card = d+1) (small : NoLarge G s (d+1))
    (max : maxDegree G = d) (ok : Covered d) :
    mixedChoosable G (maxDegree G + 2) (maxDegree G + 1) :=
  mixed_matching G hs s bp left ((matching_iff G s left right).mpr small) max ok

end MathPapers.Combinatorics.BKWCrownHall
