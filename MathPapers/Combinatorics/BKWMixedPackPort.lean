import MathPapers.Combinatorics.BKWMixedPackPair

namespace MathPapers.Combinatorics.BKWMixedPackPort
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets BKWMixedPackPair
variable {G : Multi n m} {b : Fin n → Bool}

theorem left (h : Setting G b) (i : Idx G b) : ∃ z e, Corner G (y i) (x i) z e :=
  BKWMixedPackPair.outer h (ne i) (mem i).2.2.ge

theorem right (h : Setting G b) (i : Idx G b) : ∃ w f, Corner G (x i) (y i) w f :=
  BKWMixedPackPair.outer h (ne i).symm ((BKWMixedPackPair.reverse G _ _).trans (mem i).2.2).ge

noncomputable def z (h : Setting G b) (i : Idx G b) := (left h i).choose
noncomputable def w (h : Setting G b) (i : Idx G b) := (right h i).choose
noncomputable def e (h : Setting G b) (i : Idx G b) := (left h i).choose_spec.choose
noncomputable def f (h : Setting G b) (i : Idx G b) := (right h i).choose_spec.choose

theorem first (h : Setting G b) (i : Idx G b) : Corner G (y i) (x i) (z h i) (e h i) :=
  (left h i).choose_spec.choose_spec

theorem second (h : Setting G b) (i : Idx G b) : Corner G (x i) (y i) (w h i) (f h i) :=
  (right h i).choose_spec.choose_spec

theorem colors (h : Setting G b) (i : Idx G b) :
    b (x i) = false ∧ b (y i) = true ∧ b (z h i) = true ∧ b (w h i) = false := by
  obtain ⟨a,c,_⟩ := mem i
  have p := h.side _ (mem_univ _) _ (mem_univ _) (center_link G (first h i))
  have q := h.side _ (mem_univ _) _ (mem_univ _) (center_link G (second h i))
  rw [a] at p
  rw [c] at q
  exact ⟨a,c,by cases v : b (z h i) <;> simp_all,by cases v : b (w h i) <;> simp_all⟩

theorem inject_z (h : Setting G b) : Function.Injective (z h) := by
  intro i j eq
  apply inject_x h
  by_contra xne
  have a := first h j
  rw [←eq] at a
  exact h.unique _ _ _ _ _ _ _ ⟨first h i,a,xne⟩

theorem inject_w (h : Setting G b) : Function.Injective (w h) := by
  intro i j eq
  apply inject_y h
  by_contra yne
  have a := second h j
  rw [←eq] at a
  exact h.unique _ _ _ _ _ _ _ ⟨second h i,a,yne⟩

theorem disjoint_xw (h : Setting G b) (i j : Idx G b) : x i ≠ w h j := by
  intro eq
  have a := second h j
  rw [←eq] at a
  have := (h.sep _ _ _ _ a).2 _ (ne i)
  have := (mem i).2.2
  omega

theorem disjoint_yz (h : Setting G b) (i j : Idx G b) : y i ≠ z h j := by
  intro eq
  have a := first h j
  rw [←eq] at a
  have := (h.sep _ _ _ _ a).2 _ (ne i).symm
  have := (BKWMixedPackPair.reverse G _ _).trans (mem i).2.2
  omega

theorem degrees (h : Setting G b) (i : Idx G b) :
    d G (x i) = 3 ∧ d G (y i) = 3 ∧ d G (z h i) = 3 ∧ d G (w h i) = 3 := by
  have three {a c} (neq : a ≠ c) (k : mult G a c = 2) : d G a = 3 := by
    have := distinct_bound G neq
    have r : 2 ≤ sdeg G a := h.min a (mem_univ _)
    have t : d G a ≤ 3 := (star_le G a).trans h.cap
    omega
  exact ⟨three (ne i) (mem i).2.2,three (ne i).symm (second h i).2.1,
    (h.sep _ _ _ _ (first h i)).1,(h.sep _ _ _ _ (second h i)).1⟩

end MathPapers.Combinatorics.BKWMixedPackPort
