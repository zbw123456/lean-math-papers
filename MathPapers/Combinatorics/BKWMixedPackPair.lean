import MathPapers.Combinatorics.BKWMixedForkReduction

namespace MathPapers.Combinatorics.BKWMixedPackPair
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWSevenState BKWForestBundles
  BKWCrownMultiCounts BKWCrownBundleCounts BKWShannon BKWThresholdDrop
  BKWMixedChainShape BKWMixedChainChoice BKWCrownBundleRoom
variable {n m : ℕ}

open BKWMixedCornerShape BKWMixedForkShape BKWMixedForkReduction BKWCoreSets

structure Setting (G : Multi n m) (b : Fin n → Bool) : Prop where
  side : twoColor G univ b
  cap : maxDegree G ≤ 3
  min : minTwo G univ
  sep : Separated G
  unique : UniqueNeighbor G

def pairs (G : Multi n m) (b : Fin n → Bool) :=
  (univ : Finset (Fin n × Fin n)).filter fun i =>
    b i.1 = false ∧ b i.2 = true ∧ mult G i.1 i.2 = 2

abbrev Idx (G : Multi n m) (b : Fin n → Bool) := ↥(pairs G b)

variable {G : Multi n m} {b : Fin n → Bool}

def x (i : Idx G b) := i.val.1
def y (i : Idx G b) := i.val.2

theorem mem (i : Idx G b) : b (x i) = false ∧ b (y i) = true ∧ mult G (x i) (y i) = 2 :=
  (mem_filter.mp i.property).2

theorem ne (i : Idx G b) : x i ≠ y i := by
  intro eq
  have a := (mem i).1
  rw [eq,(mem i).2.1] at a
  contradiction

theorem reverse (G : Multi n m) (a c) : mult G c a = mult G a c :=
  congrArg Finset.card (bundle_swap G c a)

theorem outer (h : Setting G b) {a c} (ac : a ≠ c) (double : 2 ≤ mult G a c) :
    ∃ z e, Corner G c a z e := by
  have d2 : 2 ≤ sdeg G a := h.min a (mem_univ _)
  have bd : d G a ≤ 3 := (star_le G a).trans h.cap
  have := distinct_bound G ac
  have eq : mult G a c = 2 := by omega
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (bundle G a c).card by change 0 < mult G a c; omega)
  obtain ⟨i,j⟩ := (mem_bundle G).mp hf
  have more : ({c} : Nodes n).card < (nbr G univ a).card := by
    rw [card_singleton]; exact d2
  obtain ⟨z,hz,nc⟩ := exists_mem_not_mem_of_card_lt_card more
  have az := (mem_filter.mp hz).2
  have an : a ≠ z := by rintro rfl; exact BKWVertexGraph.no_self G _ az
  have cn : c ≠ z := by simpa [ne_comm] using nc
  obtain ⟨e,k⟩ := az
  refine ⟨z,e,shared_link G ac i j,eq,cn,an,?_⟩
  rcases k with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨.inl p.symm,.inr q.symm⟩
  · exact ⟨.inr q.symm,.inl p.symm⟩

theorem unique_mate (h : Setting G b) {a c d} (ac : a ≠ c) (ad : a ≠ d)
    (p : mult G a c = 2) (q : mult G a d = 2) : c = d := by
  by_contra neq
  have := pair_bound G h.cap ac ad neq
  omega

theorem inject_x (h : Setting G b) : Function.Injective (x (G := G) (b := b)) := by
  intro i j eq
  have cj := ne j
  have dj := (mem j).2.2
  rw [←eq] at cj dj
  exact Subtype.ext (Prod.ext eq (unique_mate h (ne i) cj (mem i).2.2 dj))

theorem inject_y (h : Setting G b) : Function.Injective (y (G := G) (b := b)) := by
  intro i j eq
  have cj := (ne j).symm
  have dj := (reverse G (x j) (y j)).trans (mem j).2.2
  rw [←eq] at cj dj
  exact Subtype.ext (Prod.ext (unique_mate h (ne i).symm cj
    ((reverse G _ _).trans (mem i).2.2) dj) eq)

end MathPapers.Combinatorics.BKWMixedPackPair
