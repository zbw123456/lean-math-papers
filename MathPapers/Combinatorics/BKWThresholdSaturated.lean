import MathPapers.Combinatorics.BKWThresholdOrder

/-! Uniform D-edge lists force every D-valent vertex to see exactly the same palette. -/
namespace MathPapers.Combinatorics.BKWThresholdSaturated
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWTotalColoring MZNCompleteBipartite BKWDecomposition BKWThresholdFixed
  ERTCoreLists BKWThresholdDrop BKWSectionSevenQuestions
variable {n m D : ℕ}

def common (m D : ℕ) : Input m ℕ := Vector.replicate m (List.range D)

theorem width (r D : ℕ) (x : Fin r) : ((common r D).get x).toFinset.card = D := by
  simp [common,Vector.get,List.toFinset_card_of_nodup List.nodup_range]

theorem saturated (G : Multi n m) (w : Vector ℕ m) (ok : coloring G (common m D) w)
    (x) (full : (star G x).card = D) : used G w x = range D := by
  apply eq_of_subset_of_card_le
  · intro c hc
    obtain ⟨e,_,rfl⟩ := mem_image.mp hc
    simpa [common,Vector.get] using ok.1 e
  · unfold used
    rw [card_range,card_image_of_injOn (BKWSevenChoice.star_injection G ok x),full]

theorem replace (G : Multi n m) (reg : ∀ x, (star G x).card = D) (V : Input n ℕ)
    (v : Vector ℕ n) (w z : Vector ℕ m) (old : totalLegal G V (common m D) (v,w))
    (ok : coloring G (common m D) z) : totalLegal G V (common m D) (v,z) := by
  have avoid (x) : v.get x ∉ used G z x := by
    rw [saturated G z ok x (reg x),←saturated G w old.2.1 x (reg x)]
    intro bad
    obtain ⟨e,he,eq⟩ := mem_image.mp bad
    rcases (mem_filter.mp he).2 with rfl|rfl
    · exact (old.2.2 e).1 eq
    · exact (old.2.2 e).2 eq
  refine ⟨old.1,ok,fun e => ⟨?_,?_⟩⟩
  · exact fun eq => avoid _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,eq⟩)
  · exact fun eq => avoid _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩,eq⟩)

theorem demand (G : Multi n m) (reg : ∀ x, (star G x).card = D) (q : ℕ)
    (ok : mixedChoosable G q D) : Demand G (fun _ => q) := by
  obtain ⟨⟨_,z⟩,h⟩ := ok (common n q) (common m D)
    (fun x => (width n q x).ge) (fun e => (width m D e).ge)
  apply necessary G _ (common m D) z h.2.1
  intro V wide
  obtain ⟨⟨v,w⟩,good⟩ := ok V (common m D) wide (fun e => (width m D e).ge)
  exact ⟨v,replace G reg V v w z good h.2.1⟩

theorem iff_two (G : Multi n m) (reg : ∀ x, (star G x).card = D) :
    mixedChoosable G (D+2) D ↔ twoOn G univ := by
  constructor
  · intro h
    exact (BKWThresholdRegular.regular G reg D).mp
      ((iff_universal G _ D).mpr (demand G reg _ h))
  · intro h
    have cap : maxDegree G ≤ D := Finset.sup_le fun x _ => (reg x).le
    have ok := (iff_universal G _ D).mp ((BKWThresholdRegular.regular G reg D).mpr h)
    exact BKWCoreReduction.monotone_lists G
      (BKWThresholdRegular.mixed G (ERTTotal.bipartite G h) (D+2) ok) le_rfl cap

theorem three_three (b : ℕ) : mixedChoosable BKWThresholdSharp.H 5 b ↔ 4 ≤ b := by
  constructor
  · intro h
    by_contra! low
    exact BKWThresholdOrder.not_two ((iff_two _ (D := 3) (by decide)).mp
      (BKWCoreReduction.monotone_lists _ h le_rfl (by omega)))
  · intro h
    exact BKWCoreReduction.monotone_lists _ BKWThreeThree.conjecture_C_three_three le_rfl h

end MathPapers.Combinatorics.BKWThresholdSaturated
