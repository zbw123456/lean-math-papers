import MathPapers.Combinatorics.BKWCrownBrooks

/-! A lower bound on every degree in a lexicographically minimal witness. -/
namespace MathPapers.Combinatorics.BKWCrownBrooksCritical
open Finset BKWCut BKWVertexGraph BKWForestBundles BKWShannon BKWCrownWitness
  BKWCrownEdge BKWCrownBrooks CGMNColorGap
variable {n m : ℕ} {strict : Bool}

theorem obstruction (G : Multi n m) (ok : Candidate strict G) :
    totalNumber G + 2 ≤ 2*maxDegree G :=
  ok.2.trans (positive_gap G (by have := ok.2; omega))

theorem local_bound (G : Multi n m) (ok : Critical strict G) (x : Fin n) :
    totalNumber G + 2 ≤ maxDegree G + (BKWCut.star G x).card := by
  have two := first_degree G ok.1 x (mem_univ _)
  obtain ⟨y,mem⟩ := card_pos.mp (show 0 < (nbr G univ x).card from by omega)
  obtain ⟨e,ends⟩ := (mem_filter.mp mem).2
  have le := obstruction G ok.1.1
  have hx := star_le G x
  have hy := star_le G y
  have edge := heavy G ok e
  rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at edge <;> omega

theorem minimum_three (G : Multi n m) (ok : Critical strict G) (x : Fin n) :
    3 ≤ (BKWCut.star G x).card := by
  have := local_bound G ok x
  have := CGMNBipartiteGap.degree_plus_one G (Fin.pos x)
  omega

theorem stronger (G : Multi n m) (ok : Critical strict G) (h : maxDegree G + 2 ≤ totalNumber G)
    (x : Fin n) : 4 ≤ (BKWCut.star G x).card := by
  have := local_bound G ok x
  omega

theorem minimum_iff : (∃ n, AtOrder strict n) ↔ ∃ n m, ∃ G : Multi n m,
    Critical strict G ∧ connected G univ ∧ BKWCoreSets.minTwo G univ ∧
    (¬ ∃ s, twoColor G univ s) ∧ Heavy G ∧
    (∀ x, totalNumber G + 2 ≤ maxDegree G + (BKWCut.star G x).card) ∧
    ∀ x, 3 ≤ (BKWCut.star G x).card := by
  constructor
  · intro h
    obtain ⟨n,m,G,ok,con,two,bp,high⟩ := critical_iff.mp h
    exact ⟨n,m,G,ok,con,two,bp,high,local_bound G ok,minimum_three G ok⟩
  · rintro ⟨n,m,G,ok,_⟩
    exact ⟨n,m,G,ok.1.1⟩

example : (BKWCut.star BKWCrownCoreExamples.pair 0).card = 2 ∧
    (nbr BKWCrownCoreExamples.pair univ 0).card = 1 := by decide

end MathPapers.Combinatorics.BKWCrownBrooksCritical
