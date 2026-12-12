import MathPapers.Combinatorics.BKWCrownEdgeFill

/-! Lexicographic minimality and a local degree condition for a possible gap-two witness. -/
namespace MathPapers.Combinatorics.BKWCrownEdge
open Finset BKWCut BKWNineRestriction BKWVertexGraph BKWSevenChoice BKWCrownEdgeRows
  BKWCrownEdgeFill BKWCrownWitness BKWCrownSplitFirst BKWCrownNumbers
  BKWCrownNumbersPalette CGMNColorGap BKWCoreSets
variable {n m : ℕ} {strict : Bool}

def Critical (strict : Bool) (G : Multi n m) := First strict G ∧
  ∀ l, ∀ H : Multi n l, Candidate strict H → m ≤ l

theorem critical_exists (h : ∃ n, AtOrder strict n) : ∃ n m, ∃ G : Multi n m, Critical strict G := by
  obtain ⟨n,m,G,ok⟩ := first_exists h
  let S := {l | ∃ H : Multi n l, Candidate strict H}
  have best : sInf S ∈ S := Nat.sInf_mem ⟨m,G,ok.1⟩
  obtain ⟨H,bad⟩ := best
  exact ⟨_,_,H,⟨bad,ok.2⟩,fun l J hj => Nat.sInf_le (show l ∈ S from ⟨J,hj⟩)⟩

theorem row_gap (G : Multi n m) (ok : Critical strict G) (e : Fin m) :
    totalListNumber (without G e) ≤ totalNumber (without G e) + 1 := by
  have proper : univ.erase e ≠ (univ : Nodes m) := by
    intro eq
    exact not_mem_erase e univ (by rw [eq]; exact mem_univ _)
  by_contra! h
  exact not_le_of_gt (size_lt _ proper) (ok.2 _ (without G e)
    ⟨fun hs => select_simple G _ (ok.1.1.1 hs),by omega⟩)

theorem row_lists (G : Multi n m) (ok : Critical strict G) (e : Fin m) :
    totalChoosable (without G e) (totalNumber G + 1) := by
  have le : totalNumber (without G e) ≤ totalNumber G :=
    (ordinary_min _).2 (select_ordinary G _ (ordinary_min G).1)
  exact lists_mono _ (list_min _).1 ((row_gap G ok e).trans (Nat.add_le_add_right le 1))

theorem endpoint (G : Multi n m) (ok : Critical strict G) (e : Fin m) {x}
    (hit : incident G x e) (low : (BKWCut.star G (G.first.get e)).card +
      (BKWCut.star G (G.second.get e)).card ≤ totalNumber G + 1) :
    totalNumber G + 1 ≤ 2*(BKWCut.star G x).card := by
  by_contra! small
  have le : totalListNumber G ≤ totalNumber G + 1 :=
    (list_min G).2 (light G hit small low (row_lists G ok e))
  have := ok.1.1.2
  omega

def Heavy (G : Multi n m) := ∀ e,
  totalNumber G + 2 ≤ (BKWCut.star G (G.first.get e)).card + (BKWCut.star G (G.second.get e)).card ∨
    (2*(BKWCut.star G (G.first.get e)).card = totalNumber G + 1 ∧
     2*(BKWCut.star G (G.second.get e)).card = totalNumber G + 1)

theorem heavy (G : Multi n m) (ok : Critical strict G) : Heavy G := by
  intro e
  apply or_iff_not_imp_left.mpr
  intro h
  have a := endpoint G ok e (x := G.first.get e) (Or.inl rfl) (by omega)
  have b := endpoint G ok e (x := G.second.get e) (Or.inr rfl) (by omega)
  omega

theorem critical_iff : (∃ n, AtOrder strict n) ↔ ∃ n m, ∃ G : Multi n m,
    Critical strict G ∧ connected G univ ∧ minTwo G univ ∧ (¬ ∃ s, twoColor G univ s) ∧ Heavy G := by
  constructor
  · intro h
    obtain ⟨n,m,G,ok⟩ := critical_exists h
    exact ⟨n,m,G,ok,first_connected G ok.1,first_degree G ok.1,
      BKWCrownWitnessCore.nonbipartite G ok.1.1.2,heavy G ok⟩
  · rintro ⟨n,m,G,ok,_⟩
    exact ⟨n,m,G,ok.1.1⟩

end MathPapers.Combinatorics.BKWCrownEdge
