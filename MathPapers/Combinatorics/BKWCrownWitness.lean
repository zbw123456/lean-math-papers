import MathPapers.Combinatorics.BKWCrownWitnessCore

/-! Equivalences only. No existence of a two-colour gap is asserted. -/
namespace MathPapers.Combinatorics.BKWCrownWitness
open Finset BKWCut BKWRectangleSubgraphs BKWVertexGraph BKWCoreTransfer BKWCoreSets
  BKWCoreInduced BKWCoreReduction BKWNineRestriction CGMNColorGap BKWCrownWitnessCore
variable {n m : ℕ} {strict : Bool}

def Candidate (strict : Bool) (G : Multi n m) :=
  (strict = true → simple G) ∧ totalNumber G + 2 ≤ totalListNumber G

def AtOrder (strict : Bool) (n : ℕ) := ∃ m, ∃ G : Multi n m, Candidate strict G

def First (strict : Bool) (G : Multi n m) :=
  Candidate strict G ∧ ∀ l, AtOrder strict l → n ≤ l

theorem first_exists (h : ∃ n, AtOrder strict n) :
    ∃ n m, ∃ G : Multi n m, First strict G := by
  let S := {n | AtOrder strict n}
  have best : AtOrder strict (sInf S) := Nat.sInf_mem (show S.Nonempty from h)
  obtain ⟨m,G,ok⟩ := best
  exact ⟨_,m,G,ok,fun _ hl => Nat.sInf_le (show _ ∈ S from hl)⟩

theorem to_core (G : Multi n m) (ok : Candidate strict G) : Candidate strict (graph G) :=
  ⟨fun hs => induced_simple G (core G) (ok.1 hs),survives G ok.2⟩

theorem first_degree (G : Multi n m) (first : First strict G) : minTwo G univ := by
  by_contra low
  exact not_le_of_gt (smaller G low) (first.2 _ ⟨_,_,to_core G first.1⟩)

theorem first_induced (G : Multi n m) (first : First strict G) (S : Nodes n)
    (lt : size S < n) :
    totalListNumber (induced G S) ≤ totalNumber (induced G S) + 1 := by
  by_contra! h
  exact not_le_of_gt lt (first.2 _ ⟨_,induced G S,fun hs => induced_simple G S (first.1.1 hs),by omega⟩)

theorem edge_floor (G : Multi n m) (ok : Candidate strict G) :
    totalNumber G ≤ edgeListNumber G := by
  have := list_total_le G
  have := ok.2
  omega

def Reduced (strict : Bool) := ∃ n m, ∃ G : Multi n m, First strict G ∧
  minTwo G univ ∧ (¬ ∃ s, twoColor G univ s) ∧ totalNumber G ≤ edgeListNumber G ∧
  ∀ S : Nodes n, size S < n → totalListNumber (induced G S) ≤ totalNumber (induced G S) + 1

theorem reduction : (∃ n, AtOrder strict n) ↔ Reduced strict := by
  constructor
  · intro h
    obtain ⟨n,m,G,ok⟩ := first_exists h
    exact ⟨n,m,G,ok,first_degree G ok,nonbipartite G ok.1.2,edge_floor G ok.1,first_induced G ok⟩
  · rintro ⟨n,m,G,ok,_⟩
    exact ⟨n,m,G,ok.1⟩

theorem simple_iff : (∃ (n m : ℕ) (G : Multi n m), simple G ∧ totalNumber G + 2 ≤ totalListNumber G) ↔ Reduced true := by
  rw [← reduction]
  simp [AtOrder,Candidate,simple]

theorem multi_iff : (∃ (n m : ℕ) (G : Multi n m), totalNumber G + 2 ≤ totalListNumber G) ↔ Reduced false := by
  rw [← reduction]
  simp [AtOrder,Candidate]

end MathPapers.Combinatorics.BKWCrownWitness
