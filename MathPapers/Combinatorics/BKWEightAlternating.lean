import MathPapers.Combinatorics.BKWEightCycles
import MathPapers.Combinatorics.BKWEightEuler

/-! The two shores of an alternating cycle are not required to have
different degrees. The distinguished shore is specified independently. -/
namespace MathPapers.Combinatorics.BKWEightAlternating
open Finset BKWCut BKWVertexGraph BKWSevenCycles BKWEightConfigurations BKWEightCycles
variable {n m : ℕ}

def cut (G : Multi n m) (U : Nodes n) : Finset (Fin m) :=
  univ.filter fun e => (G.first.get e∈U ↔ G.second.get e∉U)

def twoAlternating (G : Multi n m) (C : Finset (Fin m)) :=
  exactCycle G C ∧ ∃ U : Nodes n, (∀ x∈U, deg G x=2) ∧ C ⊆ cut G U

theorem crossing_adj {G : Multi n m} {C U} (sub : C ⊆ cut G U) {x y} (adj : (graph G C).Adj x y) :
    x∈U ↔ y∉U := by
  obtain ⟨e,he,eq⟩ := mem_image.mp ((SimpleGraph.fromEdgeSet_adj _).mp adj).1
  have cross := (mem_filter.mp (sub he)).2
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cross
  · tauto

theorem parity {G : Multi n m} {C U} (sub : C ⊆ cut G U) {x y} (p : (graph G C).Walk x y) :
    p.length%2=0 ↔ (x∈U ↔ y∈U) := by
  induction p with
  | nil => simp
  | @cons a b c adj p ih =>
    have cross := crossing_adj sub adj
    simp only [SimpleGraph.Walk.length_cons]
    by_cases ha : a∈U <;> by_cases hb : b∈U <;> by_cases hc : c∈U <;> simp_all <;> omega

theorem ordinary_cycle {G : Multi n m} {C} (h : twoAlternating G C) :
    ∃ (U : Nodes n) (x : Fin n) (p : (graph G C).Walk x x), p.IsCycle ∧ Even p.length ∧
      p.edges.toFinset=C.image (key G) ∧ (∀ u∈U, deg G u=2) ∧
      ∀ a b, (graph G C).Adj a b → (a∈U ↔ b∉U) := by
  obtain ⟨⟨x,p,cy,support⟩,U,low,sub⟩ := h
  exact ⟨U,x,p,cy,Nat.even_iff.mpr ((parity sub p).mpr Iff.rfl),support,low,fun _ _ => crossing_adj sub⟩

def findCycle (G : Multi n m) (U : Nodes n) : Option (Finset (Fin m)) :=
  let A := cut G U
  if test G A then some (shrink G (List.finRange m) A) else none

theorem find_sound {G : Multi n m} {U C} (low : ∀ x∈U, deg G x=2) (h : findCycle G U=some C) :
    twoAlternating G C := by
  simp only [findCycle] at h
  split at h
  next ok =>
    cases h
    obtain ⟨sub,keep,mini⟩ := shrink_spec G (List.finRange m) (cut G U)
    exact ⟨exact_of_minimal (keep ((test_spec ..).mp ok)) (fun e => mini e (List.mem_finRange e)),U,low,sub⟩
  next => contradiction

theorem find_complete (G : Multi n m) (U : Nodes n) :
    (findCycle G U).isSome=true ↔ cyclic G (cut G U) := by
  simp only [findCycle]
  by_cases h : test G (cut G U)=true <;> simp [h,←test_spec]

theorem complete_without_light {G : Multi n m} (hv : heavy G) {C} (h : twoAlternating G C) :
    (findCycle G (BKWEightEuler.twos G)).isSome=true := by
  apply (find_complete ..).mpr
  obtain ⟨⟨x,p,cy,_⟩,U,low,sub⟩ := h
  apply cyclic_mono G (A := C) _ ⟨x,p,cy⟩
  intro e he
  have pair := heavy_adj hv (pair_adj G e)
  have cutEdge := (mem_filter.mp (sub he)).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp only [BKWEightEuler.twos,mem_filter,mem_univ,true_and]
  by_cases a : G.first.get e∈U
  · have := low _ a; omega
  · have b : G.second.get e∈U := by tauto
    have := low _ b; omega

end MathPapers.Combinatorics.BKWEightAlternating
