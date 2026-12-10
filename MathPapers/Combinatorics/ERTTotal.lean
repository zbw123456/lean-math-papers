import MathPapers.Combinatorics.ERTCoreLists
import MathPapers.Combinatorics.BKWShorePrecolor

/-! Local BKW budgets on a multigraph with two-choosable simple support. -/
namespace MathPapers.Combinatorics.ERTTotal

open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWTotalColoring
open BKWSectionSeven MZNCompleteBipartite ERTCoreLists BKWCoreSets

variable {n m : ℕ}

theorem bipartite (G : Multi n m) (choose : twoOn G univ) : ∃ s, twoColor G univ s := by
  obtain ⟨c,mem,proper⟩ := choose (fun _ => range 2) (by simp)
  refine ⟨fun v => decide (c v = 0),?_⟩
  intro u hu v hv edge eq
  have a := mem_range.mp (mem u hu)
  have b := mem_range.mp (mem v hv)
  have h := proper u hu v hv edge
  simp at eq
  omega

theorem local_lists (G : Multi n m) (choose : twoOn G univ) (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, (star G x).card + 2 ≤ (V.get x).toFinset.card)
    (he : ∀ e, endpointMax G e ≤ (E.get e).toFinset.card) : ∃ w, totalLegal G V E w := by
  obtain ⟨w,_,edges⟩ := BKWShorePrecolor.local_edges G E (bipartite G choose) he
  let L (x : Fin n) := ((residual G V w).get x).toFinset
  have two (x : Fin n) : 2 ≤ (L x).card := by
    have := residual_count G V w x
    have := hv x
    dsimp [L]
    omega
  obtain ⟨c,mem,proper⟩ := choose L fun x _ => two x
  let v := Vector.ofFn c
  have valid : vertexLegal G (residual G V w) v := by
    constructor
    · intro x
      have := List.mem_toFinset.mp (mem x (mem_univ _))
      simpa [v,Vector.get] using this
    · intro x y h
      simpa [v,Vector.get] using proper x (mem_univ _) y (mem_univ _) h
  exact ⟨(v,w),extend_edges G V E v w edges valid⟩

theorem core_budget (G : Multi n m) (choose : twoOn G (core G)) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G + 2) (maxDegree G) := by
  intro V E hv he
  apply local_lists G ((core_iff G).mp choose) V E
  · intro x
    exact (Nat.add_le_add_right (degree_le_max G x) 2).trans (hv x)
  · intro e
    exact (max_le (degree_le_max G _) (degree_le_max G _)).trans (he e)

theorem theta_core (G : Multi n m) {I : Type*} (len : I → ℕ) (even : ∀ i, (len i+1)%2=0)
    (f : (core G) ↪ Σ i, ERTTheta.Point (len i))
    (edges : ∀ x y : (core G), linked G x y → ∃ i u v,
      f x = ⟨i,u⟩ ∧ f y = ⟨i,v⟩ ∧ (ERTTheta.theta (len i)).Adj u v) :
    BKWSectionSevenQuestions.mixedChoosable G (maxDegree G + 2) (maxDegree G) :=
  core_budget G (theta_components G _ len even f edges)

end MathPapers.Combinatorics.ERTTotal
