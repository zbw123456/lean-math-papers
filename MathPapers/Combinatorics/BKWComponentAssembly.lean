import MathPapers.Combinatorics.BKWCubicEight

/-! Assemble independent total colourings on the induced endpoint tables of
the connected components. Isolates require one nonempty vertex list. -/
namespace MathPapers.Combinatorics.BKWComponentAssembly
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint BKWSectionSevenQuestions
open BKWRectangleComponents BKWNineRestriction BKWCoreInduced BKWCoreSets
variable {n m : ℕ}

def rootVertex (G : Multi n m) : Item n m → Fin n := Sum.elim id G.first.get

def group (G : Multi n m) (i : Item n m) := component G univ (rootVertex G i)

theorem incident_group (G : Multi n m) (x e) (h : incident G x e) :
    component G univ x = component G univ (G.first.get e) := by
  rcases h with rfl|rfl
  · rfl
  · exact (component_edges G e).symm

theorem same_group (G : Multi n m) (i j) (c : conflict G i j) : group G i = group G j := by
  rcases i with x|e <;> rcases j with y|f
  · have spec := component_spec G univ (mem_univ x)
    exact (component_eq_of_mem G (mem_univ x) (spec.2.2 x spec.1 y (mem_univ _) c)).symm
  · exact incident_group G x f c
  · exact (incident_group G y e c).symm
  · rcases c.2 with first|second
    · exact incident_group G _ f first
    · exact (component_edges G e).trans (incident_group G _ f second)

theorem active_group (G : Multi n m) (i) : i∈active G (group G i) := by
  cases i with
  | inl x => exact (vertex_active ..).mpr (component_spec G univ (mem_univ x)).1
  | inr e =>
    apply (edge_active ..).mpr
    change G.first.get e ∈ component G univ (G.first.get e) ∧ G.second.get e ∈ component G univ (G.first.get e)
    exact ⟨(component_spec G univ (mem_univ _)).1,(component_edges G e).symm ▸ (component_spec G univ (mem_univ _)).1⟩

theorem assemble (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ)
    (paint : ∀ S : Nodes n, (∃ x, component G univ x = S) →
      ∃ w, totalLegal (induced G S) (takeInput S V) (takeInput (rows G S) E) w) :
    ∃ w, totalLegal G V E w := by
  classical
  let localTable (S : Nodes n) := if h : ∃ x, component G univ x=S then
    seed G S (paint S h).choose.1 (paint S h).choose.2 else table (fun _ => none)
  have ok (i) : valid G (lists V E) (active G (group G i)) (localTable (group G i)) := by
    have h : ∃ x, component G univ x = group G i := ⟨rootVertex G i,rfl⟩
    simpa [localTable,h] using seed_valid G (group G i) V E _ _ (paint _ h).choose_spec
  let all := table (fun i => entry (localTable (group G i)) i)
  have good : valid G (lists V E) univ all := by
    constructor
    · intro i _
      obtain ⟨c,mem,get⟩ := (ok i).1 i (active_group G i)
      exact ⟨c,mem,(lookup _ _).trans get⟩
    · intro i _ j _ rel
      have eq := same_group G i j rel
      have ij : j∈active G (group G i) := eq ▸ active_group G j
      have abst := (ok i).2 i (active_group G i) j ij rel
      simpa only [all,lookup,←eq] using abst
  obtain ⟨a,b,_,_,legal⟩ := BKWTheoremSeven.total_result G V E all (by simpa [BKWTheoremSeven.start] using good)
  exact ⟨(a,b),legal⟩

theorem mixed (G : Multi n m) (v e : ℕ)
    (each : ∀ x, mixedChoosable (induced G (component G univ x)) v e) : mixedChoosable G v e := by
  intro V E hv he
  apply assemble G V E
  rintro S ⟨x,rfl⟩
  apply each x (takeInput _ V) (takeInput _ E)
  · intro j; simpa using hv (embed _ j)
  · intro j; simpa using he (embed _ j)

end MathPapers.Combinatorics.BKWComponentAssembly
