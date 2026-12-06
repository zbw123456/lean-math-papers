import MathPapers.Combinatorics.GridSearch
import MathPapers.Combinatorics.RegularSubgraph
import MathPapers.Combinatorics.CycleTriangleTheorem
import MathPapers.Combinatorics.PlaneFourColorBridge

/-! Exhaustive algorithms for the three graph-search questions on manuscript pp. 21–22.
The runtime tests only use the input graph and lists. Existence theorems enter the
completeness proofs, and the planar edge-coloring guarantee retains its 4CT input. -/
open MathPapers.Combinatorics.AlonSearch MathPapers.Combinatorics.AlonGraph
open MathPapers.Combinatorics.CycleTriangleColoring
open MathPapers.Combinatorics.PlanarColorSigns MathPapers.Combinatorics.PlaneFourColorBridge
open MathPapers.Combinatorics.CubicEdgeColoring MathPapers.Combinatorics.AlonTarsi

namespace MathPapers.Combinatorics.AlonGraphSearch

def edgeSelection {m : ℕ} (x : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun e => x e

def regularTest {n m : ℕ} (G : LooplessMultigraph (Fin n) (Fin m))
    (p : ℕ) (x : Fin m → Bool) : Bool :=
  let S := edgeSelection x
  let U := S.biUnion G.ends
  decide (S.Nonempty ∧ U.Nonempty ∧ ∀ v ∈ U, degree G S v = p)

def findRegular {n m : ℕ} (G : LooplessMultigraph (Fin n) (Fin m)) (p : ℕ) :
    Option (Finset (Fin m)) :=
  (findWitness (fun _ => [false,true]) (regularTest G p)).map edgeSelection

theorem findRegular_correct {p n m : ℕ} (hp : p.Prime) (G : LooplessMultigraph (Fin n) (Fin m))
    (havg : 2 * (p : ℚ) - 2 < averageDegree G) (hmax : ∀ v, degree G Finset.univ v ≤ 2*p-1) :
    ∃ S, findRegular G p = some S ∧ IsRegularSubgraph G p (S.biUnion G.ends) S := by
  obtain ⟨U,S,hS,hU,hend,hd⟩ := theorem_6_1 hp G havg hmax
  subst U
  let x (e : Fin m) : Bool := decide (e ∈ S)
  have hsub : edgeSelection x = S := by ext; simp [edgeSelection,x]
  have ht : regularTest G p x = true := by
    unfold regularTest
    apply decide_eq_true
    rw [hsub]
    exact ⟨hS,hU,hd⟩
  have hmem (e : Fin m) : x e ∈ [false,true] := by cases x e <;> simp
  obtain ⟨y,hy⟩ := findWitness_complete _ (regularTest G p) hmem ht
  have good := (findWitness_sound _ (regularTest G p) hy).2
  simp only [regularTest, decide_eq_true_eq] at good
  exact ⟨edgeSelection y, by simp [findRegular,hy], good.1,good.2.1,rfl,good.2.2⟩

/-- Users can supply the decidable adjacency of their graph. Only the vertex numbers and
the lists are enumerated. A machine-readable coloring is returned. -/
def findColor {n : ℕ} {C : Type*} [DecidableEq C] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List C) : Option (Fin n → C) :=
  findWitness L (fun c => decide (∀ u v, G.Adj u v → c u ≠ c v))

theorem findColor_correct {n k : ℕ} {C : Type*} [DecidableEq C] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L : Fin n → List C) (hL : ∀ v, (L v).toFinset.card = k)
    (hc : FromLists G k) :
    ∃ c, findColor G L = some c ∧ (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  obtain ⟨x,hx,hproper⟩ := AlonCycleTriangle.arbitrary_lists hc (fun v => (L v).toFinset) hL
  let test (c : Fin n → C) := decide (∀ u v, G.Adj u v → c u ≠ c v)
  obtain ⟨c,hc⟩ := findWitness_complete L test (x := x) (fun i => List.mem_toFinset.mp (hx i))
    (decide_eq_true hproper)
  obtain ⟨hm,ht⟩ := findWitness_sound L test hc
  exact ⟨c,hc,hm,of_decide_eq_true ht⟩

theorem find_cycle_triangle_coloring {n : ℕ} (hn : 0 < n) {C : Type*} [DecidableEq C]
    (G : SimpleGraph (Fin (3*n))) [DecidableRel G.Adj]
    (T : Fin (3*n) ≃ Fin n × Fin 3)
    (hG : ∀ u v, G.Adj u v ↔ Erdos842.finCyclicSucc _ u = v ∨ Erdos842.finCyclicSucc _ v = u ∨
      (T u).1 = (T v).1 ∧ u ≠ v) (L : Fin (3*n) → List C) (hL : ∀ v, (L v).toFinset.card = 3) :
    ∃ c, findColor G L = some c ∧ (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v :=
  findColor_correct G L hL (AlonCycleTriangle.theorem_7_3 hn G (Equiv.refl _) T hG).2.1

theorem find_plane_edge_coloring {V F : Type} {m : ℕ} [Fintype V] [DecidableEq V] [Nonempty V]
    {star : V → Fin 3 → Fin m} (M : TreeCotree star F) (hinj : ∀ v, Function.Injective (star v))
    (hsphere : dartGenus (asDartMap M) = 0)
    (hconn : ∀ v, ((primalGraph M hinj).induce {w | w ≠ v}).Connected)
    (fourColor : FiniteHypermapFourColor) {C : Type*} [DecidableEq C]
    (L : Fin m → List C) (hL : ∀ e, (L e).toFinset.card = 3)
    [DecidableRel (underlying (lineOrientation star hinj)).Adj] :
    let G := underlying (lineOrientation star hinj)
    ∃ c, findColor G L = some c ∧ (∀ e, c e ∈ L e) ∧ ∀ u v, G.Adj u v → c u ≠ c v :=
  findColor_correct _ L hL (corollary_7_5_from_universal_4ct M hinj hsphere hconn fourColor).2.1

end MathPapers.Combinatorics.AlonGraphSearch
