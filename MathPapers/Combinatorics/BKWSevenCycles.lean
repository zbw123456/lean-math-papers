import MathPapers.Combinatorics.BKWSevenCorollaries
import Mathlib.Combinatorics.SimpleGraph.Path

/-! A paper-facing interface using ordinary simple cycles. For a nonzero binary
cycle, deleting one of its rows cannot disconnect its ends: the potential of
one component would pair to one with a cycle. Thus the original support
contains a simple cycle with no more edges than that support. -/
noncomputable section
namespace MathPapers.Combinatorics.BKWSevenCycles
open Finset Matrix BKWCut BKWSevenIncidence BKWSevenGirth BKWSevenSurface BKWSevenCorollaries
variable {n m : ℕ}

def key (G : Multi n m) (e : Fin m) : Sym2 (Fin n) := s(G.first.get e,G.second.get e)
def graph (G : Multi n m) (A : Finset (Fin m)) := SimpleGraph.fromEdgeSet (A.image (key G) : Set (Sym2 (Fin n)))

theorem row_adj (G : Multi n m) {A : Finset (Fin m)} {e} (he : e ∈ A) :
    (graph G A).Adj (G.first.get e) (G.second.get e) :=
  (SimpleGraph.fromEdgeSet_adj _).mpr ⟨mem_image.mpr ⟨e,he,rfl⟩,G.distinct e⟩

theorem gradient_sum (G : Multi n m) (B : Finset (Fin m)) (cycle : (inc G.first.get G.second.get).mulVec (flag B)=0)
    (z : Fin n → K) : ∑ e ∈ B, (z (G.first.get e)-z (G.second.get e))=0 := by
  have eq := Matrix.dotProduct_mulVec z (inc G.first.get G.second.get) (flag B)
  rw [cycle,dotProduct_zero,←Matrix.mulVec_transpose,←Matrix.mulVecLin_apply,trans_gradient] at eq
  simpa [dotProduct,flag,grad,mul_ite] using eq.symm

theorem support_cycle (G : Multi n m) (simpleRows : Function.Injective (key G)) (B : Finset (Fin m)) (ne : B.Nonempty)
    (cycle : (inc G.first.get G.second.get).mulVec (flag B)=0) :
    ∃ (x : Fin n) (w : (graph G B).Walk x x), w.IsCycle ∧ w.length≤B.card := by
  classical
  obtain ⟨e,he⟩ := ne
  let H := graph G B \ SimpleGraph.fromEdgeSet {key G e}
  let x := G.first.get e
  let y := G.second.get e
  have path : H.Reachable x y := by
    by_contra no
    let z (v) : K := if H.Reachable x v then 1 else 0
    have zero := gradient_sum G B cycle z
    have unit : z x-z y=1 := by simp [z,SimpleGraph.Reachable.refl,no]
    have rest : ∑ f ∈ B.erase e, (z (G.first.get f)-z (G.second.get f))=0 := by
      apply sum_eq_zero
      intro f hf
      obtain ⟨hne,hf⟩ := mem_erase.mp hf
      have adj : H.Adj (G.first.get f) (G.second.get f) := by
        refine ⟨row_adj G hf,fun h => hne (simpleRows ?_)⟩
        exact ((SimpleGraph.fromEdgeSet_adj _).mp h).1
      have iff' : H.Reachable x (G.first.get f) ↔ H.Reachable x (G.second.get f) :=
        ⟨fun h => h.trans adj.reachable,fun h => h.trans adj.reachable.symm⟩
      simp [z,iff']
    rw [←add_sum_erase _ _ he,rest] at zero
    change z x-z y+0=0 at zero
    simp [unit] at zero
  obtain ⟨v,w,hw,_⟩ := (SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle (G := graph G B)).mp ⟨row_adj G he,path⟩
  have len := hw.isTrail.length_le_card_edgeFinset
  have subset : (graph G B).edgeFinset ⊆ B.image (key G) := by
    intro z hz
    have mem := SimpleGraph.mem_edgeFinset.mp hz
    rw [graph,SimpleGraph.edgeSet_fromEdgeSet] at mem
    exact mem.1
  exact ⟨v,w,hw,len.trans ((card_le_card subset).trans card_image_le)⟩

theorem girth_of_walks (G : Multi n m) (simpleRows : Function.Injective (key G)) {g}
    (walks : ∀ (x : Fin n) (w : (graph G univ).Walk x x), w.IsCycle → g≤w.length) : girthAtLeast G g := by
  intro B ne z
  obtain ⟨x,w,cy,le⟩ := support_cycle G simpleRows B ne z
  have sub : graph G B ≤ graph G univ := SimpleGraph.fromEdgeSet_mono (Finset.image_subset_image (subset_univ B))
  exact (show g≤w.length by simpa using walks x (w.mapLe sub) (cy.mapLe sub)).trans le

theorem corollary_7_1_walks {G : Multi n m} {χ} (d : Drawing G χ) (hχ : 0≤χ) (i : Row) (simpleRows : Function.Injective (key G))
    (gr : ∀ (x : Fin n) (w : (graph G univ).Walk x x), w.IsCycle → girth i≤w.length) :
    (edgeDegree i ≤ BKWShannon.maxDegree G → IsLeast {l | BKWSevenChoice.edgeChoosable G l} (BKWShannon.maxDegree G)) ∧
    (totalDegree i ≤ BKWShannon.maxDegree G → IsLeast {l | BKWSevenChoice.totalChoosable G l} (BKWShannon.maxDegree G+1)) :=
  corollary_7_1 d hχ i (girth_of_walks G simpleRows gr)

end MathPapers.Combinatorics.BKWSevenCycles
