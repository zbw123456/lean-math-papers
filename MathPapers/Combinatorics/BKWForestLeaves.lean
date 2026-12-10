import MathPapers.Combinatorics.BKWSevenCycles
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A nonempty set in a finite forest contains a vertex with at most one
neighbour in the set. We use uniqueness of simple paths to extend a path
from its first vertex whenever that vertex has two available neighbours. -/
namespace MathPapers.Combinatorics.BKWForestLeaves

open Finset SimpleGraph BKWCut BKWVertexGraph
variable {n m : ℕ}

theorem extend_path {H : SimpleGraph (Fin n)} (acyclic : H.IsAcyclic) {a b : Fin n}
    (p : H.Walk a b) (hp : p.IsPath) {z : Fin n} (az : H.Adj a z) (other : z ≠ p.snd) :
    (SimpleGraph.Walk.cons az.symm p).IsPath := by
  apply (Walk.cons_isPath_iff ..).2 ⟨hp,?_⟩
  intro inside
  let q := p.takeUntil z inside
  have eq := acyclic.path_unique (⟨q,hp.takeUntil inside⟩ : H.Path a z) (Path.singleton az)
  have short : q = .cons az .nil := congrArg Subtype.val eq
  have same := p.getVert_takeUntil inside (n := 1) (by change 1 ≤ q.length; simp [short])
  apply other
  change z = p.getVert 1
  change q.getVert 1 = _ at same
  simpa only [short,Walk.getVert_cons_succ,Walk.getVert_zero] using same

theorem sparse {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (acyclic : H.IsAcyclic)
    (S : Nodes n) (nonempty : S.Nonempty) : ∃ a ∈ S, (S.filter (H.Adj a)).card ≤ 1 := by
  by_contra! large
  obtain ⟨b,hb⟩ := nonempty
  have grow (k : ℕ) : ∃ a ∈ S, ∃ p : H.Walk a b, p.IsPath ∧ p.length = k := by
    induction k with
    | zero => exact ⟨b,hb,.nil,Walk.IsPath.nil,rfl⟩
    | succ k ih =>
      obtain ⟨a,ha,p,hp,len⟩ := ih
      obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (large a ha)
      have next : ∃ z ∈ S.filter (H.Adj a), z ≠ p.snd := by
        by_cases eq : u = p.snd
        · exact ⟨v,hv,fun h => uv (eq.trans h.symm)⟩
        · exact ⟨u,hu,eq⟩
      obtain ⟨z,hz,other⟩ := next
      obtain ⟨zs,az⟩ := mem_filter.mp hz
      exact ⟨z,zs,.cons az.symm p,extend_path acyclic p hp az other,by simp [len]⟩
  obtain ⟨a,_,p,hp,len⟩ := grow n
  have cap := hp.length_lt
  simp [len] at cap

theorem row_adj_iff (G : Multi n m) (x y : Fin n) :
    (BKWSevenCycles.graph G univ).Adj x y ↔ linked G x y := by
  rw [BKWSevenCycles.graph,SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨he,_⟩
    obtain ⟨e,_,eq⟩ := mem_image.mp he
    exact ⟨e,Sym2.eq_iff.mp eq⟩
  · rintro ⟨e,h | h⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨mem_image.mpr ⟨e,mem_univ _,rfl⟩,G.distinct _⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨mem_image.mpr ⟨e,mem_univ _,Sym2.eq_swap⟩,(G.distinct _).symm⟩

abbrev IsForest (G : Multi n m) := (BKWSevenCycles.graph G univ).IsAcyclic

theorem exists_leaf (G : Multi n m) (forest : IsForest G) (S : Nodes n) (nonempty : S.Nonempty) :
    ∃ a ∈ S, (nbr G S a).card ≤ 1 := by
  classical
  obtain ⟨a,ha,h⟩ := sparse forest S nonempty
  have eq : S.filter ((BKWSevenCycles.graph G univ).Adj a) = nbr G S a := by
    ext z; simp [nbr,row_adj_iff]
  exact ⟨a,ha,eq ▸ h⟩

end MathPapers.Combinatorics.BKWForestLeaves
