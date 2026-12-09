import MathPapers.Combinatorics.BKWNineRestriction
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Local list budgets for the two alternating configurations on pp. 201–202. -/
namespace MathPapers.Combinatorics.BKWNineBlocks
open Finset BKWCut BKWSevenState BKWSevenSurface BKWSevenCycles BKWEightCycles
open BKWEightConfigurations BKWEightAlternating BKWVertexGraph
variable {n m : ℕ}

def ends (G : Multi n m) (e : Fin m) (x w : Fin n) :=
  (x=G.first.get e ∧ w=G.second.get e) ∨ (x=G.second.get e ∧ w=G.first.get e)

def block (G : Multi n m) (A B : Finset (Fin m)) (U : Nodes n) (D : ℕ) :=
  B.Nonempty ∧ B⊆A ∧ ∀ e∈B, ∃ x w, ends G e x w ∧ x∈U ∧ w∉U ∧ degree G A x≤3 ∧
    degree G B x=degree G A x ∧ degree G B x+degree G A w≤D+degree G B w

theorem cycle_degree {G : Multi n m} (sg : simple G) {B} (cy : exactCycle G B) {e x} (he : e∈B)
    (inc : incident G x e) : degree G B x=2 := by
  classical
  obtain ⟨z,p,hp,same⟩ := cy
  have adj (x y) : p.toSubgraph.Adj x y ↔ s(x,y)∈B.image (key G) := by
    change s(x,y)∈p.toSubgraph.edgeSet ↔ _
    rw [p.mem_edges_toSubgraph,←same,List.mem_toFinset]
  let R := incidentRows G B x
  have eq : p.toSubgraph.neighborSet x = ↑(R.image (opposite G x)) := by
    ext y
    change p.toSubgraph.Adj x y ↔ y∈R.image (opposite G x)
    rw [adj]
    constructor
    · intro h
      obtain ⟨f,hf,eq⟩ := mem_image.mp h
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,Or.inl rfl⟩,by simp [opposite]⟩
      · exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,Or.inr rfl⟩,by simp [opposite,G.distinct]⟩
    · intro h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨f,(mem_filter.mp hf).1,?_⟩
      rcases (mem_filter.mp hf).2 with rfl|rfl <;> simp [key,opposite,G.distinct,Sym2.eq_swap]
  have atEdge : p.toSubgraph.Adj (G.first.get e) (G.second.get e) := (adj ..).mpr (mem_image.mpr ⟨e,he,rfl⟩)
  have visited : x∈p.support := by
    rcases inc with rfl|rfl
    · exact SimpleGraph.Walk.mem_support_of_adj_toSubgraph atEdge
    · exact SimpleGraph.Walk.mem_support_of_adj_toSubgraph atEdge.symm
  have two := hp.ncard_neighborSet_toSubgraph_eq_two visited
  rw [eq,Set.ncard_coe_Finset,card_image_of_injOn] at two
  · exact two
  · exact (sg x).mono (fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩)

theorem cycle_block {G : Multi n m} {B D} (sg : simple G) (cap : ∀ x, deg G x≤D)
    (hv : heavy G) (cy : twoAlternating G B) : block G univ B (BKWEightEuler.twos G) D := by
  obtain ⟨exactC,U,lo,cross⟩ := cy
  have ne : B.Nonempty := by
    obtain ⟨z,p,hp,eq⟩ := exactC
    by_contra no
    have empty := not_nonempty_iff_eq_empty.mp no
    have nil : p.edges=[] := by simpa [empty] using eq
    have len := p.length_edges; have three := hp.three_le_length; simp [nil] at len; omega
  refine ⟨ne,subset_univ _,fun e he => ?_⟩
  have side := (mem_filter.mp (cross he)).2
  have sum := heavy_adj hv (pair_adj G e)
  have localBound (x w) (a : ends G e x w) (inU : x∈U) : ∃ x w, ends G e x w ∧ x∈BKWEightEuler.twos G ∧
      w∉BKWEightEuler.twos G ∧ degree G univ x≤3 ∧ degree G B x=degree G univ x ∧
      degree G B x+degree G univ w≤D+degree G B w := by
    have two := lo x inU
    have ix : incident G x e := a.imp And.left And.left
    have iw : incident G w e := a.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    have bx := cycle_degree sg exactC he ix
    have bw := cycle_degree sg exactC he iw
    have high : deg G w≠2 := by rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    refine ⟨x,w,a,mem_filter.mpr ⟨mem_univ _,two⟩,fun h => high (mem_filter.mp h).2,?_,?_,?_⟩
    · change deg G x≤3; omega
    · change degree G B x=deg G x; omega
    · change degree G B x+deg G w≤D+degree G B w; have := cap w; omega
  by_cases a : G.first.get e∈U
  · exact localBound _ _ (Or.inl ⟨rfl,rfl⟩) a
  · exact localBound _ _ (Or.inr ⟨rfl,rfl⟩) (by tauto)

theorem exceptional_supply {du dw k D : ℕ} (big : 12≤D) (du3 : du≤3) (cap : dw≤D)
    (high : 3≤k ∨ (k=2 ∧ du+dw=14)) : du+dw≤D+k := by
  rcases high with h|⟨h,eq⟩ <;> omega

theorem alternator_block {G : Multi n m} (sg : simple G) {U D} (big : 12≤D)
    (cap : ∀ x, deg G x≤D) (ok : threeAlternator G U) : block G univ (rows G U) U D := by
  have dis := disjoint_shores ok.2.2.1
  obtain ⟨v,hv⟩ := ok.1
  have cnt := (mem_filter.mp (ok.2.1 hv)).2.1
  have pos : (incidentRows G (rows G U) v).Nonempty := card_pos.mp (by rw [all_low_rows hv]; exact lt_of_lt_of_le (by decide : 0<2) cnt)
  obtain ⟨i,hi⟩ := pos
  refine ⟨⟨i,(mem_filter.mp hi).1⟩,subset_univ _,fun e he => ?_⟩
  have select (x w) (a : ends G e x w) (xu : x∈U) (linked : linked G x w) : ∃ x w, ends G e x w ∧ x∈U ∧ w∉U ∧ degree G univ x≤3 ∧
      degree G (rows G U) x=degree G univ x ∧ degree G (rows G U) x+degree G univ w≤D+degree G (rows G U) w := by
    have ww := in_shore xu linked
    have out := fun h => disjoint_left.mp dis h ww
    have dx := (mem_filter.mp (ok.2.1 xu)).2.2
    have full := congrArg Finset.card (all_low_rows (G := G) xu)
    change degree G (rows G U) x=deg G x at full
    refine ⟨x,w,a,xu,out,dx,full,?_⟩
    rw [full,high_rows sg out]
    apply exceptional_supply big dx (cap w)
    rcases ok.2.2.2 w ww with h|⟨k,both⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,both x (mem_filter.mpr ⟨xu,swap G linked⟩)⟩
  rcases (mem_filter.mp he).2 with h|h
  · exact select _ _ (Or.inl ⟨rfl,rfl⟩) h (pair_adj G e)
  · exact select _ _ (Or.inr ⟨rfl,rfl⟩) h (swap G (pair_adj G e))

end MathPapers.Combinatorics.BKWNineBlocks
