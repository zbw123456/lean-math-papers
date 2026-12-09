import MathPapers.Combinatorics.BKWBipartitePart
import MathPapers.Combinatorics.BKWTheoremThree

/-! BKW Lemma 4.1. The bipartite part can be any subgraph with a supplied bipartition. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWDecomposition

open BKWCut BKWMachine BKWVariableLists BKWGreedyEdges BKWBipartitePart BKWReference
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def coloring (G : Multi n m) (L : Input m C) (w : Vector C m) :=
  (∀ e, w.get e ∈ L.get e) ∧ ∀ e f, touch G e f → w.get e = w.get f → e = f

theorem transfer (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (sep : separated G F s)
    (L : Input m C) (v : Vector (Option C) m) (ok : legal G L v) (w : Vector C m)
    (mem : ∀ e, w.get e ∈ (reduced G F L v).value.get e)
    (pr : proper (bipartite G F s) Finset.univ w.get) : coloring G L w := by
  have row (e) := (reduced_mem G F L v e (w.get e)).1 (mem e)
  have old (e) (he : F.get e = false) : v.get e = some (w.get e) := by simpa [he] using (row e).2
  have mixed (e f) (he : F.get e = true) (hf : F.get f = false) (adj : touch G e f)
      (eq : w.get e = w.get f) : e = f := by
    by_contra ne
    have fresh : w.get e ∉ blocked G F v e := by simpa [he] using (row e).2
    exact fresh (Finset.mem_biUnion.mpr ⟨f,(mem_neighbors ..).2 ⟨Ne.symm ne,hf,adj⟩,
      by simp [old f hf,eq]⟩)
  refine ⟨fun e => (row e).1,?_⟩
  intro e f adj eq
  cases he : F.get e <;> cases hf : F.get f
  · exact ok.2 e f (w.get f) adj (by rw [old e he,eq]) (old f hf)
  · exact (mixed f e hf he (touch_symm G adj) eq.symm).symm
  · exact mixed e f he hf adj eq
  · exact pr e (Finset.mem_univ _) f (Finset.mem_univ _) (bip_adj G F s sep he hf adj) eq

def certifiedLists (G : Multi n m) (F : Vector Bool m) (L : Input m C) (v : Vector (Option C) m) :
    Work (scanBound m (stepCap m (entryCount L)+1+1)) {K : Input m C // entryCount K ≤ entryCount L} :=
  let k := reduced G F L v
  ⟨⟨k.value,reduced_entries G F L v⟩,k.clock,k.bounded⟩

/-- Reuse the same Theorem 3 program and its clock, widening its bound to the original input size. -/
def bipSolve (B : Graph m) (l : ℕ) (K : {K : Input m C // entryCount K ≤ l}) :
    Work (10000*(m+l+1)^5) (Option (Vector C m)) :=
  ⟨BKWTheoremThree.solve B K.val,(BKWTheoremThree.execute B K.val).clock,
    (BKWTheoremThree.time_bound B K.val).trans (by have size := K.property; gcongr; omega)⟩

def paintAllH (G : Multi n m) (F : Vector Bool m) (L : Input m C) :=
  widen (paintH G F L (List.finRange m))
    (show _ ≤ (m+2)+m*(stepCap m (entryCount L)+1) by simp)

def decompose (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (L : Input m C) :
    Work (20000*(m+entryCount L+1)^5) (Option (Vector C m)) :=
  seq (pay (40*(m+1)) (bipartite G F s)) (fun B =>
    seq (paintAllH G F L) fun v =>
    seq (certifiedLists G F L v) (bipSolve B (entryCount L)))
  |> fun w => widen w (by unfold stepCap scanBound; ring_nf; omega)

theorem decompose_value (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (L : Input m C) :
    (decompose G F s L).value = BKWTheoremThree.solve (bipartite G F s)
      (reduced G F L (paintH G F L (List.finRange m)).value).value := rfl

attribute [local irreducible] BKWTheoremThree.solve decompose

theorem lemma_4_1 (G : Multi n m) (F : Vector Bool m) (s : Vector Bool n) (sep : separated G F s)
    (L : Input m C) (hl : ∀ e, localBound G F e ≤ (L.get e).toFinset.card) :
    ∃ w, (decompose G F s L).value = some w ∧ coloring G L w := by
  let v := (paintH G F L (List.finRange m)).value
  have ok : ready G F L (List.finRange m) v := paintH_correct G F L hl _
  obtain ⟨w,eq,mem,pr⟩ := BKWTheoremThree.theorem_3 (bipartite G F s) (reduced G F L v).value
    (remaining_demand G F s L v ok hl)
  exact ⟨w,(decompose_value G F s L).trans eq,transfer G F s sep L v ok.1 w mem pr⟩

/-- The paper allows G = F ∪ H with overlap. Edges in both are assigned to F. -/
theorem lemma_4_1_cover (G : Multi n m) (F H : Vector Bool m) (s : Vector Bool n)
    (sep : separated G F s) (cover : ∀ e, F.get e = true ∨ H.get e = true) (L : Input m C)
    (hl : ∀ e, max ((star G (G.first.get e)).card + (part G H true (G.second.get e)).card)
      ((part G H true (G.first.get e)).card + (star G (G.second.get e)).card) ≤ (L.get e).toFinset.card) :
    ∃ w, (decompose G F s L).value = some w ∧ coloring G L w := by
  have sub (v) : part G F false v ⊆ part G H true v := by
    intro e he
    obtain ⟨inc,off⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨inc,(cover e).resolve_left (by simp [off])⟩
  apply lemma_4_1 G F s sep L
  intro e
  apply le_trans _ (hl e)
  unfold localBound
  exact max_le_max (Nat.add_le_add_left (Finset.card_le_card (sub _)) _)
    (Nat.add_le_add_right (Finset.card_le_card (sub _)) _)

end MathPapers.Combinatorics.BKWDecomposition
