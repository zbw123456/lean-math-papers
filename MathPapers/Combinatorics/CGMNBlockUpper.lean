import MathPapers.Combinatorics.CGMNLemmaEight

/-! Proposition 7 of arXiv:2611.37707v1. Each terminal belongs to exactly
one connector. The two ports of a connector lie in different blocks.
Colour the connectors first, then extend over the blocks in numeric order. -/
namespace MathPapers.Combinatorics.CGMNBlockUpper

open Finset CompleteTotalLists
variable {n t : ℕ}

abbrev Port (n t : ℕ) := Fin n × Fin t

/-- Lists of a block after deleting the connector colours and one previously
coloured terminal at the opposite end of each connector. -/
theorem colour_block (ht : 3 ≤ t)
    (L : Fin (t-1) → Finset ℕ) (M : Fin t → Finset ℕ) (N : Fin (t-1) → Fin t → Finset ℕ)
    (connector previous : Fin t → ℕ)
    (hl : ∀ i, t+2 ≤ (L i).card) (hm : ∀ j, t+2 ≤ (M j).card)
    (hn : ∀ i j, t+2 ≤ (N i j).card) :
    ∃ w : Coloring L M N,
      (∀ j, w.b j ≠ connector j ∧ w.b j ≠ previous j) ∧
      (∀ i j, w.e i j ≠ connector j) := by
  let terminals := fun j => ((M j).erase (connector j)).erase (previous j)
  let edges := fun i j => (N i j).erase (connector j)
  have terminals_large (j) : t ≤ (terminals j).card := by
    have first := Finset.pred_card_le_card_erase (s := M j) (a := connector j)
    have second := Finset.pred_card_le_card_erase (s := (M j).erase (connector j)) (a := previous j)
    have size := hm j
    dsimp [terminals]
    omega
  have edges_large (i j) : t+1 ≤ (edges i j).card := by
    have one := Finset.pred_card_le_card_erase (s := N i j) (a := connector j)
    have size := hn i j
    dsimp [edges]
    omega
  obtain ⟨v⟩ := CGMNLemmaEight.lemma_8 t ht L terminals edges hl terminals_large edges_large
  have terminal (j) := Finset.mem_erase.mp (v.bm j)
  have interior (i j) := Finset.mem_erase.mp (v.em i j)
  let w : Coloring L M N := { v with
    bm := fun j => (Finset.mem_erase.mp (terminal j).2).2
    em := fun i j => (interior i j).2 }
  exact ⟨w,fun j => ⟨(Finset.mem_erase.mp (terminal j).2).1,(terminal j).1⟩,
    fun i j => (interior i j).1⟩

/-- Choose one common colour for the two port names of each connector. -/
theorem colour_connectors (mate : Port n t → Port n t) (P : Port n t → Finset ℕ)
    (same : ∀ p, P (mate p) = P p) (has : ∀ p, (P p).Nonempty) :
    ∃ c : Port n t → ℕ, (∀ p, c p ∈ P p) ∧ (∀ p, c (mate p) = c p) := by
  let c := fun p => (P p).min' (has p)
  refine ⟨c,fun p => Finset.min'_mem _ _,fun p => ?_⟩
  simp [c,same]

/-- At each step earlier blocks keep their colours. On a connector leading
to a later block, the current block need only avoid the connector colour. -/
theorem join_blocks (mate : Port n t → Port n t) (inv : Function.Involutive mate)
    (apart : ∀ p, (mate p).1 ≠ p.1) (c : Port n t → ℕ)
    (L : Fin n → Fin (t-1) → Finset ℕ) (M : Fin n → Fin t → Finset ℕ)
    (N : Fin n → Fin (t-1) → Fin t → Finset ℕ)
    (step : ∀ x (previous : Fin t → ℕ), ∃ w : Coloring (L x) (M x) (N x),
      (∀ j, w.b j ≠ c (x,j) ∧ w.b j ≠ previous j) ∧ (∀ i j, w.e i j ≠ c (x,j))) :
    ∃ w : ∀ x, Coloring (L x) (M x) (N x),
      (∀ p : Port n t, (w p.1).b p.2 ≠ (w (mate p).1).b (mate p).2) ∧
      (∀ p : Port n t, (w p.1).b p.2 ≠ c p) ∧ (∀ x i j, (w x).e i j ≠ c (x,j)) := by
  classical
  let W := fun x => Coloring (L x) (M x) (N x)
  let previous (x : Fin n) (prior : ∀ k, k < x → W k) (j : Fin t) :=
    if h : (mate (x,j)).1 < x then (prior _ h).b (mate (x,j)).2 else c (x,j)
  let chooseBlock (x : Fin n) (prior : ∀ k, k < x → W k) :=
    (step x (previous x prior)).choose
  let wf : WellFounded ((· < ·) : Fin n → Fin n → Prop) := wellFounded_lt
  let w : ∀ x, W x := wf.fix chooseBlock
  have fixed (x) : w x = chooseBlock x (fun k _ => w k) := WellFounded.fix_eq ..
  have valid (x) :
      (∀ j, (w x).b j ≠ c (x,j) ∧ (w x).b j ≠ previous x (fun k _ => w k) j) ∧
      (∀ i j, (w x).e i j ≠ c (x,j)) := by
    let h := (step x (previous x (fun k _ => w k))).choose_spec
    change (∀ j, (chooseBlock x (fun k _ => w k)).b j ≠ c (x,j) ∧
        (chooseBlock x (fun k _ => w k)).b j ≠ previous x (fun k _ => w k) j) ∧
        (∀ i j, (chooseBlock x (fun k _ => w k)).e i j ≠ c (x,j)) at h
    simpa only [← fixed] using h
  have backward (p : Port n t) (earlier : (mate p).1 < p.1) :
      (w p.1).b p.2 ≠ (w (mate p).1).b (mate p).2 := by
    simpa only [previous,Prod.mk.eta,earlier,dif_pos] using ((valid p.1).1 p.2).2
  refine ⟨w,fun p => ?_,fun p => ((valid p.1).1 p.2).1,fun x => (valid x).2⟩
  rcases lt_or_gt_of_ne (apart p) with hl | hr
  · exact backward p hl
  · have h := backward (mate p) (by simpa only [inv p] using hr)
    let endpoint := fun q : Port n t => (w q.1).b q.2
    change endpoint (mate p) ≠ endpoint (mate (mate p)) at h
    rw [inv p] at h
    exact h.symm

/-- Proposition 7 on the port presentation of the replacement graph.
The four families of lists are independent; only the two names of the same
connector must read the same list. -/
theorem proposition_7 (ht : 3 ≤ t) (mate : Port n t → Port n t) (inv : Function.Involutive mate)
    (apart : ∀ p, (mate p).1 ≠ p.1)
    (L : Fin n → Fin (t-1) → Finset ℕ) (M : Fin n → Fin t → Finset ℕ)
    (N : Fin n → Fin (t-1) → Fin t → Finset ℕ) (P : Port n t → Finset ℕ)
    (same : ∀ p, P (mate p) = P p) (hl : ∀ x i, t+2 ≤ (L x i).card)
    (hm : ∀ x j, t+2 ≤ (M x j).card) (hn : ∀ x i j, t+2 ≤ (N x i j).card)
    (hp : ∀ p, t+2 ≤ (P p).card) :
    ∃ (c : Port n t → ℕ) (w : ∀ x, Coloring (L x) (M x) (N x)),
      (∀ p, c p ∈ P p) ∧ (∀ p, c (mate p) = c p) ∧
      (∀ p : Port n t, (w p.1).b p.2 ≠ (w (mate p).1).b (mate p).2) ∧
      (∀ p : Port n t, (w p.1).b p.2 ≠ c p) ∧ (∀ x i j, (w x).e i j ≠ c (x,j)) := by
  obtain ⟨c,mem,paired⟩ := colour_connectors mate P same (fun p =>
    Finset.card_pos.mp (by have := hp p; omega))
  obtain ⟨w,across,terminal,edge⟩ := join_blocks mate inv apart c L M N
    (fun x prev => colour_block ht (L x) (M x) (N x) (fun j => c (x,j)) prev
      (hl x) (hm x) (hn x))
  exact ⟨c,w,mem,paired,across,terminal,edge⟩

end MathPapers.Combinatorics.CGMNBlockUpper
