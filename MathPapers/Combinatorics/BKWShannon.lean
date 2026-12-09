import MathPapers.Combinatorics.BKWDecomposition

/-! BKW Theorem 4, with floors in the local and uniform list bounds (printed page 190). -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWShannon

open BKWCut BKWVariableLists BKWGreedyEdges BKWDecomposition BKWMachine
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def edgeBound (G : Multi n m) (e : Fin m) :=
  let a := (star G (G.first.get e)).card
  let b := (star G (G.second.get e)).card
  max a b + min a b / 2

def maxDegree (G : Multi n m) := Finset.univ.sup fun v => (star G v).card

theorem half_internal (G : Multi n m) (s : Vector Bool n) (h : balanced G s) (v) :
    (part G (mask G s) false v).card ≤ (star G v).card / 2 := by
  have := degree_split G (mask G s) v
  have := h v
  omega

theorem local_bound_le (G : Multi n m) (s : Vector Bool n) (h : balanced G s) (e) :
    localBound G (mask G s) e ≤ edgeBound G e := by
  have := half_internal G s h (G.first.get e)
  have := half_internal G s h (G.second.get e)
  simp only [localBound,edgeBound]
  omega

def execute (G : Multi n m) (L : Input m C) :=
  seq (greedyCut G) fun s => seq (pay (8*(m+1)) (mask G s)) fun F => decompose G F s L

def solve (G : Multi n m) (L : Input m C) := (execute G L).value

theorem solve_value (G : Multi n m) (L : Input m C) :
    solve G L = (decompose G (mask G (greedyCut G).value) (greedyCut G).value L).value := rfl

attribute [local irreducible] solve decompose

theorem theorem_4 (G : Multi n m) (L : Input m C)
    (hl : ∀ e, edgeBound G e ≤ (L.get e).toFinset.card) :
    ∃ w, solve G L = some w ∧ coloring G L w := by
  let s := (greedyCut G).value
  have sep : BKWBipartitePart.separated G (mask G s) s := by
    intro e he
    simpa [crosses] using he
  rw [solve_value]
  exact lemma_4_1 G (mask G s) s sep L fun e => (local_bound_le G s (greedyCut_correct G) e).trans (hl e)

theorem shannon_list_bound (G : Multi n m) (L : Input m C)
    (hl : ∀ e, 3 * maxDegree G / 2 ≤ (L.get e).toFinset.card) :
    ∃ w, solve G L = some w ∧ coloring G L w := by
  apply theorem_4 G L
  intro e
  have d (v) : (star G v).card ≤ maxDegree G := Finset.le_sup (f := fun i => (star G i).card) (Finset.mem_univ v)
  have := d (G.first.get e)
  have := d (G.second.get e)
  apply le_trans _ (hl e)
  simp only [edgeBound]
  omega

theorem time_bound (G : Multi n m) (L : Input m C) :
    (execute G L).clock () ≤ 21000*(n+m+entryCount L+1)^5 := by
  apply (execute G L).bounded.trans
  unfold flipCap
  ring_nf
  omega

end MathPapers.Combinatorics.BKWShannon
