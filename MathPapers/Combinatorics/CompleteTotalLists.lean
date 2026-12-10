import MathPapers.Combinatorics.MZNCompleteBipartite

/-! Indexed lists and total colourings on a complete bipartite graph. -/
namespace MathPapers.Combinatorics.CompleteTotalLists

open BKWCompleteBipartite BKWVariableLists BKWTotalColoring BKWCut
variable {a t : ℕ}

structure Coloring (L : Fin a → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin a → Fin t → Finset ℕ) where
  l : Fin a → ℕ
  b : Fin t → ℕ
  e : Fin a → Fin t → ℕ
  lm : ∀ i, l i ∈ L i
  bm : ∀ j, b j ∈ M j
  em : ∀ i j, e i j ∈ N i j
  across : ∀ i j, l i ≠ b j
  atLeft : ∀ i j, e i j ≠ l i
  atRight : ∀ i j, e i j ≠ b j
  inRow : ∀ i, Function.Injective (e i)
  inColumn : ∀ j, Function.Injective (fun i => e i j)

theorem to_totalLegal (V : Input (a+t) ℕ) (E : Input (a*t) ℕ)
    (w : Coloring (fun i => (V.get (left t i)).toFinset) (fun j => (V.get (right a j)).toFinset)
      (fun i j => (E.get (edge i j)).toFinset)) :
    ∃ z, totalLegal (graph a t) V E z := by
  let G := graph a t
  let v := Vector.ofFn (Fin.addCases (motive := fun _ => ℕ) w.l w.b)
  let e := Vector.ofFn (fun k : Fin (a*t) => w.e (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  have vl (i) : v.get (left t i) = w.l i := by simp [v,left,BKWRegularize.row_get]
  have vb (j) : v.get (right a j) = w.b j := by simp [v,right,BKWRegularize.row_get]
  have ve (i j) : e.get (edge i j) = w.e i j := by
    simp only [e,edge,BKWRegularize.row_get,Equiv.symm_apply_apply]
  have ends (k) : v.get (G.first.get k) ≠ v.get (G.second.get k) ∧
      e.get k ≠ v.get (G.first.get k) ∧ e.get k ≠ v.get (G.second.get k) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    change v.get (G.first.get (edge i j)) ≠ v.get (G.second.get (edge i j)) ∧
      e.get (edge i j) ≠ v.get (G.first.get (edge i j)) ∧ e.get (edge i j) ≠ v.get (G.second.get (edge i j))
    simpa only [G,first_edge,second_edge,vl,vb,ve] using
      (show w.l i ≠ w.b j ∧ w.e i j ≠ w.l i ∧ w.e i j ≠ w.b j from ⟨w.across i j,w.atLeft i j,w.atRight i j⟩)
  refine ⟨(v,e),⟨?_,?_⟩,⟨?_,?_⟩,fun k => (ends k).2⟩
  · exact Fin.addCases (fun i => vl i ▸ List.mem_toFinset.mp (w.lm i))
      (fun j => vb j ▸ List.mem_toFinset.mp (w.bm j))
  · rintro x y ⟨k,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (ends k).1
    · exact (ends k).1.symm
  · intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    exact ve i j ▸ List.mem_toFinset.mp (w.em i j)
  · intro k s adj same
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨i',j'⟩,rfl⟩ := finProdFinEquiv.surjective s
    change touch (graph a t) (edge i j) (edge i' j') at adj
    change e.get (edge i j) = e.get (edge i' j') at same
    rw [ve,ve] at same
    simp only [touch,incident,first_edge,second_edge,left_inj,right_inj,shores_distinct,
      Ne.symm (shores_distinct _ _),false_or,or_false] at adj
    rcases adj with h | h
    · subst i'; obtain rfl := w.inRow i same; rfl
    · subst j'; obtain rfl := w.inColumn j same; rfl

/-- Fill an added row using a fixed palette, preserving every old row verbatim. -/
def pad {r : ℕ} (f : Fin a → Finset ℕ) (extra : Finset ℕ) (i : Fin r) : Finset ℕ :=
  if h : i.val < a then f ⟨i.val,h⟩ else extra

theorem pad_old {r : ℕ} (h : a ≤ r) (f : Fin a → Finset ℕ) (extra) (i : Fin a) :
    pad f extra (Fin.castLE h i) = f i := by simp [pad,i.isLt]

theorem pad_large {r : ℕ} (f : Fin a → Finset ℕ) (k) (hf : ∀ i, k ≤ (f i).card) (i : Fin r) :
    k ≤ (pad f (Finset.range k) i).card := by unfold pad; split <;> simp_all

theorem restrict_coloring {r : ℕ} (h : a ≤ r) (L : Fin a → Finset ℕ)
    (M : Fin t → Finset ℕ) (N : Fin a → Fin t → Finset ℕ) (lv le : Finset ℕ)
    (w : Coloring (pad L lv : Fin r → _) M (fun i j => pad (fun k => N k j) le i)) :
    Nonempty (Coloring L M N) := by
  let f := Fin.castLE h
  refine ⟨⟨fun i => w.l (f i),w.b,fun i => w.e (f i),?_,w.bm,?_,fun i => w.across (f i),
    fun i => w.atLeft (f i),fun i => w.atRight (f i),fun i => w.inRow (f i),?_⟩⟩
  · intro i; simpa only [f,pad_old] using w.lm (f i)
  · intro i j; simpa only [f,pad_old] using w.em (f i) j
  · intro j i k eq
    exact Fin.ext (congrArg (fun x : Fin r => x.val) (w.inColumn j eq))

end MathPapers.Combinatorics.CompleteTotalLists
