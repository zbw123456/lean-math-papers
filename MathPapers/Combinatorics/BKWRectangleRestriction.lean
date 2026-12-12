import MathPapers.Combinatorics.CGMNLemmaEight

/-! Pull back independent total colourings of complete rectangles to the
indexed vertices and edges of a (possibly disconnected) simple graph.
Each chosen host has its own arbitrary lists, including on missing edges. -/
namespace MathPapers.Combinatorics.BKWRectangleRestriction

open Finset BKWCut BKWTotalColoring BKWVariableLists CompleteTotalLists
variable {n m a t : ℕ} {I : Type*}

abbrev Position (I : Type*) (a t : ℕ) := I × (Fin a ⊕ Fin t)
abbrev Cell (I : Type*) (a t : ℕ) := I × Fin a × Fin t

def leftPos (p : Cell I a t) : Position I a t := (p.1,.inl p.2.1)

def rightPos (p : Cell I a t) : Position I a t := (p.1,.inr p.2.2)

structure Layout (G : Multi n m) (I : Type*) (a t : ℕ) where
  vertex : Fin n ↪ Position I a t
  edge : Fin m ↪ Cell I a t
  ends : ∀ e, (vertex (G.first.get e) = leftPos (edge e) ∧ vertex (G.second.get e) = rightPos (edge e)) ∨
    (vertex (G.first.get e) = rightPos (edge e) ∧ vertex (G.second.get e) = leftPos (edge e))

noncomputable def fill {A B : Type*} (idx : A ↪ B) (list : A → Finset ℕ) (k : ℕ) (b : B) : Finset ℕ :=
  open Classical in if h : ∃ x, idx x = b then list h.choose else range k

theorem fill_at {A B : Type*} (idx : A ↪ B) (list : A → Finset ℕ) (k : ℕ) (x : A) :
    fill idx list k (idx x) = list x := by
  classical
  have h : ∃ y, idx y = idx x := ⟨x,rfl⟩
  rw [fill,dif_pos h,idx.injective h.choose_spec]

theorem fill_large_at {A B : Type*} (idx : A ↪ B) (list : A → Finset ℕ) (k : ℕ)
    (b : B) (d : ℕ) (hd : d ≤ k) (large : ∀ x, idx x = b → d ≤ (list x).card) :
    d ≤ (fill idx list k b).card := by
  classical
  unfold fill
  split
  · rename_i h
    exact large h.choose h.choose_spec
  · simpa only [card_range] using hd

def budget (v : Position I a t) : ℕ := v.2.elim (fun _ => t+2) (fun _ => t)

variable {L : I → Fin a → Finset ℕ} {R : I → Fin t → Finset ℕ}
  {N : I → Fin a → Fin t → Finset ℕ}

def vertexColor (w : ∀ c, Coloring (L c) (R c) (N c)) (v : Position I a t) : ℕ :=
  v.2.elim (w v.1).l (w v.1).b

def edgeColor (w : ∀ c, Coloring (L c) (R c) (N c)) (p : Cell I a t) : ℕ :=
  (w p.1).e p.2.1 p.2.2

theorem conflicts (w : ∀ c, Coloring (L c) (R c) (N c)) (p q : Cell I a t)
    (meet : leftPos p = leftPos q ∨ leftPos p = rightPos q ∨
            rightPos p = leftPos q ∨ rightPos p = rightPos q)
    (eq : edgeColor w p = edgeColor w q) : p = q := by
  rcases p with ⟨c,i,j⟩
  rcases q with ⟨d,k,l⟩
  simp only [leftPos,rightPos,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
    Sum.inr_ne_inl,and_false,false_or] at meet
  rcases meet with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show j = l from (w c).inRow i eq]
  · rw [show i = k from (w c).inColumn j eq]

/-- A host may prescribe different budgets at individual vertices and edges.
All components are allowed their own host lists and padding colors. -/
theorem pullback_profile (G : Multi n m) (P : Layout G I a t)
    (vl : Fin a → ℕ) (vr : Fin t → ℕ) (ve : Fin a → Fin t → ℕ)
    (host : ∀ (L : Fin a → Finset ℕ) (R : Fin t → Finset ℕ) (N : Fin a → Fin t → Finset ℕ),
      (∀ i, vl i ≤ (L i).card) → (∀ j, vr j ≤ (R j).card) →
      (∀ i j, ve i j ≤ (N i j).card) → Nonempty (Coloring L R N))
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, (P.vertex x).2.elim vl vr ≤ (V.get x).toFinset.card)
    (he : ∀ e, ve (P.edge e).2.1 (P.edge e).2.2 ≤ (E.get e).toFinset.card) : ∃ w, totalLegal G V E w := by
  classical
  let row (p : Position I a t) := fill P.vertex (fun x => (V.get x).toFinset) (p.2.elim vl vr) p
  let cell (p : Cell I a t) := fill P.edge (fun e => (E.get e).toFinset) (ve p.2.1 p.2.2) p
  let L := fun (c : I) (i : Fin a) => row (c,.inl i)
  let R := fun (c : I) (j : Fin t) => row (c,.inr j)
  let N := fun (c : I) (i : Fin a) (j : Fin t) => cell (c,i,j)
  have get (c : I) : Nonempty (Coloring (L c) (R c) (N c)) :=
    host _ _ _
      (fun i => fill_large_at P.vertex (fun x => (V.get x).toFinset) _ (c,.inl i) _ le_rfl
        (fun x hx => by simpa only [hx,Sum.elim_inl] using hv x))
      (fun j => fill_large_at P.vertex (fun x => (V.get x).toFinset) _ (c,.inr j) _ le_rfl
        (fun x hx => by simpa only [hx,Sum.elim_inr] using hv x))
      (fun i j => fill_large_at P.edge (fun e => (E.get e).toFinset) _ (c,i,j) _ le_rfl
        (fun e h => by simpa only [h] using he e))
  let w := fun c => (get c).some
  let v := Vector.ofFn (fun x => vertexColor w (P.vertex x))
  let e := Vector.ofFn (fun f => edgeColor w (P.edge f))
  have vm (p : Position I a t) : vertexColor w p ∈ row p := by
    rcases p with ⟨c,i|j⟩
    · exact (w c).lm i
    · exact (w c).bm j
  have em (p : Cell I a t) : edgeColor w p ∈ cell p := (w p.1).em _ _
  have endpoints (f : Fin m) :
      v.get (G.first.get f) ≠ v.get (G.second.get f) ∧
      e.get f ≠ v.get (G.first.get f) ∧ e.get f ≠ v.get (G.second.get f) := by
    simp only [v,e,BKWRegularize.row_get]
    rcases P.ends f with ⟨x,y⟩ | ⟨x,y⟩ <;> rw [x,y]
    · exact ⟨(w _).across _ _,(w _).atLeft _ _,(w _).atRight _ _⟩
    · exact ⟨((w _).across _ _).symm,(w _).atRight _ _,(w _).atLeft _ _⟩
  refine ⟨(v,e),⟨?_,?_⟩,⟨?_,?_⟩,fun f => (endpoints f).2⟩
  · intro x
    simpa only [v,BKWRegularize.row_get,row,fill_at,List.mem_toFinset] using vm (P.vertex x)
  · rintro x y ⟨f,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (endpoints f).1
    · exact (endpoints f).1.symm
  · intro f
    simpa only [e,BKWRegularize.row_get,cell,fill_at,List.mem_toFinset] using em (P.edge f)
  · intro f g meet hue
    apply P.edge.injective
    apply conflicts w _ _ _ (by simpa only [e,BKWRegularize.row_get] using hue)
    unfold touch incident at meet
    rcases P.ends f with ⟨fx,fy⟩ | ⟨fx,fy⟩ <;> rcases P.ends g with ⟨gx,gy⟩ | ⟨gx,gy⟩ <;>
      rcases meet with (h|h)|(h|h) <;> have mapped := congrArg P.vertex h <;> simp_all

theorem pullback_lists (G : Multi n m) (P : Layout G I a t) (ha : 1 ≤ a) (hat : a < t)
    (V : Input n ℕ) (E : Input m ℕ)
    (hv : ∀ x, budget (P.vertex x) ≤ (V.get x).toFinset.card)
    (he : ∀ e, t+1 ≤ (E.get e).toFinset.card) : ∃ w, totalLegal G V E w := by
  exact pullback_profile G P (fun _ => t+2) (fun _ => t) (fun _ _ => t+1)
    (CGMNLemmaEight.padded_rectangle ha hat) V E hv he

theorem pullback (G : Multi n m) (P : Layout G I a t) (ha : 1 ≤ a) (hat : a < t) :
    BKWSectionSevenQuestions.mixedChoosable G (t+2) (t+1) := by
  intro V E hv he
  apply pullback_lists G P ha hat V E _ he
  intro x
  have room : budget (P.vertex x) ≤ t+2 := by
    unfold budget
    cases (P.vertex x).2 <;> simp
  exact room.trans (hv x)

end MathPapers.Combinatorics.BKWRectangleRestriction
