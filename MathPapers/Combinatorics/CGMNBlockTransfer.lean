import MathPapers.Combinatorics.CGMNReplacement

/-! Indexed and vector representations of total colourings of R_t(G). -/
namespace MathPapers.Combinatorics.CGMNBlockTransfer

open Finset BKWCut CGMNReplacement BKWTotalColoring BKWVariableLists CompleteTotalLists
variable {b m t : ℕ} (G : Multi b m) (s : Numbering G t)

noncomputable abbrev vertexList (V : Input (Fintype.card (Vertex b t)) ℕ) (v : Vertex b t) :=
  (V.get (Fintype.equivFin _ v)).toFinset
noncomputable abbrev edgeList (H : Input (Fintype.card (Edge b m t)) ℕ) (e : Edge b m t) :=
  (H.get (Fintype.equivFin _ e)).toFinset

def atVertex (v : Vertex b t) (e : Edge b m t) := start G s e = v ∨ stop G s e = v

structure Colors (L : Vertex b t → Finset ℕ) (H : Edge b m t → Finset ℕ) where
  v : Vertex b t → ℕ
  w : Edge b m t → ℕ
  vm : ∀ x, v x ∈ L x
  wm : ∀ e, w e ∈ H e
  adjacent : ∀ e, v (start G s e) ≠ v (stop G s e)
  incident : ∀ x e, atVertex G s x e → w e ≠ v x
  star : ∀ x e f, atVertex G s x e → atVertex G s x f → w e = w f → e = f

theorem private_incidence (x : Fin b) (i : Fin (t-1)) (e : Edge b m t) :
    atVertex G s (priv x i) e ↔ ∃ j, e = .inl (x,i,j) := by
  rcases e with ⟨y,k,j⟩ | e
  · simp [atVertex,start,stop,priv,term]
  · simp [atVertex,start,stop,priv,term]

theorem terminal_incidence (p : Port b t) (e : Edge b m t) :
    atVertex G s (term p) e ↔
      (∃ i, e = .inl (p.1,i,p.2)) ∨ e = .inr (portEdge G s p) := by
  rcases e with ⟨x,i,j⟩ | k
  · simp [atVertex,start,stop,priv,term]
  · have inject : Function.Injective (@term b t) := by
      rintro ⟨x,j⟩ ⟨y,l⟩ eq
      exact Prod.ext (congrArg (fun v : Vertex b t => v.1) eq) (Sum.inr.inj (congrArg (fun v : Vertex b t => v.2) eq))
    change (term (firstPort G s k) = term p ∨ term (secondPort G s k) = term p) ↔ _
    simp only [inject.eq_iff,Sum.inr_ne_inl,exists_false,Sum.inr.injEq,false_or]
    constructor
    · rintro (rfl | rfl)
      · exact (port_first G s k).symm
      · exact (port_second G s k).symm
    · rintro rfl
      exact (port_cases G s p).imp Eq.symm Eq.symm

theorem to_totalLegal (V : Input (Fintype.card (Vertex b t)) ℕ) (H : Input (Fintype.card (Edge b m t)) ℕ)
    (w : Colors G s (vertexList V) (edgeList H)) :
    ∃ z, totalLegal (graph G s) V H z := by
  let v := Vector.ofFn fun i => w.v ((Fintype.equivFin _).symm i)
  let a := Vector.ofFn fun i => w.w ((Fintype.equivFin _).symm i)
  have vg (x : Vertex b t) : v.get (Fintype.equivFin _ x) = w.v x := by simp only [v,BKWRegularize.row_get,Equiv.symm_apply_apply]
  have ag (e : Edge b m t) : a.get (Fintype.equivFin _ e) = w.w e := by simp only [a,BKWRegularize.row_get,Equiv.symm_apply_apply]
  have ends (i) : v.get ((graph G s).first.get i) ≠ v.get ((graph G s).second.get i) ∧
      a.get i ≠ v.get ((graph G s).first.get i) ∧ a.get i ≠ v.get ((graph G s).second.get i) := by
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge b m t)).surjective i
    rw [first_edge,second_edge,vg,vg,ag]
    exact ⟨w.adjacent e,w.incident _ _ (Or.inl rfl),w.incident _ _ (Or.inr rfl)⟩
  refine ⟨(v,a),⟨?_,?_⟩,⟨?_,?_⟩,fun i => (ends i).2⟩
  · intro i
    obtain ⟨x,rfl⟩ := (Fintype.equivFin (Vertex b t)).surjective i
    rw [vg]; exact List.mem_toFinset.mp (w.vm x)
  · rintro _ _ ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (ends i).1
    · exact (ends i).1.symm
  · intro i
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge b m t)).surjective i
    rw [ag]; exact List.mem_toFinset.mp (w.wm e)
  · intro i j h same
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge b m t)).surjective i
    obtain ⟨f,rfl⟩ := (Fintype.equivFin (Edge b m t)).surjective j
    rw [ag,ag] at same
    simp only [touch,BKWCut.incident,first_edge,second_edge,Equiv.apply_eq_iff_eq] at h
    apply congrArg _
    rcases h with (h|h)|(h|h)
    · exact w.star _ _ _ (Or.inl rfl) (Or.inl h.symm) same
    · exact w.star _ _ _ (Or.inl rfl) (Or.inr h.symm) same
    · exact w.star _ _ _ (Or.inr rfl) (Or.inl h.symm) same
    · exact w.star _ _ _ (Or.inr rfl) (Or.inr h.symm) same

theorem from_totalLegal (V : Input (Fintype.card (Vertex b t)) ℕ) (H : Input (Fintype.card (Edge b m t)) ℕ)
    {z} (ok : totalLegal (graph G s) V H z) :
    Nonempty (Colors G s (vertexList V) (edgeList H)) := by
  let v := fun x => z.1.get (Fintype.equivFin (Vertex b t) x)
  let w := fun e => z.2.get (Fintype.equivFin (Edge b m t) e)
  refine ⟨⟨v,w,fun x => List.mem_toFinset.mpr (ok.1.1 _),
    fun e => List.mem_toFinset.mpr (ok.2.1.1 _),?_,?_,?_⟩⟩
  · intro e
    apply ok.1.2
    exact ⟨Fintype.equivFin _ e,Or.inl ⟨first_edge ..,second_edge ..⟩⟩
  · intro x e h
    have ends := ok.2.2 (Fintype.equivFin _ e)
    rw [first_edge,second_edge] at ends
    rcases h with rfl | rfl
    · exact ends.1
    · exact ends.2
  · intro x e f he hf same
    apply (Fintype.equivFin _).injective
    apply ok.2.1.2 _ _ _ same
    simp only [touch,BKWCut.incident,first_edge,second_edge,Equiv.apply_eq_iff_eq]
    rcases he with he | he <;> rcases hf with hf | hf
    · exact Or.inl (Or.inl (he.trans hf.symm))
    · exact Or.inl (Or.inr (he.trans hf.symm))
    · exact Or.inr (Or.inl (he.trans hf.symm))
    · exact Or.inr (Or.inr (he.trans hf.symm))

theorem assemble (L : Vertex b t → Finset ℕ) (H : Edge b m t → Finset ℕ)
    (w : ∀ x, Coloring (fun i => L (priv x i)) (fun j => L (term (x,j))) (fun i j => H (.inl (x,i,j))))
    (c : Port b t → ℕ) (cm : ∀ p, c p ∈ H (.inr (portEdge G s p)))
    (consistent : ∀ p, c (mate G s p) = c p)
    (adj : ∀ p : Port b t, (w p.1).b p.2 ≠ (w (mate G s p).1).b (mate G s p).2)
    (terminal : ∀ p : Port b t, (w p.1).b p.2 ≠ c p)
    (internal : ∀ x i j, (w x).e i j ≠ c (x,j)) : Nonempty (Colors G s L H) := by
  let v : Vertex b t → ℕ := fun (x,u) => Sum.elim (w x).l (w x).b u
  let a : Edge b m t → ℕ := Sum.elim (fun (x,i,j) => (w x).e i j) (fun e => c (firstPort G s e))
  have port (p) : a (.inr (portEdge G s p)) = c p := by
    let e := portEdge G s p
    rcases port_cases G s p with h | h
    · have eq : p = firstPort G s e := h
      rw [eq,port_first]; rfl
    · have eq : p = secondPort G s e := h
      rw [eq,port_second]; simpa only [mate_second] using consistent (secondPort G s e)
  refine ⟨⟨v,a,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨x,i | j⟩
    · exact (w x).lm i
    · exact (w x).bm j
  · rintro (⟨x,i,j⟩ | e)
    · exact (w x).em i j
    · simpa only [port_first] using cm (firstPort G s e)
  · rintro (⟨x,i,j⟩ | e)
    · exact (w x).across i j
    · let f := fun (p : Port b t) => (w p.1).b p.2
      have h : f (firstPort G s e) ≠ f (mate G s (firstPort G s e)) := adj _
      rw [mate_first] at h
      exact h
  · rintro ⟨x,i | j⟩ e h
    · obtain ⟨j,rfl⟩ := (private_incidence G s x i e).mp h
      exact (w x).atLeft i j
    · rcases (terminal_incidence G s (x,j) e).mp h with ⟨i,rfl⟩ | rfl
      · exact (w x).atRight i j
      · rw [port]; exact (terminal (x,j)).symm
  · rintro ⟨x,i | j⟩ e f he hf same
    · obtain ⟨j,rfl⟩ := (private_incidence G s x i e).mp he
      obtain ⟨k,rfl⟩ := (private_incidence G s x i f).mp hf
      obtain rfl := (w x).inRow i same
      rfl
    · rcases (terminal_incidence G s (x,j) e).mp he with ⟨i,rfl⟩ | rfl <;>
        rcases (terminal_incidence G s (x,j) f).mp hf with ⟨k,rfl⟩ | rfl
      · obtain rfl := (w x).inColumn j same
        rfl
      · exact ((internal x i j) (same.trans (port (x,j)))).elim
      · exact ((internal x k j) (same.symm.trans (port (x,j)))).elim
      · rfl

def localBlock (L : Vertex b t → Finset ℕ) (H : Edge b m t → Finset ℕ)
    (z : Colors G s L H) (x : Fin b) :
    Coloring (fun i => L (priv x i)) (fun j => L (term (x,j))) (fun i j => H (.inl (x,i,j))) := by
  refine ⟨fun i => z.v (priv x i),fun j => z.v (term (x,j)),fun i j => z.w (.inl (x,i,j)),
    fun i => z.vm _,fun j => z.vm _,fun i j => z.wm _,fun i j => z.adjacent (.inl (x,i,j)),
    fun i j => z.incident _ _ (Or.inl rfl),fun i j => z.incident _ _ (Or.inr rfl),?_,?_⟩
  · intro i j k h
    have eq := z.star (priv x i) (.inl (x,i,j)) (.inl (x,i,k)) (Or.inl rfl) (Or.inl rfl) h
    exact congrArg (fun p => p.2.2) (Sum.inl.inj eq)
  · intro j i k h
    have eq := z.star (term (x,j)) (.inl (x,i,j)) (.inl (x,k,j)) (Or.inr rfl) (Or.inr rfl) h
    exact congrArg (fun p => p.2.1) (Sum.inl.inj eq)

end MathPapers.Combinatorics.CGMNBlockTransfer
