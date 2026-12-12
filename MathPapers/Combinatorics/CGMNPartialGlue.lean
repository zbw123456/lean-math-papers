import MathPapers.Combinatorics.CGMNPartialDegrees
import MathPapers.Combinatorics.CGMNPartialColors

/-! Assemble independent lists on a partially replaced multigraph.
The finite-record indexing agrees with the actual endpoint table. -/
namespace MathPapers.Combinatorics.CGMNPartialGlue
open Finset BKWCut BKWVariableLists BKWTotalColoring CGMNPartialReplacement CGMNPartialDegrees
open CompleteTotalLists
variable {b m t : ℕ} (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

noncomputable def atLists {α : Type*} [Fintype α] (V : Input (Fintype.card α) ℕ) (x : α) : Finset ℕ :=
  (V.get (Fintype.equivFin α x)).toFinset

structure Colors (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ) where
  v : Vertex R t → ℕ
  w : Edge R m t → ℕ
  vm : ∀ x, v x ∈ L x
  wm : ∀ e, w e ∈ H e
  adjacent : ∀ e, v (start G s R e) ≠ v (stop G s R e)
  incident : ∀ x e, atVertex G s R x e → w e ≠ v x
  star : ∀ x e f, atVertex G s R x e → atVertex G s R x f → w e = w f → e = f

theorem to_totalLegal (V : Input (Fintype.card (Vertex R t)) ℕ) (H : Input (Fintype.card (Edge R m t)) ℕ)
    (w : Colors G s R (atLists V) (atLists H)) :
    ∃ z, totalLegal (graph G s R) V H z := by
  let v := Vector.ofFn fun i => w.v ((Fintype.equivFin _).symm i)
  let a := Vector.ofFn fun i => w.w ((Fintype.equivFin _).symm i)
  have vg (x : Vertex R t) : v.get (Fintype.equivFin _ x) = w.v x := by simp only [v,BKWRegularize.row_get,Equiv.symm_apply_apply]
  have ag (e : Edge R m t) : a.get (Fintype.equivFin _ e) = w.w e := by simp only [a,BKWRegularize.row_get,Equiv.symm_apply_apply]
  have ends (i) : v.get ((graph G s R).first.get i) ≠ v.get ((graph G s R).second.get i) ∧
      a.get i ≠ v.get ((graph G s R).first.get i) ∧ a.get i ≠ v.get ((graph G s R).second.get i) := by
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge R m t)).surjective i
    rw [first_edge,second_edge,vg,vg,ag]
    exact ⟨w.adjacent e,w.incident _ _ (Or.inl rfl),w.incident _ _ (Or.inr rfl)⟩
  refine ⟨(v,a),⟨?_,?_⟩,⟨?_,?_⟩,fun i => (ends i).2⟩
  · intro i
    obtain ⟨x,rfl⟩ := (Fintype.equivFin (Vertex R t)).surjective i
    rw [vg]; exact List.mem_toFinset.mp (w.vm x)
  · rintro _ _ ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (ends i).1
    · exact (ends i).1.symm
  · intro i
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge R m t)).surjective i
    rw [ag]; exact List.mem_toFinset.mp (w.wm e)
  · intro i j h same
    obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge R m t)).surjective i
    obtain ⟨f,rfl⟩ := (Fintype.equivFin (Edge R m t)).surjective j
    rw [ag,ag] at same
    simp only [touch,BKWCut.incident,first_edge,second_edge,Equiv.apply_eq_iff_eq] at h
    apply congrArg _
    rcases h with (h|h)|(h|h)
    · exact w.star _ _ _ (Or.inl rfl) (Or.inl h.symm) same
    · exact w.star _ _ _ (Or.inl rfl) (Or.inr h.symm) same
    · exact w.star _ _ _ (Or.inr rfl) (Or.inl h.symm) same
    · exact w.star _ _ _ (Or.inr rfl) (Or.inr h.symm) same

theorem at_private (x : ↥R) (i : Fin (t-1)) {e : Edge R m t} :
    atVertex G s R (priv x i) e ↔ ∃ j,e=.inl (x,i,j) := by
  classical
  have eq := private_star R G s x i
  rw [←show e∈localStar R G s (priv x i) ↔ atVertex G s R (priv x i) e by simp [localStar],eq]
  simp [eq_comm]

theorem at_terminal (x : ↥R) (j : Fin t) {e : Edge R m t} :
    atVertex G s R (term x j) e ↔ e=.inr (CGMNReplacement.portEdge G s (x.val,j)) ∨ ∃ i,e=.inl (x,i,j) := by
  classical
  have eq := terminal_star R G s x j
  rw [←show e∈localStar R G s (term x j) ↔ atVertex G s R (term x j) e by simp [localStar],eq]
  simp [eq_comm]

theorem at_external (x : ↥(Rᶜ)) {e : Edge R m t} :
    atVertex G s R (.inr x) e ↔ ∃ k,incident G x.val k ∧ e=.inr k := by
  classical
  have eq := unreplaced_star R G s x
  rw [←show e∈localStar R G s (.inr x) ↔ atVertex G s R (.inr x) e by simp [localStar],eq]
  simp [BKWCut.star,eq_comm]

abbrev Block (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ) (x : ↥R) :=
  Coloring (fun i => L (priv x i)) (fun j => L (term x j)) (fun i j => H (.inl (x,i,j)))

def vertex (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ)
    (w : ∀ x,Block R L H x) (q : ↥(Rᶜ) → ℕ) : Vertex R t → ℕ
  | .inl (x,.inl i) => (w x).l i
  | .inl (x,.inr j) => (w x).b j
  | .inr x => q x

theorem assemble (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ)
    (w : ∀ x,Block R L H x) (q : ↥(Rᶜ) → ℕ) (c : Fin m → ℕ)
    (vm : ∀ x,q x∈L (.inr x)) (cm : ∀ e,c e∈H (.inr e))
    (adj : ∀ e,vertex R L H w q (start G s R (.inr e))≠vertex R L H w q (stop G s R (.inr e)))
    (terminal : ∀ (x : ↥R) j,(w x).b j≠c (CGMNReplacement.portEdge G s (x.val,j)))
    (inside : ∀ (x : ↥R) i j,(w x).e i j≠c (CGMNReplacement.portEdge G s (x.val,j)))
    (outside : ∀ (x : ↥(Rᶜ)) e,incident G x.val e → c e≠q x)
    (star : ∀ (x : ↥(Rᶜ)) e f,incident G x.val e → incident G x.val f → c e=c f → e=f) :
    Nonempty (Colors G s R L H) := by
  let a : Edge R m t → ℕ := Sum.elim (fun (x,i,j) => (w x).e i j) c
  refine ⟨⟨vertex R L H w q,a,?_,?_,?_,?_,?_⟩⟩
  · rintro (⟨x,i | j⟩ | x)
    · exact (w x).lm i
    · exact (w x).bm j
    · exact vm x
  · rintro (⟨x,i,j⟩ | e)
    · exact (w x).em i j
    · exact cm e
  · rintro (⟨x,i,j⟩ | e)
    · exact (w x).across i j
    · exact adj e
  · rintro (⟨x,i | j⟩ | x) e h
    · obtain ⟨j,rfl⟩ := (at_private G s R x i).1 h
      exact (w x).atLeft i j
    · rcases (at_terminal G s R x j).1 h with rfl|⟨i,rfl⟩
      · exact (terminal x j).symm
      · exact (w x).atRight i j
    · obtain ⟨k,inc,rfl⟩ := (at_external G s R x).1 h
      exact outside x k inc
  · rintro (⟨x,i | j⟩ | x) e f he hf same
    · obtain ⟨j,rfl⟩ := (at_private G s R x i).1 he
      obtain ⟨k,rfl⟩ := (at_private G s R x i).1 hf
      obtain rfl := (w x).inRow i same
      rfl
    · rcases (at_terminal G s R x j).1 he with rfl|⟨i,rfl⟩ <;>
        rcases (at_terminal G s R x j).1 hf with rfl|⟨k,rfl⟩
      · rfl
      · exact (inside x k j same.symm).elim
      · exact (inside x i j same).elim
      · obtain rfl := (w x).inColumn j same
        rfl
    · obtain ⟨k,left,rfl⟩ := (at_external G s R x).1 he
      obtain ⟨l,right,rfl⟩ := (at_external G s R x).1 hf
      exact congrArg Sum.inr (star x k l left right same)

end MathPapers.Combinatorics.CGMNPartialGlue
