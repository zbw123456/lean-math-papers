import MathPapers.Combinatorics.CGMNPartialReplacement
import MathPapers.Combinatorics.CGMNBlockPalette

/-! Reading complete block colourings, connector colours and their conflicts
at both replaced and unreplaced vertices of a partially replaced graph. -/
namespace MathPapers.Combinatorics.CGMNPartialColors

open Finset BKWCut BKWTotalColoring BKWVariableLists CGMNPartialReplacement CGMNBlockPalette
variable {b m t : ℕ} (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

def edgePalette (P : Fin b → Finset ℕ) (Q : Fin m → Finset ℕ) : Edge R m t → Finset ℕ
  | .inl (x,_,_) => P x
  | .inr e => Q e

noncomputable def lists {α : Type*} [Fintype α] (L : α → Finset ℕ) : Input (Fintype.card α) ℕ :=
  Vector.ofFn fun i => (L ((Fintype.equivFin α).symm i)).toList

theorem lists_get {α : Type*} [Fintype α] (L : α → Finset ℕ) (a : α) :
    ((lists L).get (Fintype.equivFin _ a)).toFinset = L a := by
  simp [lists,BKWRegularize.row_get]

structure Rows (P : Fin b → Finset ℕ) (Q : Fin m → Finset ℕ) where
  blocks : ∀ x : ↥R, Common t (P x)
  connect : Fin m → ℕ
  listed : ∀ e, connect e ∈ Q e
  fits : ∀ (x : ↥R) j, compatible (blocks x) j (connect (CGMNReplacement.portEdge G s (x.val,j)))
  exterior : ∀ x ∉ R, ∀ e f, incident G x e → incident G x f → connect e = connect f → e = f

theorem read (P : Fin b → Finset ℕ) (Q : Fin m → Finset ℕ)
    (V : Input (Fintype.card (Vertex R t)) ℕ) (E : Input (Fintype.card (Edge R m t)) ℕ)
    (vp : ∀ x : Vertex R t, (V.get (Fintype.equivFin _ x)).toFinset = P (owner x))
    (ep : ∀ e : Edge R m t, (E.get (Fintype.equivFin _ e)).toFinset = edgePalette R P Q e)
    {z} (ok : totalLegal (graph G s R) V E z) : Nonempty (Rows G s R P Q) := by
  let v (x : Vertex R t) := z.1.get (Fintype.equivFin _ x)
  let w (e : Edge R m t) := z.2.get (Fintype.equivFin _ e)
  have vm (x : Vertex R t) : v x ∈ P (owner x) := vp x ▸ List.mem_toFinset.mpr (ok.1.1 _)
  have wm (e : Edge R m t) : w e ∈ edgePalette R P Q e := ep e ▸ List.mem_toFinset.mpr (ok.2.1.1 _)
  have adj (e : Edge R m t) : v (start G s R e) ≠ v (stop G s R e) :=
    ok.1.2 _ _ ⟨Fintype.equivFin _ e,Or.inl ⟨first_edge ..,second_edge ..⟩⟩
  have inc (x : Vertex R t) (e : Edge R m t) (h : atVertex G s R x e) : w e ≠ v x := by
    have ends := ok.2.2 (Fintype.equivFin _ e)
    rw [first_edge,second_edge] at ends
    rcases h with rfl | rfl
    · exact ends.1
    · exact ends.2
  have starEq (x : Vertex R t) (e f : Edge R m t) (he : atVertex G s R x e)
      (hf : atVertex G s R x f) (same : w e = w f) : e = f := by
    apply (Fintype.equivFin _).injective
    apply ok.2.1.2 _ _ _ same
    simp only [touch,incident,first_edge,second_edge,Equiv.apply_eq_iff_eq]
    rcases he with he | he <;> rcases hf with hf | hf
    · exact Or.inl (Or.inl (he.trans hf.symm))
    · exact Or.inl (Or.inr (he.trans hf.symm))
    · exact Or.inr (Or.inl (he.trans hf.symm))
    · exact Or.inr (Or.inr (he.trans hf.symm))
  let block (x : ↥R) : Common t (P x) := {
    l := fun i => v (priv x i)
    b := fun j => v (term x j)
    e := fun i j => w (.inl (x,i,j))
    lm := fun i => vm (priv x i)
    bm := fun j => vm (term x j)
    em := fun i j => wm (.inl (x,i,j))
    across := fun i j => adj (.inl (x,i,j))
    atLeft := fun i j => inc _ (.inl (x,i,j)) (Or.inl rfl)
    atRight := fun i j => inc _ (.inl (x,i,j)) (Or.inr rfl)
    inRow := fun i j k eq => congrArg (fun q => q.2.2) (Sum.inl.inj
      (starEq (priv x i) (.inl (x,i,j)) (.inl (x,i,k)) (Or.inl rfl) (Or.inl rfl) eq))
    inColumn := fun j i k eq => congrArg (fun q => q.2.1) (Sum.inl.inj
      (starEq (term x j) (.inl (x,i,j)) (.inl (x,k,j)) (Or.inr rfl) (Or.inr rfl) eq)) }
  refine ⟨⟨block,fun e => w (.inr e),fun e => wm (.inr e),?_,?_⟩⟩
  · intro x j
    let e := CGMNReplacement.portEdge G s (x.val,j)
    have h : atVertex G s R (term x j) (.inr e) := by
      simpa only [CGMNPartialReplacement.attach,dif_pos x.property] using connector_incidence G s R (x.val,j)
    exact ⟨inc _ _ h,fun i eq => Sum.noConfusion (starEq _ _ (.inl (x,i,j)) h (Or.inr rfl) eq)⟩
  · intro x hx e f he hf same
    let a : Vertex R t := .inr ⟨x,mem_compl.mpr hx⟩
    have hit (d : Fin m) (hd : incident G x d) : atVertex G s R a (.inr d) := by
      obtain ⟨j,eq⟩ := port_of_incident G s x d hd
      simpa only [a,CGMNPartialReplacement.attach,dif_neg hx,eq] using connector_incidence G s R (x,j)
    exact Sum.inr.inj (starEq a _ _ (hit e he) (hit f hf) same)

theorem fits_edge {P Q} (T : Rows G s R P Q) (x : Fin b) (hx : x ∈ R) (e : Fin m)
    (inc : incident G x e) : ∃ j, compatible (T.blocks ⟨x,hx⟩) j (T.connect e) := by
  obtain ⟨j,eq⟩ := port_of_incident G s x e inc
  exact ⟨j,eq ▸ T.fits ⟨x,hx⟩ j⟩

end MathPapers.Combinatorics.CGMNPartialColors
