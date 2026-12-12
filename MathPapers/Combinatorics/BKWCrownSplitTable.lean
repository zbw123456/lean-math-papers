import MathPapers.Combinatorics.BKWCrownWitness

/-! Paste partial total colourings across a cut with no crossing row. -/
namespace MathPapers.Combinatorics.BKWCrownSplitTable
open Finset BKWCut BKWSevenPaint BKWVertexGraph BKWCoreSets BKWCoreInduced
  BKWVariableLists BKWTotalColoring BKWCoreTransfer BKWSevenChoice
variable {n m : ℕ} {C : Type*}

def Closed (G : Multi n m) (S : Nodes n) := ∀ x ∈ S, ∀ y, linked G x y → y ∈ S

theorem ends (G : Multi n m) {S : Nodes n} (h : Closed G S) (e : Fin m) :
    G.first.get e ∈ S ↔ G.second.get e ∈ S :=
  ⟨fun a => h _ a _ ⟨e,Or.inl ⟨rfl,rfl⟩⟩,fun b => h _ b _ ⟨e,Or.inr ⟨rfl,rfl⟩⟩⟩

theorem complement (G : Multi n m) {S : Nodes n} (h : Closed G S) :
    active G Sᶜ = (active G S)ᶜ := by
  ext (v|e)
  · simp
  · simp [ends G h e]

theorem conflict_inside (G : Multi n m) {S : Nodes n} (h : Closed G S) {a b}
    (mem : a ∈ active G S) (rel : conflict G a b) : b ∈ active G S := by
  have both {x e} (hx : x ∈ S) (xe : incident G x e) : Sum.inr e ∈ active G S := by
    rcases xe with rfl | rfl
    · exact (edge_active ..).mpr ⟨hx,(ends G h e).mp hx⟩
    · exact (edge_active ..).mpr ⟨(ends G h e).mpr hx,hx⟩
  rcases a with x|e <;> rcases b with y|f
  · exact (vertex_active ..).mpr (h x ((vertex_active ..).mp mem) y rel)
  · exact both ((vertex_active ..).mp mem) rel
  · obtain ⟨u,v⟩ := (edge_active ..).mp mem
    apply (vertex_active ..).mpr
    change incident G y e at rel
    rcases rel with rfl | rfl
    · exact u
    · exact v
  · obtain ⟨u,v⟩ := (edge_active ..).mp mem
    exact rel.2.elim (both u) (both v)

def combine (A : Active n m) (u v : Table n m C) : Table n m C :=
  table fun x => if x ∈ A then entry u x else entry v x

theorem paste (G : Multi n m) {S : Nodes n} (h : Closed G S)
    (L : Item n m → List C) (u v : Table n m C) (a : valid G L (active G S) u)
    (b : valid G L (active G Sᶜ) v) :
    valid G L univ (combine (active G S) u v) := by
  rw [complement G h] at b
  constructor
  · intro x _
    by_cases hx : x ∈ active G S
    · simpa only [combine,lookup,if_pos hx] using a.1 x hx
    · simpa only [combine,lookup,if_neg hx] using b.1 x (mem_compl.mpr hx)
  · intro x _ y _ link
    by_cases hx : x ∈ active G S
    · have hy := conflict_inside G h hx link
      simpa only [combine,lookup,if_pos hx,if_pos hy] using a.2 x hx y hy link
    · have hy : y ∉ active G S := fun hy => hx (conflict_inside G h hy (flip_conflict G link))
      simpa only [combine,lookup,if_neg hx,if_neg hy] using
        b.2 x (mem_compl.mpr hx) y (mem_compl.mpr hy) link

theorem assemble (G : Multi n m) {S : Nodes n} (h : Closed G S)
    (V : Input n C) (E : Input m C)
    (a : ∃ w, totalLegal (induced G S) (takeInput S V) (takeInput (rows G S) E) w)
    (b : ∃ w, totalLegal (induced G Sᶜ) (takeInput Sᶜ V) (takeInput (rows G Sᶜ) E) w) :
    ∃ w, totalLegal G V E w := by
  obtain ⟨⟨u,c⟩,hu⟩ := a
  obtain ⟨⟨v,d⟩,hv⟩ := b
  have ok := paste G h (lists V E) _ _ (seed_valid G S V E u c hu) (seed_valid G Sᶜ V E v d hv)
  obtain ⟨p,q,_,_,good⟩ := BKWTheoremSeven.total_result G V E _ ok
  exact ⟨(p,q),good⟩

end MathPapers.Combinatorics.BKWCrownSplitTable
