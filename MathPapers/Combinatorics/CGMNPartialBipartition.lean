import MathPapers.Combinatorics.CGMNPartialReplacement
import MathPapers.Combinatorics.CGMNBipartiteReplacement

/-! Bipartiteness is preserved and reflected by replacing an arbitrary
set of vertices. Exterior vertices retain their side. -/
namespace MathPapers.Combinatorics.CGMNPartialBipartition
open Finset BKWCut BKWVertexGraph CGMNPartialReplacement CGMNBipartiteReplacement
variable {b m t : ℕ} (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

def side (χ : Fin b → Bool) : Vertex R t → Bool
  | .inl (x,.inl _) => !(χ x.val)
  | .inl (x,.inr _) => χ x.val
  | .inr x => χ x.val

theorem at_port (χ : Fin b → Bool) (p : CGMNReplacement.Port b t) :
    side R χ (CGMNPartialReplacement.attach R p)=χ p.1 := by
  unfold CGMNPartialReplacement.attach
  split <;> rfl

theorem lift (χ : Fin b → Bool) (h : twoColor G univ χ) :
    twoColor (graph G s R) univ (fun v => side R χ ((Fintype.equivFin _).symm v)) := by
  apply (endpoint_iff ..).2
  intro e
  obtain ⟨e,rfl⟩ := (Fintype.equivFin (Edge R m t)).surjective e
  rw [first_edge,second_edge,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rcases e with ⟨x,i,j⟩|k
  · simp [start,stop,side,priv,term]
  · simpa only [start,stop,at_port] using (endpoint_iff ..).1 h k

theorem same_block (ht : 0<t) (χ : Fin (Fintype.card (Vertex R t)) → Bool)
    (h : twoColor (graph G s R) univ χ) (x : ↥R) (j k : Fin t) :
    χ (Fintype.equivFin _ (term x j))=χ (Fintype.equivFin _ (term x k)) := by
  by_cases one : t=1
  · have eq : j=k := Fin.ext (by have := j.isLt; have := k.isLt; omega)
    rw [eq]
  let i : Fin (t-1) := ⟨0,by omega⟩
  have ne (z : Fin t) : χ (Fintype.equivFin _ (priv x i)) ≠ χ (Fintype.equivFin _ (term x z)) := by
    have := (endpoint_iff ..).1 h (Fintype.equivFin _ (.inl (x,i,z) : Edge R m t))
    simpa only [first_edge,second_edge,start,stop] using this
  exact (by decide : ∀ a b c : Bool,a≠b → a≠c → b=c) _ _ _ (ne j) (ne k)

def representative (ht : 0<t) (x : Fin b) : Vertex R t :=
  CGMNPartialReplacement.attach R (x,⟨0,ht⟩)

theorem port_color (ht : 0<t) (χ : Fin (Fintype.card (Vertex R t)) → Bool)
    (h : twoColor (graph G s R) univ χ) (p : CGMNReplacement.Port b t) :
    χ (Fintype.equivFin _ (representative R ht p.1))=χ (Fintype.equivFin _ (CGMNPartialReplacement.attach R p)) := by
  by_cases hx : p.1∈R
  · simpa only [representative,CGMNPartialReplacement.attach,hx,dif_pos] using same_block G s R ht χ h ⟨_,hx⟩ ⟨0,ht⟩ p.2
  · simp [representative,CGMNPartialReplacement.attach,hx]

theorem descend (ht : 0<t) (χ : Fin (Fintype.card (Vertex R t)) → Bool)
    (h : twoColor (graph G s R) univ χ) : twoColor G univ (fun v => χ (Fintype.equivFin _ (representative R ht v))) := by
  apply (endpoint_iff ..).2
  intro e
  have ne := (endpoint_iff ..).1 h (Fintype.equivFin _ (.inr e : Edge R m t))
  rw [first_edge,second_edge] at ne
  exact fun eq => ne ((port_color G s R ht χ h (CGMNReplacement.firstPort G s e)).symm.trans
    (eq.trans (port_color G s R ht χ h (CGMNReplacement.secondPort G s e))))

theorem equivalence : (∃ χ,twoColor (graph G s R) univ χ) ↔ ∃ χ,twoColor G univ χ := by
  constructor
  · rintro ⟨χ,h⟩
    by_cases zero : t=0
    · exact ⟨fun _ => false,(endpoint_iff ..).2 (fun e => by
        have := (CGMNReplacement.firstPort G s e).2.isLt
        omega)⟩
    · exact ⟨_,descend G s R (Nat.pos_of_ne_zero zero) χ h⟩
  · rintro ⟨χ,h⟩
    exact ⟨_,lift G s R χ h⟩

end MathPapers.Combinatorics.CGMNPartialBipartition
