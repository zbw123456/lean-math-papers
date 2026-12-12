import MathPapers.Combinatorics.CGMNConnectorChoice
import MathPapers.Combinatorics.CGMNReplacementBounds

/-! Extend admissible connector colours on the actual replacement graph.
Only the internal lists of size exactly t+1 contribute to the loss count. -/
namespace MathPapers.Combinatorics.CGMNConnectorBudget
open Finset BKWCut CGMNReplacement CGMNBlockTransfer BKWVariableLists BKWTotalColoring
variable {b m t : ℕ} (G : Multi b m) (s : Numbering G t)

def loss (H : Edge b m t → Finset ℕ) (p : Port b t) (c : ℕ) :=
  (CGMNConnectorLoss.hits (fun i j => H (.inl (p.1,i,j))) p.2 c).card

theorem extend (ht : 3≤t) (L : Vertex b t → Finset ℕ) (H : Edge b m t → Finset ℕ)
    (hl : ∀ x,t+2≤(L x).card) (hn : ∀ x i j,t+1≤(H (.inl (x,i,j))).card)
    (c : Fin m → ℕ) (listed : ∀ e,c e∈H (.inr e)) (budget : ∀ x,(∑ j,loss H (x,j) (c (portEdge G s (x,j))))<t) :
    ∃ z : Colors G s L H,∀ e,z.w (.inr e)=c e := by
  let f := fun p => c (portEdge G s p)
  obtain ⟨w,across,term_ok,edge_ok⟩ := CGMNBlockUpper.join_blocks (mate G s) (mate_involution G s) (mate_cross G s) f
    (fun x i => L (priv x i)) (fun x j => L (term (x,j))) (fun x i j => H (.inl (x,i,j)))
    (fun x prev => CGMNConnectorLoss.block ht _ _ _ (fun j => f (x,j)) prev
      (fun i => hl _) (fun j => hl _) (hn x) (budget x))
  let pinned : Edge b m t → Finset ℕ := Sum.elim (fun u => H (.inl u)) (fun e => {c e})
  obtain ⟨z⟩ := assemble G s L pinned w f (fun p => mem_singleton_self _)
    (fun p => by simp only [f,mate_edge]) across term_ok edge_ok
  have kept (e) : z.w (.inr e)=c e := mem_singleton.mp (z.wm (.inr e))
  refine ⟨{z with wm := ?_},kept⟩
  rintro (u|e)
  · exact z.wm (.inl u)
  · rw [kept]; exact listed e

theorem oriented (ht : 3≤t) (L : Vertex b t → Finset ℕ) (H : Edge b m t → Finset ℕ)
    (hl : ∀ x,t+2≤(L x).card) (hn : ∀ x i j,t+1≤(H (.inl (x,i,j))).card)
    (safe : ∀ p : Port b t,∃ c∈H (.inr (portEdge G s p)),loss H p c=0 ∧ loss H (mate G s p) c≤1) :
    Nonempty (Colors G s L H) := by
  obtain ⟨c,memb,bound⟩ := CGMNConnectorChoice.all_ports G s (by omega) (loss H) (fun e => H (.inr e)) safe
  obtain ⟨w,_⟩ := extend G s ht L H hl hn c memb bound
  exact ⟨w⟩

end MathPapers.Combinatorics.CGMNConnectorBudget
