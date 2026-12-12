import MathPapers.Combinatorics.CGMNPartialListUpper
import MathPapers.Combinatorics.CGMNShortRows

/-! The shorter edge lists from the restricted profile survive the
one-colour deletion at each terminal of a replacement block. -/
namespace MathPapers.Combinatorics.CGMNPartialShortBlocks
open Finset CompleteTotalLists CGMNColumnSelection BKWCut CGMNPartialGlue CGMNPartialReplacement
variable {b m t : ℕ}

theorem residual_long (N : Fin (t-1) → Fin t → Finset ℕ) (c : Fin t → ℕ) (i : Fin (t-1)) :
    univ \ long (fun x j => (N x j).erase (c j)) i ⊆ univ.filter (fun j => (N i j).card<t+2) := by
  intro j hj
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have short := (mem_sdiff.mp hj).2
  simp only [long,mem_filter,mem_univ,true_and,not_le] at short
  have := pred_card_le_card_erase (s := N i j) (a := c j)
  omega

theorem block (ht : 3≤t) (L : Fin (t-1) → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin (t-1) → Fin t → Finset ℕ) (c prev : Fin t → ℕ) (hl : ∀ i,t+2≤(L i).card)
    (hm : ∀ j,t+2≤(M j).card) (hn : ∀ i j,t+1≤(N i j).card)
    (short : ∀ i,(univ.filter (fun j => (N i j).card<t+2)).card≤1) :
    ∃ w : Coloring L M N,(∀ j,w.b j ≠ c j ∧ w.b j ≠ prev j) ∧ ∀ i j,w.e i j ≠ c j := by
  let V := fun j => ((M j).erase (c j)).erase (prev j)
  let E := fun i j => (N i j).erase (c j)
  have room (j) : t≤(V j).card := by
    have := pred_card_le_card_erase (s:=M j) (a:=c j)
    have := pred_card_le_card_erase (s:=(M j).erase (c j)) (a:=prev j)
    have := hm j
    dsimp [V]
    omega
  have edges (i j) : t≤(E i j).card := by
    have := pred_card_le_card_erase (s:=N i j) (a:=c j)
    have := hn i j
    dsimp [E]
    omega
  obtain ⟨w⟩ := CGMNShortRows.short_per_row (by omega : t-1<t) L V E hl room edges
    (fun i => (card_le_card (residual_long N c i)).trans (short i))
  have vv (j) := mem_erase.mp (w.bm j)
  have ee (i j) := mem_erase.mp (w.em i j)
  exact ⟨{w with bm := fun j => (mem_erase.mp (vv j).2).2,em := fun i j => (ee i j).2},
    fun j => ⟨(mem_erase.mp (vv j).2).1,(vv j).1⟩,fun i j => (ee i j).1⟩

theorem independent_lists (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))
    (ind : CGMNExteriorStars.independent G R) (ht : 3≤t)
    (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ)
    (internalV : ∀ x y,t+2≤(L (.inl (x,y))).card) (externalV : ∀ x,(L (.inr x)).Nonempty)
    (internalE : ∀ (x : ↥R) i j,t+1≤(H (.inl (x,i,j))).card)
    (short : ∀ (x : ↥R) i,(univ.filter (fun j => (H (.inl (x,i,j))).card<t+2)).card≤1)
    (nonempty : ∀ e,(H (.inr e)).Nonempty)
    (room : ∀ (x : ↥(Rᶜ)) j,t+1≤(H (.inr (CGMNReplacement.portEdge G s (x.val,j)))).card) :
    Nonempty (Colors G s R L H) := by
  obtain ⟨q,c,vm,cm,out,star⟩ := CGMNExteriorStars.prepare G s R ind _ _ externalV nonempty room
  obtain ⟨w,term,ins,prev⟩ := CGMNPartialBlockJoin.join G s R L H q c (fun x prev =>
    block ht _ _ _ (fun j => c (CGMNReplacement.portEdge G s (x.val,j))) prev
      (fun i => internalV x (.inl i)) (fun j => internalV x (.inr j)) (internalE x) (short x))
  exact assemble G s R L H w q c vm cm (CGMNPartialListUpper.connector_ends G s R L H w q prev
    (fun e hf hs => ((ind e).elim hf hs).elim)) term ins out star

end MathPapers.Combinatorics.CGMNPartialShortBlocks
