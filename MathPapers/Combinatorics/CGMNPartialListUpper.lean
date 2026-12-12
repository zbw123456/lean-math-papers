import MathPapers.Combinatorics.CGMNPartialBlockJoin
import MathPapers.Combinatorics.CGMNExteriorStars

/-! Any proper precolouring of the exterior and its connectors extends
over the blocks under Lemma 8's residual budgets. In particular an
independent unreplaced set gives a uniform list-total upper bound. -/
namespace MathPapers.Combinatorics.CGMNPartialListUpper
open Finset BKWCut CGMNPartialGlue CGMNPartialReplacement CGMNPartialBlockJoin
open BKWVariableLists BKWTotalColoring BKWSevenChoice
variable {b m t : ℕ} (G : Multi b m) (s : CGMNReplacement.Numbering G t) (R : Finset (Fin b))

theorem connector_ends (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ)
    (w : ∀ x,Block R L H x) (q : ↥(Rᶜ) → ℕ)
    (earlier : ∀ (x : ↥R) j,(other G s R x j).1∉R ∨ (other G s R x j).1<x.val →
      (w x).b j≠vertex R L H w q (CGMNPartialReplacement.attach R (other G s R x j)))
    (adj : ∀ e (hf : G.first.get e∉R) (hs : G.second.get e∉R),q ⟨_,mem_compl.mpr hf⟩ ≠ q ⟨_,mem_compl.mpr hs⟩)
    (e : Fin m) : vertex R L H w q (start G s R (.inr e)) ≠ vertex R L H w q (stop G s R (.inr e)) := by
  let f := CGMNReplacement.firstPort G s e
  let g := CGMNReplacement.secondPort G s e
  let val (p : CGMNReplacement.Port b t) := vertex R L H w q (CGMNPartialReplacement.attach R p)
  have out {p : CGMNReplacement.Port b t} (hp : p.1∈R)
      (next : (CGMNReplacement.mate G s p).1∉R ∨ (CGMNReplacement.mate G s p).1<p.1) :
      val p ≠ val (CGMNReplacement.mate G s p) := by
    change vertex R L H w q (CGMNPartialReplacement.attach R p) ≠ _
    rw [port_inside _ _ _ _ _ _ hp]
    exact earlier ⟨p.1,hp⟩ p.2 next
  change val f ≠ val g
  by_cases hf : f.1∈R
  · by_cases hg : g.1∈R
    · rcases lt_or_gt_of_ne (G.distinct e) with lt|lt
      · have opp := out (p:=g) hg (Or.inr (by simpa only [g,CGMNReplacement.mate_second] using lt))
        simpa only [g,CGMNReplacement.mate_second] using opp.symm
      · have opp := out (p:=f) hf (Or.inr (by simpa only [f,CGMNReplacement.mate_first] using lt))
        simpa only [f,CGMNReplacement.mate_first] using opp
    · have opp := out (p:=f) hf (Or.inl (by simpa only [f,CGMNReplacement.mate_first] using hg))
      simpa only [f,CGMNReplacement.mate_first] using opp
  · by_cases hg : g.1∈R
    · have opp := out (p:=g) hg (Or.inl (by simpa only [g,CGMNReplacement.mate_second] using hf))
      simpa only [g,CGMNReplacement.mate_second] using opp.symm
    · change vertex R L H w q (CGMNPartialReplacement.attach R f)≠vertex R L H w q (CGMNPartialReplacement.attach R g)
      rw [port_outside _ _ _ _ _ _ hf,port_outside _ _ _ _ _ _ hg]
      exact adj e hf hg

theorem extend (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ) (ht : 3≤t)
    (largeV : ∀ x i,t+2≤(L (.inl (x,i))).card)
    (largeE : ∀ (x : ↥R) i j,t+2≤(H (.inl (x,i,j))).card)
    (q : ↥(Rᶜ) → ℕ) (c : Fin m → ℕ) (vm : ∀ x,q x∈L (.inr x)) (cm : ∀ e,c e∈H (.inr e))
    (adj : ∀ e (hf : G.first.get e∉R) (hs : G.second.get e∉R),q ⟨_,mem_compl.mpr hf⟩ ≠ q ⟨_,mem_compl.mpr hs⟩)
    (outside : ∀ (x : ↥(Rᶜ)) e,incident G x.val e → c e≠q x)
    (star : ∀ (x : ↥(Rᶜ)) e f,incident G x.val e → incident G x.val f → c e=c f → e=f) :
    Nonempty (Colors G s R L H) := by
  obtain ⟨w,term,ins,prev⟩ := join G s R L H q c (fun x prev =>
    CGMNBlockUpper.colour_block ht _ _ _ (fun j => c (CGMNReplacement.portEdge G s (x.val,j))) prev
      (fun i => largeV x (.inl i)) (fun j => largeV x (.inr j)) (largeE x))
  exact assemble G s R L H w q c vm cm (connector_ends G s R L H w q prev adj) term ins outside star

theorem independent_lists (ind : CGMNExteriorStars.independent G R) (ht : 3≤t)
    (L : Vertex R t → Finset ℕ) (H : Edge R m t → Finset ℕ)
    (insideV : ∀ x i,t+2≤(L (.inl (x,i))).card) (outsideV : ∀ x,(L (.inr x)).Nonempty)
    (insideE : ∀ (x : ↥R) i j,t+2≤(H (.inl (x,i,j))).card)
    (nonempty : ∀ e,(H (.inr e)).Nonempty)
    (room : ∀ (x : ↥(Rᶜ)) j,t+1≤(H (.inr (CGMNReplacement.portEdge G s (x.val,j)))).card) :
    Nonempty (Colors G s R L H) := by
  obtain ⟨q,c,vm,cm,out,star⟩ := CGMNExteriorStars.prepare G s R ind _ _ outsideV nonempty room
  exact extend G s R L H ht insideV insideE q c vm cm
    (fun e hf hs => ((ind e).elim hf hs).elim) out star

theorem total (ind : CGMNExteriorStars.independent G R) (ht : 3≤t) : totalChoosable (graph G s R) (t+2) := by
  intro V E hv he
  let L : Vertex R t → Finset ℕ := atLists V
  let H : Edge R m t → Finset ℕ := atLists E
  have largeV (x) : t+2 ≤ (L x).card := hv _
  have largeE (e) : t+2 ≤ (H e).card := he _
  obtain ⟨z⟩ := independent_lists G s R ind ht L H (fun x i => largeV (.inl (x,i)))
    (fun x => card_pos.mp ((by omega : 0<t+2).trans_le (largeV (.inr x))))
    (fun x i j => largeE (.inl (x,i,j))) (fun e => card_pos.mp ((by omega : 0<t+2).trans_le (largeE (.inr e))))
    (fun x j => (Nat.le_succ (t+1)).trans (largeE (.inr (CGMNReplacement.portEdge G s (x.val,j)))))
  exact to_totalLegal G s R V E z

end MathPapers.Combinatorics.CGMNPartialListUpper
