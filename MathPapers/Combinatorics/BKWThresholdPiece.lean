import MathPapers.Combinatorics.BKWThresholdValentSlack

/-! Any nonempty minimum-support-degree-two subset seeds a bipartite degree-list component. -/
namespace MathPapers.Combinatorics.BKWThresholdPiece
open Finset BKWCut BKWShannon BKWVertexGraph BKWCoreSets BKWVariableLists
  BKWVertexPaint BKWTotalColoring BKWThresholdDrop BKWThresholdPalette
variable {n m : ℕ}

def Circuit (G : Multi n m) (S : Nodes n) := ∃ T ⊆ S, T.Nonempty ∧ minTwo G T

theorem to_paint (G : Multi n m) (L : Input n ℕ) (S : Nodes n) (ok : Can G L S) :
    ∃ p, valid G S L p := by
  obtain ⟨f,mem,proper⟩ := ok
  refine ⟨Vector.ofFn (fun x => some (f x)),?_,?_⟩
  · intro x hx; simpa [Vector.get] using mem x hx
  · intro x hx y hy rel; simpa [Vector.get] using proper x hx y hy rel

theorem cycle (G : Multi n m) (bp : Bip G) (L : Input n ℕ) (S : Nodes n)
    (con : connected G S) (large : sufficient G S L) (circ : Circuit G S) :
    ∃ p, valid G S L p := by
  obtain ⟨T,sub,⟨x,hx⟩,two⟩ := circ
  let A := S \ T
  have reducible := exterior_reducible G con L large (B := T) ⟨x,hx,sub hx⟩
  let p := drain G L A.card A
  have old : valid G A L p := drain_correct G L _ _ le_rfl reducible
  have partition : S \ A = T := by
    ext y
    simp [A]
    exact fun h => sub h
  have room := residual_budget G S A L p sdiff_subset large
  rw [partition] at room
  have ok := degree_lists G (residual G A L p) T bp
    (fun y hy => max_le ((two y hy).trans (room y hy)) (room y hy))
  obtain ⟨q,hq⟩ := to_paint G _ _ ok
  have all := merge_valid G _ _ _ _ _ old hq
  have eq : A ∪ T = S := sdiff_union_of_subset sub
  rw [eq] at all
  exact ⟨_,all⟩

theorem piece (G : Multi n m) (bp : Bip G) (L : Input n ℕ) (S : Nodes n)
    (con : connected G S) (large : sufficient G S L)
    (ok : (∃ x ∈ S, (nbr G S x).card < (pal L x).card) ∨ Circuit G S) :
    ∃ p, valid G S L p := by
  rcases ok with slack|circ
  · exact ⟨_,drain_correct G L _ _ le_rfl (slack_reducible G con L large slack)⟩
  · exact cycle G bp L S con large circ

theorem glue (G : Multi n m) (L : Input n ℕ) (S : Nodes n)
    (each : ∀ x ∈ S, ∃ p, valid G (component G S x) L p) : ∃ p, valid G S L p := by
  classical
  have pick (T : Nodes n) : ∃ p, (∃ x ∈ S, T = component G S x) → valid G T L p := by
    by_cases h : ∃ x ∈ S, T = component G S x
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨p,hp⟩ := each x hx
      exact ⟨p,fun _ => hp⟩
    · exact ⟨Vector.replicate n none,fun t => (h t).elim⟩
  choose p good using pick
  refine ⟨Vector.ofFn fun x => (p (component G S x)).get x,?_,?_⟩
  · intro x hx
    simpa [Vector.get] using (good _ ⟨x,hx,rfl⟩).1 x (component_spec G S hx).1
  · intro x hx y hy rel
    have h := component_spec G S hx
    have mem := h.2.2 x h.1 y hy rel
    simpa [Vector.get,component_eq_of_mem G hx mem] using (good _ ⟨x,hx,rfl⟩).2 x h.1 y mem rel

end MathPapers.Combinatorics.BKWThresholdPiece
