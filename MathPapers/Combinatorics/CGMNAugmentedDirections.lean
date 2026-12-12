import MathPapers.Combinatorics.CGMNCliqueRankTransport
import MathPapers.Combinatorics.CGMNLemmaEight

/-! The orientation proof of CGMN, Proposition 12 and Lemma 8, pp. 7–9.
Here t = r+1, and each conflict of the augmented total graph is assigned to its clique. -/
namespace MathPapers.Combinatorics.CGMNAugmentedDirections

open Finset CGMNRankProfile CGMNCliqueRankTransport CGMNParity
variable {r : ℕ}

theorem node_injective (c : Clique r) : Function.Injective (node c) := by
  rcases c with i | j | ⟨i,j⟩
  · rintro (x | b) (y | d) h
    · exact congrArg Sum.inl (by simpa [node] using h)
    · cases d <;> simp [node] at h
    · cases b <;> simp [node] at h
    · cases b <;> cases d <;> simp_all [node]
  · rintro (x | ⟨⟩) (y | ⟨⟩) h <;> simp_all [node]
  · intro x y h
    cases x <;> cases y <;> simp_all [node]

def embed (c : Clique r) : Slot c ↪ Vertex r := ⟨node c,node_injective c⟩

/-- Identify the clique from two different incident vertices of the augmented total graph. -/
def owner : Vertex r → Vertex r → Option (Clique r)
  | .inl i, .inr (.inr (.inl j)) => some (cross i j)
  | .inr (.inr (.inl j)), .inl i => some (cross i j)
  | .inl i, _ | _, .inl i => some (row i)
  | .inr (.inl i), _ | _, .inr (.inl i) => some (row i)
  | .inr (.inr (.inl j)), _ | _, .inr (.inr (.inl j)) => some (col j)
  | .inr (.inr (.inr (i,j))), .inr (.inr (.inr (i',_))) =>
    if i=i' then some (row i) else some (col j)

theorem owner_nodes (c : Clique r) {x y : Slot c} (ne : x ≠ y) :
    owner (node c x) (node c y) = some c := by
  rcases c with i | j | ⟨i,j⟩
  · rcases x with x | b <;> rcases y with y | d
    · simp [owner,node]
    · cases d <;> rfl
    · cases b <;> rfl
    · cases b <;> cases d <;> simp_all [owner,node]
  · rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
    · have h : x ≠ y := fun e => ne (congrArg Sum.inl e)
      simp [owner,node,h]
    · rfl
    · rfl
    · exact (ne rfl).elim
  · cases x <;> cases y <;> simp_all [owner,node]

theorem clique_partition : linearSystem (@embed r) := by
  intro i j x y z w ne first second
  have neq : z ≠ w := fun eq => ne ((embed i).injective (first.trans ((congrArg (embed j) eq).trans second.symm)))
  exact Option.some.inj ((owner_nodes i ne).symm.trans
    ((congrArg₂ owner first second).trans (owner_nodes j neq)))

noncomputable def rankEquiv (c : Clique r) : Slot c ≃ Fin (Fintype.card (Slot c)) :=
  Equiv.ofBijective _ (rank_bijective c)

noncomputable def indices (r : ℕ) := (Fintype.equivFin (Clique r)).symm

noncomputable def vertices (r : ℕ) := Fintype.equivFin (Vertex r)

def prescribed : Vertex r → ℕ
  | .inl _ => r+2
  | .inr (.inl _) => r+1
  | .inr (.inr (.inl _)) => r
  | .inr (.inr (.inr (i,j))) => r + JanssenRectangle.high i j

theorem canonical_outdegrees (r : ℕ) :
    totalDegree (numberedNode (indices r) (vertices r) rankEquiv embed)
      (asDraw (indices r) rankEquiv (canonical r)) = fun w => prescribed ((vertices r).symm w) := by
  funext w
  obtain ⟨v,rfl⟩ := (vertices r).surjective w
  rw [draw_total,Equiv.symm_apply_apply]
  obtain ⟨ha,hu,hb,he⟩ := @CGMNUniqueOrder.canonical_scores r
  rcases v with i | i | j | ⟨i,j⟩
  · exact ha i
  · exact hu i
  · exact hb j
  · exact he i j

theorem proposition_12 (r : ℕ) :
    ∃! d : Family (widths (K:=Slot) (indices r)),
      totalDegree (numberedNode (indices r) (vertices r) rankEquiv embed) d =
        (fun w => prescribed ((vertices r).symm w)) ∧ transitive d := by
  rw [← canonical_outdegrees]
  exact unique_orientation (indices r) (vertices r) rankEquiv embed (canonical r) CGMNUniqueOrder.proposition_12

theorem profile_coloring (L : Fin r → Finset ℕ) (M : Fin (r+1) → Finset ℕ)
    (N : Fin r → Fin (r+1) → Finset ℕ) (hl : ∀ i, r+3 ≤ (L i).card)
    (hm : ∀ j, r+1 ≤ (M j).card) (hn : ∀ i j, r+1+JanssenRectangle.high i j ≤ (N i j).card) :
    Nonempty (CompleteTotalLists.Coloring L M N) := by
  let lists := CGMNLemmaEight.augmentedLists L M N
  obtain ⟨ha,hu,hb,he⟩ := @CGMNUniqueOrder.canonical_scores r
  have large (v : Vertex r) : score (canonical r) v < (lists v).card := by
    rcases v with i | i | j | ⟨i,j⟩
    · change score (canonical r) (A i) < (L i).card
      rw [ha]; exact hl i
    · change score (canonical r) (U i) < (range (r+2)).card
      rw [hu,card_range]; omega
    · change score (canonical r) (B j) < (M j).card
      rw [hb]; exact hm j
    · change score (canonical r) (E i j) < (N i j).card
      rw [he]; have := hn i j; omega
  obtain ⟨c,mem,inj⟩ := CGMNCliqueRankTransport.choose (indices r) (vertices r) rankEquiv embed
    clique_partition (canonical r) (by rw [canonical_outdegrees]; exact proposition_12 r) lists large
  exact CGMNLemmaEight.read_rectangle L M N c mem inj

theorem lemma_8 (t : ℕ) (ht : 3 ≤ t) (L : Fin (t-1) → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin (t-1) → Fin t → Finset ℕ) (hl : ∀ i, t+2 ≤ (L i).card)
    (hm : ∀ j, t ≤ (M j).card) (hn : ∀ i j, t+1 ≤ (N i j).card) :
    Nonempty (CompleteTotalLists.Coloring L M N) := by
  cases t with
  | zero => omega
  | succ r =>
    apply profile_coloring L M N hl hm
    intro i j
    have := hn i j
    unfold JanssenRectangle.high
    split <;> omega

end MathPapers.Combinatorics.CGMNAugmentedDirections
