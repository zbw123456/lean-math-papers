import MathPapers.Combinatorics.CGMNUniqueOrder
import MathPapers.Combinatorics.CompleteTotalLists

/-! Lemma 8 of arXiv:2611.37707v1, with the smaller and larger shores
receiving different list sizes. Restriction after padding proves the
mixed-budget BKW statement on all positive nonsquare rectangles. -/
namespace MathPapers.Combinatorics.CGMNLemmaEight

open Finset CGMNRankProfile CompleteTotalLists BKWCompleteBipartite BKWVariableLists
open BKWShannon BKWTotalColoring
variable {a t r : ℕ}

def augmentedLists (L : Fin r → Finset ℕ) (M : Fin (r+1) → Finset ℕ)
    (N : Fin r → Fin (r+1) → Finset ℕ) : Vertex r → Finset ℕ
  | .inl i => L i
  | .inr (.inl _) => range (r+2)
  | .inr (.inr (.inl j)) => M j
  | .inr (.inr (.inr (i,j))) => N i j

theorem augmented_profile (L : Fin r → Finset ℕ) (M : Fin (r+1) → Finset ℕ)
    (N : Fin r → Fin (r+1) → Finset ℕ) (hl : ∀ i, r+3 ≤ (L i).card)
    (hm : ∀ j, r+1 ≤ (M j).card) (hn : ∀ i j, r+1 + JanssenRectangle.high i j ≤ (N i j).card) :
    ∃ x : Vertex r → ℕ, (∀ v, x v ∈ augmentedLists L M N v) ∧
      ∀ c : Clique r, Function.Injective (fun s => x (node c s)) := by
  classical
  let lists := augmentedLists L M N
  let Z : Vertex r → Finset ℤ := fun v => (lists v).image (fun n : ℕ => (n : ℤ))
  have card (v) : (Z v).card = (lists v).card :=
    card_image_of_injective _ Nat.cast_injective
  obtain ⟨ha,hu,hb,he⟩ := @CGMNUniqueOrder.canonical_scores r
  have large (v) : score (canonical r) v < (Z v).card := by
    rw [card]
    rcases v with i | i | j | ⟨i,j⟩
    · change score (canonical r) (A i) < (L i).card
      rw [ha]; exact hl i
    · change score (canonical r) (U i) < (range (r+2)).card
      rw [hu,card_range]; omega
    · change score (canonical r) (B j) < (M j).card
      rw [hb]; exact hm j
    · change score (canonical r) (E i j) < (N i j).card
      rw [he]
      have h := hn i j
      omega
  obtain ⟨z,mem,inj⟩ := CliqueRankPolynomial.choose node rank Z (canonical r)
    CGMNUniqueOrder.proposition_12 large
  have recover (v) : (z v).toNat ∈ lists v ∧ ((z v).toNat : ℤ) = z v := by
    obtain ⟨n,hn,eq⟩ := mem_image.mp (mem v)
    rw [← eq]; simpa using hn
  refine ⟨fun v => (z v).toNat,fun v => (recover v).1,fun c s s' eq => inj c ?_⟩
  exact (recover _).2.symm.trans ((congrArg (fun n : ℕ => (n : ℤ)) eq).trans (recover _).2)

theorem augmented_coloring (L : Fin r → Finset ℕ) (M : Fin (r+1) → Finset ℕ)
    (N : Fin r → Fin (r+1) → Finset ℕ) (hl : ∀ i, r+3 ≤ (L i).card)
    (hm : ∀ j, r+1 ≤ (M j).card) (hn : ∀ i j, r+2 ≤ (N i j).card) :
    ∃ x : Vertex r → ℕ, (∀ v, x v ∈ augmentedLists L M N v) ∧
      ∀ c : Clique r, Function.Injective (fun s => x (node c s)) := by
  apply augmented_profile L M N hl hm
  intro i j
  have bound := hn i j
  unfold JanssenRectangle.high
  split <;> omega

theorem read_rectangle (L : Fin r → Finset ℕ) (M : Fin (r+1) → Finset ℕ)
    (N : Fin r → Fin (r+1) → Finset ℕ) (x : Vertex r → ℕ)
    (mem : ∀ v, x v ∈ augmentedLists L M N v)
    (inj : ∀ c : Clique r, Function.Injective (fun s => x (node c s))) :
    Nonempty (Coloring L M N) := by
  refine ⟨⟨fun i => x (A i),fun j => x (B j),fun i j => x (E i j),
    fun i => mem (A i),fun j => mem (B j),fun i j => mem (E i j),?_,?_,?_,?_,?_⟩⟩
  · intro i j h
    exact Bool.noConfusion (inj (cross i j) (a₁ := false) (a₂ := true) h)
  · intro i j h
    exact Sum.noConfusion (inj (row i) (a₁ := .inl j) (a₂ := .inr false) h)
  · intro i j h
    exact Sum.noConfusion (inj (col j) (a₁ := .inl i) (a₂ := .inr ()) h)
  · intro i j k h
    exact Sum.inl.inj (inj (row i) (a₁ := .inl j) (a₂ := .inl k) h)
  · intro j i k h
    exact Sum.inl.inj (inj (col j) (a₁ := .inl i) (a₂ := .inl k) h)

theorem profile_coloring (L : Fin r → Finset ℕ) (M : Fin (r+1) → Finset ℕ)
    (N : Fin r → Fin (r+1) → Finset ℕ) (hl : ∀ i, r+3 ≤ (L i).card)
    (hm : ∀ j, r+1 ≤ (M j).card) (hn : ∀ i j, r+1 + JanssenRectangle.high i j ≤ (N i j).card) :
    Nonempty (Coloring L M N) := by
  obtain ⟨x,mem,inj⟩ := augmented_profile L M N hl hm hn
  exact read_rectangle L M N x mem inj

theorem rectangle_coloring (L : Fin r → Finset ℕ) (M : Fin (r+1) → Finset ℕ)
    (N : Fin r → Fin (r+1) → Finset ℕ) (hl : ∀ i, r+3 ≤ (L i).card)
    (hm : ∀ j, r+1 ≤ (M j).card) (hn : ∀ i j, r+2 ≤ (N i j).card) :
    Nonempty (Coloring L M N) := by
  obtain ⟨x,mem,inj⟩ := augmented_coloring L M N hl hm hn
  exact read_rectangle L M N x mem inj

theorem lemma_8 (t : ℕ) (ht : 3 ≤ t) (L : Fin (t-1) → Finset ℕ) (M : Fin t → Finset ℕ)
    (N : Fin (t-1) → Fin t → Finset ℕ) (hl : ∀ i, t+2 ≤ (L i).card)
    (hm : ∀ j, t ≤ (M j).card) (hn : ∀ i j, t+1 ≤ (N i j).card) :
    Nonempty (Coloring L M N) := by
  cases t with
  | zero => omega
  | succ r => exact rectangle_coloring L M N hl hm hn

theorem lemma_8_total (t : ℕ) (ht : 3 ≤ t) (V : Input (t-1+t) ℕ) (E : Input ((t-1)*t) ℕ)
    (hl : ∀ i, t+2 ≤ (V.get (left t i)).toFinset.card)
    (hm : ∀ j, t ≤ (V.get (right (t-1) j)).toFinset.card)
    (hn : ∀ e, t+1 ≤ (E.get e).toFinset.card) :
    ∃ z, totalLegal (graph (t-1) t) V E z := by
  obtain ⟨w⟩ := lemma_8 t ht _ _ _ hl hm (fun i j => hn (edge i j))
  exact to_totalLegal V E w

theorem padded_rectangle (ha : 1 ≤ a) (hat : a < t)
    (L : Fin a → Finset ℕ) (M : Fin t → Finset ℕ) (N : Fin a → Fin t → Finset ℕ)
    (hl : ∀ i, t+2 ≤ (L i).card) (hm : ∀ j, t ≤ (M j).card)
    (hn : ∀ i j, t+1 ≤ (N i j).card) : Nonempty (Coloring L M N) := by
  let P := pad L (range (t+2)) (r := t-1)
  let Q := fun (i : Fin (t-1)) (j : Fin t) => pad (fun k => N k j) (range (t+1)) i
  have hP (i) : t+2 ≤ (P i).card := pad_large L _ hl i
  have hQ (i j) : t+1 ≤ (Q i j).card := pad_large _ _ (fun k => hn k j) i
  have big : Nonempty (Coloring P M Q) := by
    by_cases ht : 3 ≤ t
    · exact lemma_8 t ht P M Q hP hm hQ
    · obtain rfl : t = 2 := by omega
      exact rectangle_coloring (r := 1) P M Q hP hm hQ
  obtain ⟨w⟩ := big
  exact restrict_coloring (by omega : a ≤ t-1) L M N _ _ w

theorem maximum (ha : 1 ≤ a) (hat : a < t) : maxDegree (graph a t) = t := by
  refine le_antisymm (Finset.sup_le ?_) ?_
  · intro x _
    exact Fin.addCases (fun i => (MZNCompleteBipartite.left_degree i).le)
      (fun j => (MZNCompleteBipartite.right_degree j).le.trans hat.le) x
  · exact (MZNCompleteBipartite.left_degree (b := t) (⟨0,ha⟩ : Fin a)).ge.trans
      (BKWSectionSeven.degree_le_max _ _)

theorem conjecture_C_rectangular (ha : 1 ≤ a) (hat : a < t) :
    BKWSectionSevenQuestions.mixedChoosable (graph a t) (maxDegree (graph a t)+2)
      (maxDegree (graph a t)+1) := by
  rw [maximum ha hat]
  intro V E hv he
  obtain ⟨w⟩ := padded_rectangle ha hat _ _ _ (fun i => hv (left t i))
    (fun j => (Nat.le_add_right t 2).trans (hv (right a j))) (fun i j => he (edge i j))
  exact to_totalLegal V E w

end MathPapers.Combinatorics.CGMNLemmaEight
