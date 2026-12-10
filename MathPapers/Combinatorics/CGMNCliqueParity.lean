import MathPapers.Combinatorics.CGMNCliqueDirections
import MathPapers.Combinatorics.CGMNParity

/-! CGMN, Lemma 10 and Corollary 11 on clique partitions of a graph. -/
namespace MathPapers.Combinatorics.CGMNCliqueParity

open Finset CGMNTournament CGMNParity CGMNCliqueDirections

variable {b n : ℕ} {k : Fin b → ℕ}

theorem flips_card (d : Family k) : (flips d).card = totalBackwards d := by
  let B : Finset (Σ i, Σ _ : Fin (k i), Fin (k i)) :=
    univ.sigma fun i => univ.sigma fun x => (Ioi x).filter fun y => (d i).arc x y = false
  have count : B.card = totalBackwards d := by simp [B,totalBackwards,backwards,card_sigma]
  rw [← count]
  apply card_bij (fun e _ => (⟨e.1,e.2.1,e.2.2.val⟩ : Σ i, Σ _ : Fin (k i), Fin (k i)))
  · rintro ⟨i,x,y,h⟩ he
    simpa [B,h] using (mem_flips _ _).mp he
  · rintro ⟨i,x,y,h⟩ _ ⟨j,u,w,h'⟩ _ eq
    cases eq
    rfl
  · rintro ⟨i,x,y⟩ he
    obtain ⟨h,wrong⟩ : x < y ∧ (d i).arc x y = false := by simpa [B] using he
    exact ⟨⟨i,x,y,h⟩,(mem_flips _ _).mpr wrong,rfl⟩

def disagreements (S R : Finset (Edge k)) := (S \ R) ∪ (R \ S)

theorem disagreement_parity (S R : Finset (Edge k)) :
    (disagreements S R).card % 2 = (S.card + R.card) % 2 := by
  have dis : Disjoint (S \ R) (R \ S) := disjoint_left.mpr fun x h h' =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [disagreements,card_union_of_disjoint dis]
  have h := card_sdiff_add_card_inter S R
  have h' := card_sdiff_add_card_inter R S
  rw [inter_comm R S] at h'
  omega

noncomputable def directions (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ)
    (R : Finset (Edge k)) (p : ℕ) (badOnly : Bool) : Finset (Finset (Edge k)) := by
  classical
  exact univ.filter fun S => (∀ v, CGMNOrientationParity.score (reference node) S v = ρ v) ∧
    (disagreements S R).card % 2 = p ∧ (badOnly = true → ¬transitive (fromFlips S))

theorem mem_directions (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ)
    (R S : Finset (Edge k)) (p : ℕ) (badOnly : Bool) :
    S ∈ directions node ρ R p badOnly ↔ totalDegree node (fromFlips S) = ρ ∧
      (S.card + R.card) % 2 = p ∧ (badOnly = true → ¬transitive (fromFlips S)) := by
  classical
  have degrees (v : Fin n) : CGMNOrientationParity.score (reference node) S v = totalDegree node (fromFlips S) v := by
    simpa [flips_fromFlips,totalDegree,profile] using score_eq node (fromFlips S) v
  simp [directions,degrees,disagreement_parity,funext_iff]

theorem reference_count (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ)
    (R : Finset (Edge k)) {p : ℕ} (hp : p < 2) (badOnly : Bool) :
    (directions node ρ R p badOnly).card =
      (if badOnly then nontransitive node ρ ((p + R.card) % 2) else
        orientations node ρ ((p + R.card) % 2)).card := by
  classical
  have par (d : Family k) :
      ((flips d).card + R.card) % 2 = p ↔ totalBackwards d % 2 = (p + R.card) % 2 := by
    rw [flips_card]
    omega
  have same (d : Family k) : flips d ∈ directions node ρ R p badOnly ↔
      d ∈ (if badOnly then nontransitive node ρ ((p + R.card) % 2) else
        orientations node ρ ((p + R.card) % 2)) := by
    cases badOnly <;> simp [mem_directions,fromFlips_flips,par,mem_nontransitive,mem_orientations,and_assoc]
  symm
  apply card_bij (fun d _ => flips d)
  · exact fun d hd => (same d).mpr hd
  · exact fun _ _ _ _ h => directionEquiv.injective h
  · exact fun S h => ⟨fromFlips S,(same _).mp (by rwa [flips_fromFlips]),flips_fromFlips S⟩

theorem lemma_10 (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ) (R : Finset (Edge k)) :
    (directions node ρ R 0 true).card = (directions node ρ R 1 true).card := by
  rw [reference_count node ρ R (by decide : 0 < 2),reference_count node ρ R (by decide : 1 < 2)]
  have h := CGMNParity.lemma_10 node ρ
  by_cases e : R.card % 2 = 0
  · simpa [e,show (1+R.card)%2=1 by omega] using h
  · simpa [show R.card % 2 = 1 by omega,show (1+R.card)%2=0 by omega] using h.symm

theorem orientation_gap (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ) (R : Finset (Edge k))
    (unique : ∃! d : Family k, totalDegree node d = ρ ∧ transitive d) :
    |((directions node ρ R 0 false).card : ℤ) - (directions node ρ R 1 false).card| = 1 := by
  rw [reference_count node ρ R (by decide : 0 < 2),reference_count node ρ R (by decide : 1 < 2)]
  have h := corollary_unique node ρ unique
  by_cases e : R.card % 2 = 0
  · simpa [e,show (1+R.card)%2=1 by omega] using h
  · rw [abs_sub_comm] at h
    simpa [show R.card % 2 = 1 by omega,show (1+R.card)%2=0 by omega] using h


open scoped Sym2

/-- Each unordered edge of the given graph occurs exactly once among all local clique edges. -/
structure Partition (G : SimpleGraph (Fin n)) (k : Fin b → ℕ) where
  node : ∀ i, Fin (k i) ↪ Fin n
  label : Edge k ≃ G.edgeSet
  endpoints : ∀ e, (label e).val = s(node e.1 e.2.1, node e.1 e.2.2.val)

theorem underlying_eq {G : SimpleGraph (Fin n)} (P : Partition G k) :
    AlonTarsi.underlying (reference P.node) = G := by
  ext u v
  constructor
  · rintro ⟨e,he⟩
    apply SimpleGraph.adj_iff_exists_edge_coe.mpr
    exact ⟨P.label e,(P.endpoints e).trans (Sym2.eq_iff.mpr he)⟩
  · intro h
    obtain ⟨edge,eq⟩ := SimpleGraph.adj_iff_exists_edge_coe.mp h
    let e := P.label.symm edge
    refine ⟨e,Sym2.eq_iff.mp ?_⟩
    exact (P.endpoints e).symm.trans (by simpa [e] using eq)

theorem canonical_counts (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ) :
    CGMNOrientationParity.even (reference node) (Finsupp.equivFunOnFinite.symm ρ) =
        (directions node ρ ∅ 0 false).card ∧
    CGMNOrientationParity.odd (reference node) (Finsupp.equivFunOnFinite.symm ρ) =
        (directions node ρ ∅ 1 false).card := by
  classical
  constructor <;> apply congrArg Finset.card <;> ext S <;>
    simp [CGMNOrientationParity.even,CGMNOrientationParity.odd,CGMNOrientationParity.fiber,
      directions,disagreements,Nat.even_iff,Nat.odd_iff,Finsupp.ext_iff]

/-- Every legal list assignment on the given simple graph has a proper coloring. -/
theorem corollary_11 {G : SimpleGraph (Fin n)} (P : Partition G k) (ρ : Fin n → ℕ)
    (unique : ∃! d : Family k, totalDegree P.node d = ρ ∧ transitive d)
    {Color : Type*} (L : Fin n → Finset Color) (sizes : ∀ v, ρ v < (L v).card) :
    ∃ c : Fin n → Color, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  have gap := orientation_gap P.node ρ ∅ unique
  obtain ⟨ev,od⟩ := canonical_counts P.node ρ
  have ne : CGMNOrientationParity.even (reference P.node) (Finsupp.equivFunOnFinite.symm ρ) ≠
      CGMNOrientationParity.odd (reference P.node) (Finsupp.equivFunOnFinite.symm ρ) := by
    intro same
    rw [ev,od] at same
    simp [same] at gap
  obtain ⟨c,lists,proper⟩ := CGMNOrientationParity.theorem_9 (reference P.node) _ ne L sizes
  exact ⟨c,lists,by rwa [underlying_eq P] at proper⟩

end MathPapers.Combinatorics.CGMNCliqueParity
