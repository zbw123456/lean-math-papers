import MathPapers.Combinatorics.AlonTarsi
import Mathlib.Combinatorics.Hall.Finite

/-! # Applications of the Alon–Tarsi criterion

Balanced subgraphs of bipartite graphs have even size. Hall's theorem
orients an edge family with a prescribed upper bound on outdegree.
-/

open MathPapers.Combinatorics.AlonTarsi

namespace MathPapers.Combinatorics.ColoringApplications

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem bipartite_balance_even (D : Orientation V E) (side : V → Bool)
    (hcross : ∀ e, side (D.tail e) ≠ side (D.head e))
    {S : Finset E} (hS : S ∈ eulerianSubsets D) : Even S.card := by
  let left := Finset.univ.filter fun v => side v = true
  have balance : ∀ v, endpointCount D.head S v = endpointCount D.tail S v :=
    (Finset.mem_filter.mp hS).2
  have hb : (S.filter fun e => D.head e ∈ left).card = (S.filter fun e => D.tail e ∈ left).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter, ← Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.sum_congr rfl fun v _ => balance v
  have hcomp : (S.filter fun e => D.head e ∈ left) = S.filter (fun e => D.tail e ∉ left) := by
    ext e
    simp only [left, Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
    intro _
    have hne := hcross e
    cases ht : side (D.tail e) <;> cases hh : side (D.head e) <;> simp_all
  rw [hcomp] at hb
  have split := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun e => D.tail e ∈ left)
  exact ⟨_, split.symm.trans (congrArg (_ + ·) hb)⟩

omit [DecidableEq E] in
theorem bipartite_parity (D : Orientation V E) (side : V → Bool)
    (hcross : ∀ e, side (D.tail e) ≠ side (D.head e)) : evenCount D ≠ oddCount D := by
  have ho : oddCount D = 0 := by
    rw [oddCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S h
    exact (Nat.not_odd_iff_even.mpr (bipartite_balance_even D side hcross h))
  rw [ho, evenCount, Ne, Finset.card_eq_zero]
  apply Finset.Nonempty.ne_empty
  exact ⟨∅, by simp [eulerianSubsets, endpointCount]⟩

/-- The vertices touched by a family of labeled undirected edges. -/
def ends (a b : E → V) (S : Finset E) : Finset V := S.biUnion fun e => {a e, b e}

omit [Fintype V] [DecidableEq E] in
theorem orientation_of_sparse (a b : E → V) (hne : ∀ e, a e ≠ b e) (k : ℕ)
    (hd : ∀ S : Finset E, S.card ≤ (ends a b S).card * k) :
    ∃ D : Orientation V E, (∀ e, (D.tail e = a e ∧ D.head e = b e) ∨
        (D.tail e = b e ∧ D.head e = a e)) ∧ ∀ v, endpointCount D.tail Finset.univ v ≤ k := by
  classical
  let slots (e : E) := ({a e, b e} : Finset V) ×ˢ (Finset.univ : Finset (Fin k))
  have hall (S : Finset E) : S.card ≤ (S.biUnion slots).card := by
    have heq : S.biUnion slots = (ends a b S) ×ˢ Finset.univ := by
      ext p
      simp [slots, ends]
    simpa [heq] using hd S
  obtain ⟨f, hfi, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  have hm (e : E) : (f e).1 = a e ∨ (f e).1 = b e := by simpa [slots] using hmem e
  let D : Orientation V E := {
    tail := fun e => (f e).1
    head := fun e => if (f e).1 = a e then b e else a e
    loopless := by
      intro e
      split_ifs with h
      · simpa [h] using hne e
      · exact h }
  refine ⟨D, ?_, ?_⟩
  · intro e
    rcases hm e with h | h
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨h, if_neg (h ▸ (hne e).symm)⟩
  · intro v
    calc
      _ ≤ (Finset.univ : Finset (Fin k)).card := by
        apply Finset.card_le_card_of_injOn (fun e => (f e).2) (fun _ _ => Finset.mem_univ _)
        intro e he e' he' h
        exact hfi (Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp he').2.symm) h)
      _ = _ := by simp

/-- Density form of Alon–Tarsi [13], Theorem 3.2. -/
theorem sparse_bipartite_list_coloring (a b : E → V) (hne : ∀ e, a e ≠ b e)
    (side : V → Bool) (hcross : ∀ e, side (a e) ≠ side (b e))
    (k : ℕ) (hd : ∀ S : Finset E, S.card ≤ (ends a b S).card * k)
    (L : V → Finset ℤ) (hL : ∀ v, k < (L v).card) :
    ∃ c : V → ℤ, (∀ v, c v ∈ L v) ∧ ∀ e, c (a e) ≠ c (b e) := by
  obtain ⟨D, hD, hout⟩ := orientation_of_sparse a b hne k hd
  have hb : ∀ e, side (D.tail e) ≠ side (D.head e) := by
    intro e
    rcases hD e with h | h
    · simpa only [h.1, h.2] using hcross e
    · simpa only [h.1, h.2] using (hcross e).symm
  obtain ⟨c, hc, hproper⟩ := list_coloring D (bipartite_parity D side hb) L
    (fun v => (hout v).trans_lt (hL v))
  exact ⟨c, hc, fun e => hproper _ _ ⟨e, hD e⟩⟩

/-- Componentwise spherical face data for a leafless edge-supported subgraph.
The first two steps of a face cannot immediately retrace a single edge in
a simple leafless plane graph. The boundary sequence is read up to its length. -/
structure SphereFaces (a b : E → V) (S : Finset E) where
  faceCount : ℕ
  componentCount : ℕ
  length : Fin faceCount → ℕ
  corner : Fin faceCount → ℕ → V
  positive : ∀ f, 0 < length f
  closed : ∀ f, corner f (length f) = corner f 0
  step : ∀ f i, i < length f → ∃ e ∈ S,
    (a e = corner f i ∧ b e = corner f (i+1)) ∨ (b e = corner f i ∧ a e = corner f (i+1))
  noBacktrack : ∀ f, 2 ≤ length f → corner f 2 ≠ corner f 0
  incidence : ∑ f, length f = 2 * S.card
  euler : (ends a b S).card + faceCount = S.card + 2 * componentCount

/-- Finite data supplied by spherical embeddings of the leafless subgraphs.
Removing an edge preserves the supported vertices precisely when neither end is a leaf. -/
def HasSphereFaces (a b : E → V) : Prop :=
  ∀ S : Finset E, (∀ e ∈ S, ends a b (S.erase e) = ends a b S) → Nonempty (SphereFaces a b S)

omit [Fintype E] [Fintype V] [DecidableEq E] in
theorem face_length_ge_four {a b : E → V} {S : Finset E} (M : SphereFaces a b S)
    (side : V → Bool) (hb : ∀ e, side (a e) ≠ side (b e)) (f : Fin M.faceCount) : 4 ≤ M.length f := by
  have step (i : ℕ) (hi : i < M.length f) : side (M.corner f i) ≠ side (M.corner f (i+1)) := by
    obtain ⟨e, _, h | h⟩ := M.step f i hi
    · simpa only [← h.1, ← h.2] using hb e
    · simpa only [← h.1, ← h.2] using (hb e).symm
  have h0 := M.positive f
  have hc := M.closed f
  by_contra! hlt
  have cases : M.length f = 1 ∨ M.length f = 2 ∨ M.length f = 3 := by omega
  rcases cases with h | h | h
  · rw [h] at hc
    exact (step 0 (by omega)) (congrArg side hc.symm)
  · exact M.noBacktrack f (by omega) (h ▸ hc)
  · have s0 := step 0 (by omega)
    have s1 := step 1 (by omega)
    have s2 := step 2 (by omega)
    change side (M.corner f 2) ≠ side (M.corner f 3) at s2
    rw [h] at hc
    rw [hc] at s2
    cases e0 : side (M.corner f 0) <;> cases e1 : side (M.corner f 1) <;>
      cases e2 : side (M.corner f 2) <;> simp_all

omit [Fintype E] [Fintype V] in
theorem sphere_edge_bound (a b : E → V) (hmap : HasSphereFaces a b)
    (side : V → Bool) (hb : ∀ e, side (a e) ≠ side (b e)) (S : Finset E) :
    S.card ≤ (ends a b S).card * 2 := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases h : ∀ e ∈ S, ends a b (S.erase e) = ends a b S
  · obtain ⟨M⟩ := hmap S h
    have hlen := Finset.sum_le_sum (s := Finset.univ)
      (fun (f : Fin M.faceCount) _ => face_length_ge_four M side hb f)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, M.incidence] at hlen
    have he := M.euler
    omega
  · push_neg at h
    obtain ⟨e, he, hne⟩ := h
    have hsub : ends a b (S.erase e) ⊆ ends a b S := by
      intro v hv
      obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_of_mem_erase hi, hv⟩
    have hv := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hi := ih (S.erase e) (Finset.erase_ssubset he)
    have hc := Finset.card_erase_add_one he
    omega

/-- Alon 7.4 for a finite graph supplied with its spherical face data. -/
theorem theorem_7_4_of_sphere_faces (a b : E → V)
    (side : V → Bool) (hb : ∀ e, side (a e) ≠ side (b e)) (hmap : HasSphereFaces a b)
    (L : V → Finset ℤ) (hL : ∀ v, (L v).card = 3) :
    ∃ c : V → ℤ, (∀ v, c v ∈ L v) ∧ ∀ e, c (a e) ≠ c (b e) :=
  sparse_bipartite_list_coloring a b (fun e h => hb e (congrArg side h)) side hb 2
    (sphere_edge_bound a b hmap side hb) L (fun v => by rw [hL]; decide)

end MathPapers.Combinatorics.ColoringApplications
