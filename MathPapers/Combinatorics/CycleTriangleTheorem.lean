import MathPapers.Combinatorics.CycleTriangleColoring
import ErdosProblems.Erdos842.SurvivorFibres

/-! # Alon's Theorem 7.3 on the union of a spanning cycle and disjoint triangles

The parity calculation uses the indexed occurrence proof from the Petrov formalization.
The coloring step uses our Theorem 7.2. Cycle edges and triangle edges may coincide.
-/

open MathPapers.Combinatorics.AlonTarsi MathPapers.Combinatorics.CycleTriangleColoring
open Erdos842

namespace MathPapers.Combinatorics.AlonCycleTriangle

/-- For a positive number of triangles the central signed count is 2 modulo 4. -/
theorem coefficient_mod_four {n : ℕ} (hn : 0 < n) (T : Fin (3 * n) ≃ Fin n × Fin 3) :
    MvPolynomial.coeff (canonicalIndexedArcs n T).centralExponent
      (canonicalIndexedArcs n T).polynomial ≡ 2 [ZMOD 4] :=
  Coefficient.canonicalCoeff_modEq_two_of_goodChord_fibres hn T
    (fun _ h => SurvivorFibres.canonicalChordKey_mem_good hn T h)
    (fun k h => SurvivorFibres.canonicalChordKey_fibre_card_eq_two hn T k h)

theorem cycle_loopless {m : ℕ} (hm : 1 < m) (u : Fin m) : u ≠ finCyclicSucc m u := by
  cases m with
  | zero => omega
  | succ m =>
    change u ≠ u + 1
    intro h
    have hone : (0 : Fin (m + 1)) = 1 := add_left_cancel (a := u) (by simpa using h)
    have hv := congrArg Fin.val hone
    simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hm] at hv
    omega

/-- Position along the spanning cycle indexes vertices. The separate equivalence gives
their triangle number and their position in that triangle. -/
def canonicalGraph {n : ℕ} (hn : 0 < n) (T : Fin (3 * n) ≃ Fin n × Fin 3) :
    SimpleGraph (Fin (3 * n)) :=
  underlying (cyclicOrientation T (finCyclicSucc _) (cycle_loopless (by omega)))

/-- Vertices are joined when they are consecutive in either direction on the cycle,
or when they are distinct and belong to the same triangle. -/
theorem canonical_adj {n : ℕ} (hn : 0 < n) (T : Fin (3 * n) ≃ Fin n × Fin 3)
    (u v : Fin (3 * n)) :
    (canonicalGraph hn T).Adj u v ↔ finCyclicSucc _ u = v ∨ finCyclicSucc _ v = u ∨
      (T u).1 = (T v).1 ∧ u ≠ v := by
  constructor
  · rintro ⟨i | ⟨i,j⟩, h⟩
    · change (i = u ∧ finCyclicSucc _ i = v) ∨ (i = v ∧ finCyclicSucc _ i = u) at h
      rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · change (T.symm (i,j) = u ∧ T.symm (i,j+1) = v) ∨
        (T.symm (i,j) = v ∧ T.symm (i,j+1) = u) at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> right <;> right <;> simp
  · rintro (h | h | ⟨hfirst, hne⟩)
    · exact ⟨Sum.inl u, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨Sum.inl v, Or.inr ⟨rfl, h⟩⟩
    · rcases eU : T u with ⟨i,j⟩
      rcases eV : T v with ⟨i',j'⟩
      simp only [eU, eV] at hfirst
      subst i'
      have hj : j ≠ j' := by
        rintro rfl
        exact hne (T.injective (eU.trans eV.symm))
      have cycle3 : ∀ j j' : Fin 3, j ≠ j' → j+1 = j' ∨ j'+1 = j := by decide
      rcases cycle3 j j' hj with h | h
      · refine ⟨Sum.inr (i,j), Or.inl ⟨T.symm_apply_eq.mpr eU.symm, ?_⟩⟩
        change T.symm (i,j+1) = v
        exact T.symm_apply_eq.mpr (by rw [h,eV])
      · refine ⟨Sum.inr (i,j'), Or.inr ⟨T.symm_apply_eq.mpr eV.symm, ?_⟩⟩
        change T.symm (i,j'+1) = u
        exact T.symm_apply_eq.mpr (by rw [h,eU])

theorem canonical_minima {n : ℕ} (hn : 0 < n) (T : Fin (3 * n) ≃ Fin n × Fin 3) :
    IsLeast {k | WithPalette (canonicalGraph hn T) k} 3 ∧
      IsLeast {k | FromLists (canonicalGraph hn T) k} 3 := by
  apply cycle_triangle_reduction hn T (finCyclicSucc _) (cycle_loopless (by omega))
  have h := SurvivorFibres.canonicalCoeff_ne_zero n T
  convert h using 1
  congr 1
  apply Finset.prod_congr rfl
  rintro (i | q) _ <;> rfl

variable {V W : Type*}

theorem palette_pullback {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : V → W) (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (h : WithPalette H k) : WithPalette G k := by
  obtain ⟨P, hP, c, hc, hp⟩ := h
  exact ⟨P, hP, c ∘ f, fun v => hc (f v), fun u v huv => hp _ _ (hf _ _ huv)⟩

theorem lists_pullback {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : V ≃ W) (he : ∀ u v, G.Adj u v → H.Adj (e u) (e v))
    (h : FromLists H k) : FromLists G k := by
  intro L hL
  obtain ⟨c, hc, hp⟩ := h (L ∘ e.symm) fun v => hL _
  exact ⟨c ∘ e, fun v => by simpa using hc (e v), fun u v huv => hp _ _ (he _ _ huv)⟩

/-- The ordinary and list chromatic numbers are both exactly three. The equivalence
`cycleOrder` identifies the actual vertices with their positions on the spanning cycle. -/
theorem theorem_7_3 {n : ℕ} (hn : 0 < n) (G : SimpleGraph V)
    (cycleOrder : V ≃ Fin (3 * n)) (triangles : V ≃ Fin n × Fin 3)
    (hG : ∀ u v, G.Adj u v ↔
      finCyclicSucc _ (cycleOrder u) = cycleOrder v ∨ finCyclicSucc _ (cycleOrder v) = cycleOrder u ∨
      (triangles u).1 = (triangles v).1 ∧ u ≠ v) :
    IsLeast {k | WithPalette G k} 3 ∧ IsLeast {k | FromLists G k} 3 := by
  let H := canonicalGraph hn (cycleOrder.symm.trans triangles)
  have he (u v : V) : G.Adj u v ↔ H.Adj (cycleOrder u) (cycleOrder v) := by
    simpa [H, canonical_adj] using hG u v
  have hf (u v : V) : G.Adj u v → H.Adj (cycleOrder u) (cycleOrder v) := (he u v).1
  have hr (u v : Fin (3 * n)) : H.Adj u v → G.Adj (cycleOrder.symm u) (cycleOrder.symm v) := by
    simpa only [Equiv.apply_symm_apply] using (he (cycleOrder.symm u) (cycleOrder.symm v)).2
  obtain ⟨hp, hl⟩ := canonical_minima hn (cycleOrder.symm.trans triangles)
  exact ⟨⟨palette_pullback _ hf hp.1, fun k hk => hp.2 (palette_pullback _ hr hk)⟩,
    ⟨lists_pullback _ hf hl.1, fun k hk => hl.2 (lists_pullback _ hr hk)⟩⟩

/-- Finite lists may use colors from an arbitrary type. Only the union of the given
lists needs to be encoded into the integers used in Theorem 7.2. -/
theorem arbitrary_lists {α : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hl : FromLists G k) (L : V → Finset α) (hL : ∀ v, (L v).card = k) :
    ∃ c : V → α, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  let U := Finset.univ.biUnion L
  have memU (v : V) {a : α} (ha : a ∈ L v) : a ∈ U :=
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ha⟩
  let encode (a : U) : ℤ := ((Fintype.equivFin U a).val : ℤ)
  have hinj : Function.Injective encode :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin U).injective)
  let mapList (v : V) (a : ↥(L v)) := encode ⟨a.val, memU v a.property⟩
  let L' (v : V) : Finset ℤ := (L v).attach.image (mapList v)
  have hcard (v : V) : (L' v).card = k := by
    have h : Function.Injective (mapList v) := fun a b he =>
      Subtype.ext (congrArg (fun a : U => a.val) (hinj he))
    rw [show (L' v).card = _ from Finset.card_image_of_injective _ h,
      Finset.card_attach, hL]
  obtain ⟨f, hf, hp⟩ := hl L' hcard
  have pick (v : V) : ∃ a : ↥(L v), mapList v a = f v := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hf v)
    exact ⟨a, ha⟩
  choose c hc using pick
  refine ⟨fun v => (c v).val, fun v => (c v).property, ?_⟩
  intro u v huv he
  apply hp _ _ huv
  rw [← hc u, ← hc v]
  exact congrArg encode (Subtype.ext he)

theorem theorem_7_3_lists {α : Type*} {n : ℕ} (hn : 0 < n) (G : SimpleGraph V)
    (cycleOrder : V ≃ Fin (3 * n)) (triangles : V ≃ Fin n × Fin 3)
    (hG : ∀ u v, G.Adj u v ↔
      finCyclicSucc _ (cycleOrder u) = cycleOrder v ∨ finCyclicSucc _ (cycleOrder v) = cycleOrder u ∨
      (triangles u).1 = (triangles v).1 ∧ u ≠ v)
    (L : V → Finset α) (hL : ∀ v, (L v).card = 3) :
    ∃ c : V → α, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  letI := Fintype.ofEquiv _ cycleOrder.symm
  exact arbitrary_lists (theorem_7_3 hn G cycleOrder triangles hG).2.1 L hL

end MathPapers.Combinatorics.AlonCycleTriangle
