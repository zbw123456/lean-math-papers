import MathPapers.Combinatorics.AlonTarsi

/-! # From the Fleischner–Stiebitz parity congruence to both minima in Alon 7.3 -/

open MathPapers.Combinatorics.AlonTarsi

namespace MathPapers.Combinatorics.CycleTriangleColoring

variable {V E : Type*}

def Proper (G : SimpleGraph V) (c : V → ℤ) : Prop := ∀ u v, G.Adj u v → c u ≠ c v

def WithPalette (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Finset ℤ, P.card = k ∧ ∃ c : V → ℤ, (∀ v, c v ∈ P) ∧ Proper G c

def FromLists (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℤ, (∀ v, (L v).card = k) → ∃ c : V → ℤ, (∀ v, c v ∈ L v) ∧ Proper G c

theorem palette_of_lists {G : SimpleGraph V} {k : ℕ} (h : FromLists G k) : WithPalette G k := by
  let P := (Finset.range k).image (fun x : ℕ => (x : ℤ))
  have hc : P.card = k := (Finset.card_image_of_injective _ Nat.cast_injective).trans (Finset.card_range k)
  exact ⟨P, hc, h (fun _ => P) (fun _ => hc)⟩

theorem triangle_palette_lower {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    {k : ℕ} (h : WithPalette G k) : 3 ≤ k := by
  obtain ⟨P, rfl, c, hc, hp⟩ := h
  have huv' := hp u v huv
  have hvw' := hp v w hvw
  have huw' := (hp w u hwu).symm
  have hcard : ({c u, c v, c w} : Finset ℤ).card = 3 := by simp [huv', hvw', huw']
  rw [← hcard]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> exact hc _

/-- The final implication of the proof, stated for any orientation with the
required outdegree, parity and triangle witnesses. -/
theorem three_minima_of_parity [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : Orientation V E) (hout : ∀ v, endpointCount D.tail Finset.univ v ≤ 2)
    (hne : evenCount D ≠ oddCount D)
    {u v w : V} (huv : (underlying D).Adj u v) (hvw : (underlying D).Adj v w)
    (hwu : (underlying D).Adj w u) :
    IsLeast {k | WithPalette (underlying D) k} 3 ∧ IsLeast {k | FromLists (underlying D) k} 3 := by
  have hlist : FromLists (underlying D) 3 := by
    intro L hL
    exact list_coloring D hne L fun v => by rw [hL]; exact (hout v).trans_lt (by decide)
  have hlo := @triangle_palette_lower _ _ _ _ _ huv hvw hwu
  exact ⟨⟨palette_of_lists hlist, fun k hk => hlo hk⟩,
    ⟨hlist, fun k hk => hlo (palette_of_lists hk)⟩⟩

/-- Separate labels for the spanning cycle arcs and all the triangle arcs. -/
def cyclicOrientation {n : ℕ} (T : V ≃ Fin n × Fin 3) (next : V → V) (hn : ∀ v, v ≠ next v) :
    Orientation V (V ⊕ (Fin n × Fin 3)) where
  tail := Sum.elim id T.symm
  head := Sum.elim next (fun j => T.symm (j.1, j.2 + 1))
  loopless := by
    rintro (v | ⟨i,j⟩)
    · exact hn v
    · simp

theorem cyclic_outdegree [Fintype V] [DecidableEq V] {n : ℕ}
    (T : V ≃ Fin n × Fin 3) (next : V → V) (hn : ∀ v, v ≠ next v) (v : V) :
    endpointCount (cyclicOrientation T next hn).tail Finset.univ v = 2 := by
  rw [← exponentVector_apply]
  simp only [exponentVector, Fintype.sum_sum_type, Finsupp.add_apply, Finsupp.finset_sum_apply,
    cyclicOrientation, Sum.elim_inl, Sum.elim_inr, id_eq, Finsupp.single_apply]
  have h := T.symm.sum_comp (fun x : V => if x = v then 1 else 0)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h ⊢
  omega

/-- The unfactored, indexed polynomial premise has exactly one occurrence for each
cycle arc and one for each triangle arc, as in the Fleischner–Stiebitz parity input. -/
theorem cycle_triangle_reduction [Fintype V] [DecidableEq V] {n : ℕ}
    (hnonempty : 0 < n) (T : V ≃ Fin n × Fin 3) (next : V → V) (hn : ∀ v, v ≠ next v)
    (hcoeff : MvPolynomial.coeff (∑ v : V, Finsupp.single v 2)
      (∏ a : V ⊕ (Fin n × Fin 3), (MvPolynomial.X (Sum.elim id T.symm a) -
        MvPolynomial.X (Sum.elim next (fun j => T.symm (j.1, j.2 + 1)) a)) : MvPolynomial V ℤ) ≠ 0) :
    let G := underlying (cyclicOrientation T next hn)
    IsLeast {k | WithPalette G k} 3 ∧ IsLeast {k | FromLists G k} 3 := by
  let D := cyclicOrientation T next hn
  have hexp : exponentVector D.tail Finset.univ = ∑ v : V, Finsupp.single v 2 := by
    ext v
    simp [exponentVector_apply, D, cyclic_outdegree, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hne : evenCount D ≠ oddCount D := by
    intro h
    apply hcoeff
    change MvPolynomial.coeff _ (orientationPolynomial D) = 0
    rw [← hexp, orientation_coefficient, h, sub_self]
  let i : Fin n := ⟨0, hnonempty⟩
  have edge (j : Fin 3) : (underlying D).Adj (T.symm (i, j)) (T.symm (i, j + 1)) :=
    ⟨Sum.inr (i, j), Or.inl ⟨rfl, rfl⟩⟩
  exact three_minima_of_parity D (fun v => (cyclic_outdegree T next hn v).le) hne (edge 0) (edge 1) (edge 2)

end MathPapers.Combinatorics.CycleTriangleColoring
