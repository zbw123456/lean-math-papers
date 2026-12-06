import MathPapers.Combinatorics.PlaneFourColorBridge
import MathPapers.Examples.PlanarColorSigns

open MathPapers.Combinatorics.PlaneFourColorBridge MathPapers.Examples.PlanarColorSigns

namespace MathPapers.Examples.PlaneFourColorDomain

/-- A surjective orbit-invariant label gives a lower bound for the number of cycles. -/
private theorem card_le_cycles_of_label {D L : Type*} [Finite D] (p : Equiv.Perm D) (label : D → L)
    (step : ∀ d, label (p d) = label d) (onto : Function.Surjective label) :
    Nat.card L ≤ cycles p := by
  let read : Quotient (Equiv.Perm.SameCycle.setoid p) → L := Quotient.lift label (by
    intro a b hab
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := p) hab
    clear hab
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, step, ih])
  apply Nat.card_le_card_of_surjective read
  intro l
  obtain ⟨d,rfl⟩ := onto l
  exact ⟨Quotient.mk _ d, rfl⟩

private abbrev tetraDartMap := asDartMap tetraMap

private theorem tetra_components_le_one : components tetraDartMap ≤ 1 := by
  let S : Setoid (Fin 4 × Fin 3) := ⟨Relation.EqvGen (linked tetraDartMap), Relation.EqvGen.is_equivalence _⟩
  suffices hs : Subsingleton (Quotient S) by
    change Nat.card (Quotient S) ≤ 1
    letI := hs
    exact (Nat.card_of_subsingleton (Quotient.mk S (0,0))).le
  let R := Relation.EqvGen (linked tetraDartMap)
  have rot (d : Fin 4 × Fin 3) (n : ℕ) : R d ((tetraDartMap.node ^ n) d) := by
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ ih (.rel _ _ (Or.inr (Or.inl rfl)))
  let start : Fin 4 × Fin 3 := (0,0)
  -- Two rotations and at most one edge crossing reach any of the twelve darts.
  have covers : ∀ t : Fin 4 × Fin 3, ∃ i : Fin 3, ∃ b : Bool, ∃ j : Fin 3,
      (tetraDartMap.node ^ j.val) (if b then tetraDartMap.edge ((tetraDartMap.node ^ i.val) start) else (tetraDartMap.node ^ i.val) start) = t := by
    decide
  have reach (d : Fin 4 × Fin 3) : R start d := by
    obtain ⟨i,b,j,rfl⟩ := covers d
    apply Relation.EqvGen.trans _ _ _ (rot start i.val)
    cases b
    · exact rot _ _
    · exact Relation.EqvGen.trans _ _ _ (.rel _ _ (Or.inl rfl)) (rot _ _)
  constructor
  intro a b
  induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
      exact Quotient.sound (Relation.EqvGen.trans _ _ _ (.symm _ _ (reach x)) (reach y))

/-- The rotation of the tetrahedron has genus zero independently of any colouring. -/
theorem tetra_spherical : dartGenus (asDartMap tetraMap) = 0 := by
  have e := card_le_cycles_of_label tetraDartMap.edge (fun d => tetraStar d.1 d.2) (by decide) (by decide)
  have v := card_le_cycles_of_label tetraDartMap.node Prod.fst (by decide) (fun x => ⟨(x,0),rfl⟩)
  have f := card_le_cycles_of_label tetraDartMap.face tetraFace (by decide) (by decide)
  have nd : Nat.card (Fin 4 × Fin 3) = 12 := by simp
  have ed : Nat.card (Fin 6) = 6 := by simp
  have vd : Nat.card (Fin 4) = 4 := by simp
  rw [ed] at e
  rw [vd] at v f
  have hc := tetra_components_le_one
  change (2 * components tetraDartMap + Nat.card (Fin 4 × Fin 3) -
    (cycles tetraDartMap.edge + (cycles tetraDartMap.node + cycles tetraDartMap.face))) / 2 = 0
  rw [nd]
  omega

/-- Deleting a vertex of the tetrahedron leaves a connected triangle. -/
theorem tetra_vertex_deletion (v : Fin 4) :
    ((primalGraph tetraMap tetraStar_injective).induce {w | w ≠ v}).Connected := by
  have adj : ∀ x y : Fin 4, x ≠ y → ∃ e : Fin 6, ∃ b : Bool,
      (tetraMap.ends (e,b)).1 = x ∧ (tetraMap.ends (e,!b)).1 = y := by decide
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨v+1, by simp⟩⟩
  · intro x y
    by_cases h : x = y
    · exact h ▸ SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (adj x.val y.val (fun he => h (Subtype.ext he)))

end MathPapers.Examples.PlaneFourColorDomain
