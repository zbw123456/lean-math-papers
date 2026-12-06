import MathPapers.Combinatorics.HopfStiefel
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Alon's Theorem 5.1 on finite subsets of arbitrary prime-field vector spaces -/

open scoped Pointwise
open MathPapers.Combinatorics.AlonHopfStiefel

namespace MathPapers.Combinatorics.AlonVector

/-- An injective additive map preserves both input sizes and the size of their pointwise sum. -/
theorem transport_bound {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [DecidableEq V] [DecidableEq W] (p : ℕ) (f : V →+ W) (hf : Function.Injective f)
    (A B : Finset V) :
    (beta p (A.image f).card (B.image f).card ≤ (A.image f + B.image f).card) ↔
      beta p A.card B.card ≤ (A + B).card := by
  rw [← Finset.image_add, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hf]

/-- Identify a positive-dimensional finite space with the additive space of the
field of the same order. The zero space injects into the degree-one field. -/
theorem finite_field_model {p : ℕ} [Fact p.Prime] (W : Type*) [AddCommGroup W]
    [Module (ZMod p) W] [FiniteDimensional (ZMod p) W] :
    ∃ d > 0, ∃ f : W →ₗ[ZMod p] GaloisField p d, Function.Injective f := by
  let d := Module.finrank (ZMod p) W
  by_cases hd : d = 0
  · haveI : Subsingleton W := Module.finrank_zero_iff.mp hd
    exact ⟨1, by decide, 0, fun _ _ _ => Subsingleton.elim _ _⟩
  · let e : W ≃ₗ[ZMod p] GaloisField p d :=
      LinearEquiv.ofFinrankEq W (GaloisField p d) (GaloisField.finrank p hd).symm
    exact ⟨d, Nat.pos_of_ne_zero hd, e.toLinearMap, e.injective⟩

theorem finite_dimensional_bound {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] [FiniteDimensional (ZMod p) W] [DecidableEq W] (A B : Finset W) :
    beta p A.card B.card ≤ (A + B).card := by
  classical
  obtain ⟨d, _, f, hf⟩ := finite_field_model (p := p) W
  exact (transport_bound p f.toAddMonoidHom hf A B).mp (field_sum_bound _ _)

/-- Lift a finite subset of a submodule into its subtype, retaining its original image. -/
theorem lift_finset {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [DecidableEq V] (W : Submodule (ZMod p) V) (A : Finset V) (hA : ∀ x ∈ A, x ∈ W) :
    ∃ U : Finset W, U.image W.subtype.toAddMonoidHom = A := by
  classical
  refine ⟨A.subtype (· ∈ W), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_subtype.mp hu
  · intro hx
    exact Finset.mem_image.mpr ⟨⟨x, hA x hx⟩, Finset.mem_subtype.mpr hx, rfl⟩

/-- No dimension or finiteness hypothesis on the ambient space is needed. -/
theorem vector_space_sum_bound {p : ℕ} (hp : p.Prime) {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V] (A B : Finset V) :
    beta p A.card B.card ≤ (A + B).card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let W := Submodule.span (ZMod p) (↑(A ∪ B) : Set V)
  letI : FiniteDimensional (ZMod p) W := FiniteDimensional.span_finset (ZMod p) (A ∪ B)
  obtain ⟨U, hU⟩ := lift_finset W A (fun _ ha => Submodule.subset_span (Finset.mem_union_left B ha))
  obtain ⟨T, hT⟩ := lift_finset W B (fun _ hb => Submodule.subset_span (Finset.mem_union_right A hb))
  have h := (transport_bound p W.subtype.toAddMonoidHom Subtype.val_injective U T).mpr
    (finite_dimensional_bound U T)
  simpa only [hU, hT] using h

/-- Alon (1999), §5, Theorem 5.1, including the two nonempty hypotheses of the paper. -/
theorem theorem_5_1 {p : ℕ} (hp : p.Prime) {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V] (A B : Finset V) (_hA : A.Nonempty) (_hB : B.Nonempty) :
    beta p A.card B.card ≤ (A + B).card := vector_space_sum_bound hp A B

end MathPapers.Combinatorics.AlonVector
