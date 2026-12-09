import MathPapers.Combinatorics.CycleTriangleColoring

open MathPapers.Combinatorics.CycleTriangleColoring

namespace MathPapers.Combinatorics.AlonCycleTriangle

variable {V : Type*}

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

end MathPapers.Combinatorics.AlonCycleTriangle
