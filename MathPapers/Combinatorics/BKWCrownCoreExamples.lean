import MathPapers.Combinatorics.BKWCrownCore

/-! Distinguish the back-to-back rows of a saturated pair from a bundle
that still leaves room for an additional incident edge. -/
namespace MathPapers.Combinatorics.BKWCrownCoreExamples
open BKWCut BKWShannon BKWForestBundles BKWCrownCoreLeaf BKWCrownCoreTransfer
  BKWCoreTransfer BKWCoreSets BKWSevenChoice BKWCrownCore

def pair : Multi 2 2 := ⟨#v[0,1],#v[1,0],by decide⟩

def tail : Multi 3 3 := ⟨#v[0,1,1],#v[1,0,2],by decide⟩

theorem fails : ¬ totalChoosable pair 3 :=
  fun ok => ((max_iff pair (by decide)).mp ok).2 (by decide)

theorem no_items (G : Multi 0 0) (k) : totalChoosable G k := by
  intro V E _ _
  exact ⟨(#v[],#v[]),⟨fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩,
    ⟨fun e => Fin.elim0 e,fun e => Fin.elim0 e⟩,fun e => Fin.elim0 e⟩

theorem succeeds : totalChoosable tail 4 := by
  have room : Reserve tail 3 := by unfold Reserve; decide
  exact lift_uniform tail (D := 3) (by decide) room (no_items (graph tail) 4)

theorem relaxed : totalChoosable pair 4 :=
  lift_uniform pair (D := 3) (by decide) (by unfold Reserve; decide) (no_items (graph pair) 4)

example : core pair = ∅ ∧ core tail = ∅ := by decide
example : (bundle pair 0 1).card = 2 ∧ maxDegree pair = 2 := by decide
example : (bundle tail 0 1).card = 2 ∧ maxDegree tail = 3 := by decide

example : totalChoosable pair 4 ↔ totalChoosable (graph pair) 4 :=
  (uniform_iff pair (D := 3) (by decide)).trans (and_iff_left (by unfold Reserve; decide))

def empty : Multi 2 0 := ⟨#v[],#v[],fun e => Fin.elim0 e⟩

example : MaxBundle empty ∧ Reserve empty 0 := by unfold Reserve; decide
theorem edgeless : totalChoosable empty 1 :=
  lift_uniform empty (D := 0) (by decide) (by unfold Reserve; decide) (no_items (graph empty) 1)

end MathPapers.Combinatorics.BKWCrownCoreExamples
