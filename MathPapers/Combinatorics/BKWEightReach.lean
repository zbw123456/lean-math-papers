import MathPapers.Combinatorics.BKWSevenCycles

/-! Reachability without a walk oracle. Each step adds all neighbours of the
current set. With n vertices at most n strict growth steps are possible. -/
namespace MathPapers.Combinatorics.BKWEightReach
open Finset BKWVertexGraph
variable {n : ℕ}

def grow (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (S : Nodes n) : Nodes n :=
  S ∪ univ.filter (fun y => ∃ x ∈ S, H.Adj x y)

def fill (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : ℕ → Nodes n → Nodes n
  | 0,S => S
  | j+1,S => fill H j (grow H S)

theorem fill_includes (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (j) (S : Nodes n) : S ⊆ fill H j S := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih => exact subset_union_left.trans (ih (grow H S))

theorem fill_closed (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (j) (S : Nodes n) (lim : n≤S.card+j) :
    ∀ x∈fill H j S, ∀ y, H.Adj x y → y∈fill H j S := by
  induction j generalizing S with
  | zero =>
    have eq := eq_univ_of_card S (by simpa using Nat.le_antisymm (S.card_le_univ.trans_eq (Fintype.card_fin n)) (by omega))
    simp [fill,eq]
  | succ j ih =>
    let T := grow H S
    have sub : S ⊆ T := subset_union_left
    by_cases eq : S=T
    · have stay (k) : fill H k S=S := by
        induction k with
        | zero => rfl
        | succ k h => simpa only [fill,←show S=grow H S from eq] using h
      rw [stay]
      intro x hx y xy
      exact eq.symm ▸ (show y∈T from mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x,hx,xy⟩))
    · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
      exact ih T (by omega)

theorem fill_sound (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (s : Fin n) (j) (S : Nodes n)
    (all : ∀ x∈S, H.Reachable s x) : ∀ x∈fill H j S, H.Reachable s x := by
  induction j generalizing S with
  | zero => exact all
  | succ j ih =>
    apply ih
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact all x h
    · obtain ⟨v,hv,adj⟩ := (mem_filter.mp h).2
      exact (all v hv).trans adj.reachable

theorem reach_iff (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (x y) :
    y∈fill H n {x} ↔ H.Reachable x y := by
  constructor
  · exact fill_sound H x n {x} (by simp [SimpleGraph.Reachable.refl]) y
  · intro h
    have closed := fill_closed H n {x} (by omega)
    have path := (H.reachable_iff_reflTransGen x y).mp h
    clear h
    induction path with
    | refl => exact fill_includes H n {x} (mem_singleton_self x)
    | tail _ adj ih => exact closed _ ih _ adj

end MathPapers.Combinatorics.BKWEightReach
