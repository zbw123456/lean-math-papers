import MathPapers.Combinatorics.BKWEightConfigurations

/-! The master construction on p. 200. At a failing high vertex, assign
all remaining neighbours simultaneously and remove them from the low shore. -/
namespace MathPapers.Combinatorics.BKWEightMasters
open Finset BKWCut BKWVertexGraph BKWSevenSurface BKWEightConfigurations
variable {n m : ℕ}

def reject (G : Multi n m) (U : Nodes n) := (List.finRange n).find? fun w =>
  decide ((nbr G U w).Nonempty ∧ ¬accepts G U w)

def peel (G : Multi n m) : ℕ → Nodes n → Nodes n
  | 0,U => U
  | j+1,U => match reject G U with
    | none => U
    | some w => peel G j (U \ nbr G U w)

def capacity (d : ℕ) := if d<11 then 0 else if d=11 then 1 else 2
def budget (G : Multi n m) (U : Nodes n) := ∑ w ∈ shore G U, capacity (deg G w)

theorem rejected {G : Multi n m} {U w} (h : reject G U=some w) : (nbr G U w).Nonempty ∧ ¬accepts G U w :=
  of_decide_eq_true (List.find?_some (p := fun v => decide ((nbr G U v).Nonempty ∧ ¬accepts G U v)) h)

theorem stable {G : Multi n m} {U} (h : reject G U=none) {w} (hw : w∈shore G U) : accepts G U w := by
  by_contra no
  exact List.find?_eq_none.mp h w (List.mem_finRange w) (decide_eq_true ⟨(mem_filter.mp hw).2,no⟩)

theorem positive_capacity {G : Multi n m} (hv : heavy G) {U} (sub : U⊆low G) {w} (hw : w∈shore G U) :
    0<capacity (deg G w) := by
  obtain ⟨u,hu⟩ := (mem_filter.mp hw).2
  have b := heavy_adj hv (mem_filter.mp hu).2
  have a := (mem_filter.mp (sub (mem_filter.mp hu).1)).2
  unfold capacity; split_ifs <;> omega

theorem batch_capacity {G : Multi n m} (hv : heavy G) {U} (sub : U⊆low G) {w}
    (h : reject G U=some w) : (nbr G U w).card ≤ capacity (deg G w) := by
  obtain ⟨ne,no⟩ := rejected h
  have pos := positive_capacity hv sub (w := w) (mem_filter.mpr ⟨mem_univ _,ne⟩)
  have bound : (nbr G U w).card≤2 := by by_contra! h; exact no (Or.inl h)
  by_cases eleven : deg G w=11
  · have one : (nbr G U w).card≤1 := by
      by_contra! more
      apply no
      refine Or.inr ⟨by omega,fun u hu => ?_⟩
      have a := (mem_filter.mp (sub (mem_filter.mp hu).1)).2
      have b := heavy_adj hv (mem_filter.mp hu).2
      omega
    simpa [capacity,eleven] using one
  · unfold capacity at pos ⊢
    split <;> simp_all

theorem smaller {G : Multi n m} {U w} (h : reject G U=some w) : (U \ nbr G U w).card < U.card := by
  have pos := card_pos.mpr (rejected h).1
  have := card_sdiff_add_card_eq_card (filter_subset (linked G w) U)
  change (U \ nbr G U w).card+(nbr G U w).card=U.card at this
  omega

theorem remove_master (G : Multi n m) (U : Nodes n) (w) :
    shore G (U \ nbr G U w) ⊆ (shore G U).erase w := by
  intro y hy
  refine mem_erase.mpr ⟨?_,shore_mono G sdiff_subset hy⟩
  rintro rfl
  obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
  obtain ⟨x,adj⟩ := mem_filter.mp hu
  exact (mem_sdiff.mp x).2 (mem_filter.mpr ⟨(mem_sdiff.mp x).1,adj⟩)

theorem last_spare {G : Multi n m} (hv : heavy G) (sg : simple G) {U} (sub : U⊆low G) {w}
    (fail : reject G U=some w) : 0 < ∑ y ∈ (shore G U).erase w, capacity (deg G y) := by
  obtain ⟨u,hu⟩ := (rejected fail).1
  have uU := (mem_filter.mp hu).1
  have two := (mem_filter.mp (sub uU)).2.1
  have many := neighbor_count sg u
  have exist : ∃ z ∈ nbr G univ u, z≠w := by
    by_contra! no
    have le : nbr G univ u ⊆ {w} := fun z hz => mem_singleton.mpr (no z hz)
    have bound := card_le_card le
    rw [card_singleton] at bound
    omega
  obtain ⟨z,hz,diff⟩ := exist
  have member := in_shore uU (mem_filter.mp hz).2
  exact (positive_capacity hv sub member).trans_le (single_le_sum (f := fun y => capacity (deg G y)) (fun y _ => Nat.zero_le _) (mem_erase.mpr ⟨diff,member⟩))

theorem peel_result (G : Multi n m) (hv : heavy G) (sg : simple G) (j : ℕ) (U : Nodes n)
    (sub : U⊆low G) (limit : U.card≤j) :
    threeAlternator G (peel G j U) ∨ (peel G j U=∅ ∧ (U.Nonempty → U.card<budget G U)) := by
  induction j generalizing U with
  | zero =>
    have eq := card_eq_zero.mp (show U.card=0 by omega)
    simp [eq,peel]
  | succ j ih =>
    cases h : reject G U with
    | none =>
      rw [peel,h]
      by_cases ne : U.Nonempty
      · exact Or.inl ⟨ne,sub,low_independent hv sub,fun _ => stable h⟩
      · exact Or.inr ⟨not_nonempty_iff_eq_empty.mp ne,fun yes => (ne yes).elim⟩
    | some w =>
      let S := U \ nbr G U w
      have sm := smaller h
      rw [peel,h]
      rcases ih S (sdiff_subset.trans sub) (by dsimp [S]; omega) with yes|⟨empty,strict⟩
      · exact Or.inl yes
      · refine Or.inr ⟨empty,fun _ => ?_⟩
        have wh : w∈shore G U := mem_filter.mpr ⟨mem_univ _,(rejected h).1⟩
        have sum : (∑ y ∈ (shore G U).erase w, capacity (deg G y)) + capacity (deg G w) = ∑ y ∈ shore G U, capacity (deg G y) := sum_erase_add _ _ wh
        have drop := batch_capacity hv sub h
        have count : S.card+(nbr G U w).card=U.card := card_sdiff_add_card_eq_card (filter_subset ..)
        have le : budget G S ≤ ∑ y ∈ (shore G U).erase w, capacity (deg G y) :=
          sum_le_sum_of_subset_of_nonneg (remove_master G U w) (fun _ _ _ => Nat.zero_le _)
        unfold budget
        by_cases ne : S.Nonempty
        · have := strict ne; omega
        · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
          have := last_spare hv sg sub h
          omega

theorem accepts_mono {G : Multi n m} {U V : Nodes n} (sub : V⊆U) {w} (ok : accepts G V w) : accepts G U w := by
  have inc : nbr G V w ⊆ nbr G U w := filter_subset_filter _ sub
  have bound := card_le_card inc
  rcases ok with three|⟨two,exactly⟩
  · exact Or.inl (three.trans bound)
  · by_cases large : 3≤(nbr G U w).card
    · exact Or.inl large
    · have eq := eq_of_subset_of_card_le inc (by omega)
      exact Or.inr ⟨eq ▸ two,eq ▸ exactly⟩

theorem peel_preserves {G : Multi n m} {V} (ok : threeAlternator G V) (j) (U) (sub : V⊆U) :
    V⊆peel G j U := by
  induction j generalizing U with
  | zero => exact sub
  | succ j ih =>
    cases h : reject G U with
    | none => simpa [peel,h] using sub
    | some w =>
      simp only [peel,h]
      apply ih
      intro x hx
      refine mem_sdiff.mpr ⟨sub hx,fun nb => ?_⟩
      have hw := in_shore hx (swap G (mem_filter.mp nb).2)
      exact (rejected h).2 (accepts_mono sub (ok.2.2.2 w hw))

end MathPapers.Combinatorics.BKWEightMasters
