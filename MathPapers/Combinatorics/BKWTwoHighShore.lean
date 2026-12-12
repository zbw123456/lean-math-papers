import MathPapers.Combinatorics.BKWCubicEight

/-! Colour high-degree vertices on one shore first. Vertices of small degree
on that shore are completed after their opposite neighbours. -/
namespace MathPapers.Combinatorics.BKWTwoHighShore
open Finset BKWCut BKWTotalColoring BKWVertexGraph BKWBalancedOrder BKWVariableLists
open BKWSectionSevenQuestions BKWShannon MZNCompleteBipartite HMTPartitionLayers
variable {n m : ℕ}

def hard (G : Multi n m) (s : Fin n → Bool) := (shoreSet s true).filter (fun x => 3 ≤ (star G x).card)

def common (G : Multi n m) (s : Fin n → Bool) (H : Nodes n) :=
  (shoreSet s false).filter (fun x => 2 ≤ (nbr G H x).card)

theorem common_bound (G : Multi n m) (s : Fin n → Bool) (H : Nodes n) (width : H.card≤2)
    (cap : ∀ x ∈ H, (star G x).card≤3) : (common G s H).card < 2^H.card := by
  by_cases two : 2 ≤ H.card
  · have eq : H.card=2 := by omega
    obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < H.card)
    have sub : common G s H ⊆ nbr G univ r := by
      intro x hx
      have count := (mem_filter.mp hx).2
      have full : nbr G H x = H := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      exact mem_filter.mpr ⟨mem_univ _,swap G (mem_filter.mp (full.symm ▸ hr : r∈nbr G H x)).2⟩
    have le := (card_le_card sub).trans ((neighbor_degree G univ r).trans (cap r hr))
    rw [eq]
    omega
  · have e : common G s H = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨x,hx⟩
      have h := (mem_filter.mp hx).2
      have z : (nbr G H x).card ≤ H.card := card_filter_le _ _
      omega
    rw [e,card_empty]
    exact pow_pos (by decide) _

theorem unused (P : Finset ℕ) (T : Nodes n) (f : Fin n → ℕ) (lt : T.card<P.card) :
    ∃ c ∈ P, ∀ y ∈ T, c≠f y := by
  obtain ⟨c,hc⟩ := sdiff_nonempty_of_card_lt_card ((card_image_le (s:=T) (f:=f)).trans_lt lt)
  have hc' := mem_sdiff.mp hc
  exact ⟨c,hc'.1,fun y hy eq => hc'.2 (mem_image.mpr ⟨y,hy,eq.symm⟩)⟩

theorem vertices (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (Z : Input n ℕ) (two : ∀ x, 2≤(Z.get x).toFinset.card)
    (cap : ∀ x, (star G x).card≤3) (width : (hard G s).card≤2)
    (slack : ∀ x ∈ shoreSet s true, x ∉ hard G s → (star G x).card < (Z.get x).toFinset.card) :
    ∃ v, vertexLegal G Z v := by
  classical
  let H := hard G s
  let C := common G s H
  let pal (x) := (Z.get x).toFinset
  let L (i : Fin H.card) := pal (H.equivFin.symm i).val
  let R (j : Fin C.card) := pal (C.equivFin.symm j).val
  obtain ⟨A,hL,hR⟩ := ACKTransversals.small_sharp (a:=H.card) (p:=2) (by decide)
    (common_bound G s H width (fun x _ => cap x)) L R (fun i => two _) (fun j => width.trans (two _))
  have inH (x) (hx : x∈H) : ∃ c∈pal x, c∈A := by
    let u : ↥H := ⟨x,hx⟩
    simpa [L,u] using hL (H.equivFin u)
  have outC (x) (hx : x∈C) : ∃ c∈pal x, c∉A := by
    let u : ↥C := ⟨x,hx⟩
    simpa [R,u] using hR (C.equivFin u)
  let right (x) := if hx : x∈H then (inH x hx).choose else 0
  have right_ok (x) (hx : x∈H) : right x ∈ pal x ∧ right x ∈ A := by
    simpa [right,hx] using (inH x hx).choose_spec
  have pickLeft (x) (hx : s x=false) : ∃ c∈pal x, ∀ y∈nbr G H x, c≠right y := by
    by_cases h : x∈C
    · obtain ⟨c,hc,out⟩ := outC x h
      exact ⟨c,hc,fun y hy eq => out (eq ▸ (right_ok y (mem_filter.mp hy).1).2)⟩
    · have short : (nbr G H x).card<2 := by
        by_contra! h'
        exact h (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,h'⟩)
      exact unused _ _ right (short.trans_le (two x))
  let left (x) := if hx : s x=false then (pickLeft x hx).choose else 0
  have left_ok (x) (hx : s x=false) : left x ∈ pal x ∧ ∀ y∈nbr G H x, left x ≠ right y := by
    simpa [left,hx] using (pickLeft x hx).choose_spec
  have pickLast (x) (hx : s x=true) (out : x∉H) : ∃ c∈pal x, ∀ y∈nbr G univ x, c≠left y :=
    unused _ _ left ((neighbor_degree G univ x).trans_lt (slack x (mem_filter.mpr ⟨mem_univ _,hx⟩) out))
  let color (x) := if hx : s x=false then left x else if hh : x∈H then right x else
    (pickLast x (by cases h : s x <;> simp_all) hh).choose
  have onLeft (x) (hx : s x=false) : color x = left x := by simp [color,hx]
  have onHard (x) (hx : x∈H) : color x = right x := by
    have side := (mem_filter.mp (mem_filter.mp hx).1).2
    have v : s x=true := side
    simp [color,v,hx]
  have onLast (x) (hx : s x=true) (hh : x∉H) : color x∈pal x ∧ ∀ y∈nbr G univ x, color x≠left y := by
    simpa [color,hx,hh] using (pickLast x hx hh).choose_spec
  have proper (x y) (hx : s x=false) (hy : s y=true) (edge : linked G x y) : color x≠color y := by
    rw [onLeft x hx]
    by_cases hh : y∈H
    · rw [onHard y hh]
      exact (left_ok x hx).2 y (mem_filter.mpr ⟨hh,edge⟩)
    · exact ((onLast y hy hh).2 x (mem_filter.mpr ⟨mem_univ _,swap G edge⟩)).symm
  refine ⟨Vector.ofFn color,?_,?_⟩
  · intro x
    simp only [BKWRegularize.row_get]
    apply List.mem_toFinset.mp
    cases hx : s x with
    | false => rw [onLeft x hx]; exact (left_ok x hx).1
    | true =>
      by_cases hh : x∈H
      · rw [onHard x hh]; exact (right_ok x hh).1
      · exact (onLast x hx hh).1
  · intro x y adj
    simp only [BKWRegularize.row_get]
    have diff := bp x (mem_univ _) y (mem_univ _) adj
    change color x ≠ color y
    cases hx : s x <;> cases hy : s y
    · exact False.elim (diff (hx.trans hy.symm))
    · exact proper x y hx hy adj
    · exact Ne.symm (proper y x hy hx (swap G adj))
    · exact False.elim (diff (hx.trans hy.symm))

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : ∀ x, (star G x).card ≤ 3) (width : (hard G s).card≤2) : mixedChoosable G 5 3 := by
  intro V E hv he
  obtain ⟨w,_,hw⟩ := BKWShorePrecolor.local_edges G E ⟨s,bp⟩ (fun e => (max_le (cap _) (cap _)).trans (he e))
  let Z := residual G V w
  have remain (x) : 5 ≤ (Z.get x).toFinset.card + (star G x).card := (hv x).trans (residual_count G V w x)
  obtain ⟨v,hv'⟩ := vertices G s bp Z (fun x => by have := cap x; have := remain x; omega) cap width (by
    intro x hx outside
    have deg : (star G x).card<3 := by
      by_contra! deg
      exact outside (mem_filter.mpr ⟨hx,deg⟩)
    have := remain x
    omega)
  exact ⟨(v,w),extend_edges G V E v w hw hv'⟩

end MathPapers.Combinatorics.BKWTwoHighShore
