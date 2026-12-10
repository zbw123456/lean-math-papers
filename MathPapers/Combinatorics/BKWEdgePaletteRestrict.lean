import MathPapers.Combinatorics.BKWEdgePaletteCommon

/-! Trim supplied edge lists to specified palettes and retain the original table semantics. -/
namespace MathPapers.Combinatorics.BKWEdgePaletteRestrict
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWTotalColoring BKWEdgePaletteCommon BKWShannon
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def restrictRows (E : Input m C) (P : Fin m → Finset C) : Input m C :=
  Vector.ofFn fun e => (E.get e).filter fun c => decide (c ∈ P e)

@[simp]
theorem row_mem (E : Input m C) (P : Fin m → Finset C) (e c) : c ∈ (restrictRows E P).get e ↔ c ∈ E.get e ∧ c ∈ P e := by
  simp [restrictRows,Vector.get]

theorem lift_result (G : Multi n m) (V : Input n C) (E : Input m C) (P : Fin m → Finset C) (w)
    (ok : totalLegal G V (restrictRows E P) w) : totalLegal G V E w ∧ ∀ e, w.2.get e ∈ P e :=
  ⟨⟨ok.1,⟨fun e => ((row_mem ..).mp (ok.2.1.1 e)).1,ok.2.1.2⟩,ok.2.2⟩,fun e => ((row_mem ..).mp (ok.2.1.1 e)).2⟩

def solve (G : Multi n m) (V : Input n C) (E : Input m C) (P : Finset C) :=
  BKWEdgePaletteCommon.solve G V (restrictRows E fun _ => P)

theorem common_edges (G : Multi n m) (V : Input n C) (E : Input m C) (P : Finset C) {D}
    (cap : maxDegree G ≤ D) (bp : ∃ b, twoColor G univ b) (uniform : D+1 ≤ P.card)
    (hv : ∀ x, D+2 ≤ (V.get x).toFinset.card) (he : ∀ e, P ⊆ (E.get e).toFinset) :
    ∃ w, solve G V E P = some w ∧ totalLegal G V E w ∧ ∀ e, w.2.get e ∈ P := by
  let K := restrictRows E fun _ => P
  have keep (e : Fin m) : P ⊆ (K.get e).toFinset := fun c h =>
    List.mem_toFinset.mpr ((row_mem ..).mpr ⟨List.mem_toFinset.mp (he e h),h⟩)
  obtain ⟨w,out,ok⟩ := common_palette G V K P cap bp uniform hv keep
  exact ⟨w,out,lift_result G V E (fun _ => P) w ok⟩

theorem owner_eq (G : Multi n m) {side : Fin n → Bool} (bp : twoColor G univ side) {x e} (hx : side x = false)
    (inc : incident G x e) : BKWShorePrecolor.preEnd G side e = x := by
  have diff := bp _ (mem_univ _) _ (mem_univ _) ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  rcases inc with rfl|rfl
  · simp [BKWShorePrecolor.preEnd,hx]
  · have h : side (G.first.get e) = true := by cases h : side (G.first.get e) <;> simp_all
    simp [BKWShorePrecolor.preEnd,h]

def solve_local (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) (P : Fin n → Finset C) :=
  BKWEdgePalette.solve G side V (restrictRows E fun e => P (BKWShorePrecolor.preEnd G side e))

theorem local_edges (G : Multi n m) (side : Fin n → Bool) (V : Input n C) (E : Input m C) (P : Fin n → Finset C)
    (bp : twoColor G univ side) (left : ∀ x, side x = false → ∃ c ∈ V.get x, c ∉ P x)
    (right : ∀ x, side x = true → (nbr G univ x).card < (V.get x).toFinset.card)
    (rows : ∀ x, side x = false → ∀ e, incident G x e → endpointMax G e+1 ≤ (P x).card ∧ P x ⊆ (E.get e).toFinset) :
    ∃ w, solve_local G side V E P = some w ∧ totalLegal G V E w ∧ ∀ e, w.2.get e ∈ P (BKWShorePrecolor.preEnd G side e) := by
  let Q := fun e => P (BKWShorePrecolor.preEnd G side e)
  let K := restrictRows E Q
  have checked (x) (hx : side x = false) (e) (inc : incident G x e) :
      endpointMax G e+1 ≤ (P x).card ∧ P x ⊆ (K.get e).toFinset := by
    obtain ⟨en,sub⟩ := rows x hx e inc
    refine ⟨en,fun c hc => List.mem_toFinset.mpr ((row_mem ..).mpr ⟨List.mem_toFinset.mp (sub hc),?_⟩)⟩
    change c ∈ P (BKWShorePrecolor.preEnd G side e)
    rwa [owner_eq G bp hx inc]
  obtain ⟨w,out,ok⟩ := local_palettes G side V K P bp left right checked
  exact ⟨w,out,lift_result G V E Q w ok⟩

end MathPapers.Combinatorics.BKWEdgePaletteRestrict
