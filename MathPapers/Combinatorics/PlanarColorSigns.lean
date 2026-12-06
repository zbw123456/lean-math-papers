import MathPapers.Combinatorics.CubicEdgeColoring

open MathPapers.Combinatorics.AlonTarsi
open MathPapers.Combinatorics.CubicEdgeColoring
open MathPapers.Combinatorics.CycleTriangleColoring
open MvPolynomial

namespace MathPapers.Combinatorics.PlanarColorSigns

variable {V E F : Type*}

/-- The face on the other side of a dart is the face of the next corner in the rotation. -/
def next (d : V × Fin 3) : V × Fin 3 := (d.1, d.2 + 1)

/-- A finite checkable spherical tree–cotree certificate: the two darts at an
edge have reversed face pairs, a dual-tree edge extends one face path by that edge,
and the complementary edges have a leaf-removal order. All data are independent of
edge colors. The conditions also allow disconnected plane drawings componentwise. -/
structure TreeCotree (star : V → Fin 3 → E) (F : Type*) where
  ends : E × Bool ≃ V × Fin 3
  edgeAt : ∀ e side, star (ends (e,side)).1 (ends (e,side)).2 = e
  face : V × Fin 3 → F
  reverseLeft : ∀ e, face (ends (e,false)) = face (next (ends (e,true)))
  reverseRight : ∀ e, face (next (ends (e,false))) = face (ends (e,true))
  cotree : Finset E
  path : F → List E
  extendPath : ∀ e ∈ cotree,
    path (face (ends (e,false))) = e :: path (face (next (ends (e,false)))) ∨
    path (face (next (ends (e,false)))) = e :: path (face (ends (e,false)))
  order : E → ℕ
  peel : ∀ e ∉ cotree, ∃ d : V × Fin 3, star d.1 d.2 = e ∧
    ∀ j ≠ d.2, star d.1 j ∈ cotree ∨ order (star d.1 j) < order e

/-- Addition of two-bit face colors in the Klein four-group. -/
def addColor (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

def nonzeroColor (a : Fin 3) : Fin 4 := ⟨a.val + 1, by omega⟩

theorem addColor_comm : ∀ a b, addColor a b = addColor b a := by decide

theorem addColor_cancel : ∀ a b, addColor (addColor a b) b = a := by decide

theorem vertex_flow (c : Fin 3 → Fin 3) (hc : Function.Injective c) (j : Fin 3) :
    addColor (nonzeroColor (c (j+1))) (nonzeroColor (c (j+2))) = nonzeroColor (c j) := by
  have h : ∀ (c : Fin 3 → Fin 3), (∀ i j, c i = c j → i = j) → ∀ j,
      addColor (nonzeroColor (c (j+1))) (nonzeroColor (c (j+2))) = nonzeroColor (c j) := by decide
  exact h c (fun _ _ he => hc he) j

theorem triangle_flow : ∀ (x : Fin 3 → Fin 4) (j : Fin 3),
    addColor (addColor (x (j+1)) (x ((j+1)+1))) (addColor (x (j+2)) (x ((j+2)+1))) =
      addColor (x j) (x (j+1)) := by decide

def pathValue (c : E → Fin 4) : List E → Fin 4
  | [] => 0
  | e :: p => addColor (c e) (pathValue c p)

/-- Every Klein-four flow on a spherical tree–cotree map integrates to face potentials.
The dual tree prescribes face colors and leaf removal certifies the remaining edges. -/
theorem integrates_flow {star : V → Fin 3 → E} (M : TreeCotree star F)
    (c : E → Fin 4) (hc : ∀ v j, addColor (c (star v (j+1))) (c (star v (j+2))) = c (star v j)) :
    ∃ x : F → Fin 4, ∀ d : V × Fin 3,
      addColor (x (M.face d)) (x (M.face (next d))) = c (star d.1 d.2) := by
  classical
  let x := fun f => pathValue c (M.path f)
  let ok := fun d : V × Fin 3 => addColor (x (M.face d)) (x (M.face (next d))) =
    c (star d.1 d.2)
  have flip (e : E) : ok (M.ends (e,false)) ↔ ok (M.ends (e,true)) := by
    simp only [ok, M.edgeAt, M.reverseLeft, M.reverseRight, addColor_comm (x (M.face (next (M.ends (e,true)))))]
  have both (e : E) (d : V × Fin 3) (he : star d.1 d.2 = e) (hd : ok d) :
      ∀ d' : V × Fin 3, star d'.1 d'.2 = e → ok d' := by
    obtain ⟨⟨a,s⟩, rfl⟩ := M.ends.surjective d
    rw [M.edgeAt] at he
    subst a
    rintro d' he'
    obtain ⟨⟨a,t⟩, rfl⟩ := M.ends.surjective d'
    rw [M.edgeAt] at he'
    subst a
    cases s <;> cases t
    · exact hd
    · exact (flip e).mp hd
    · exact (flip e).mpr hd
    · exact hd
  have dualOk (e : E) (he : e ∈ M.cotree) :
      ∀ d : V × Fin 3, star d.1 d.2 = e → ok d := by
    apply both e (M.ends (e,false)) (M.edgeAt _ _)
    change addColor (pathValue c _) (pathValue c _) = _
    rw [M.edgeAt]
    rcases M.extendPath e he with h | h
    · rw [h]
      exact addColor_cancel _ _
    · rw [h, addColor_comm]
      exact addColor_cancel _ _
  have allOk (e : E) : ∀ d : V × Fin 3, star d.1 d.2 = e → ok d := by
    induction e using (measure M.order).wf.induction with
    | h e ih =>
      by_cases hd : e ∈ M.cotree
      · exact dualOk e hd
      obtain ⟨⟨v,j⟩, he, hp⟩ := M.peel e hd
      apply both e (v,j) he
      let f := fun i : Fin 3 => x (M.face (v,i))
      have aux (i : Fin 3) (hij : i ≠ j) :
          addColor (f i) (f (i+1)) = c (star v i) := by
        rcases hp i hij with h | h
        · exact dualOk _ h (v,i) rfl
        · exact ih _ h (v,i) rfl
      change addColor (f j) (f (j+1)) = c (star v j)
      rw [← triangle_flow f j, aux (j+1) (by simp), aux (j+2) (by simp)]
      exact hc v j
  exact ⟨x, fun d => allOk _ d rfl⟩

/-- Every ordinary Tait coloring is the edge difference of four face potentials. -/
theorem integrates {star : V → Fin 3 → E} (M : TreeCotree star F)
    (c : E → Fin 3) (hc : Good star c) :
    ∃ x : F → Fin 4, ∀ d : V × Fin 3,
      addColor (x (M.face d)) (x (M.face (next d))) = nonzeroColor (c (star d.1 d.2)) :=
  integrates_flow M (fun e => nonzeroColor (c e)) (fun v => vertex_flow _ (hc v))

/-- Sign of the quaternion change of representatives on a directed tetrahedron edge. -/
def phase (a b : Fin 4) : ℤ :=
  let i := min a b
  let j := max a b
  let s : ℤ := if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then -1 else 1
  if a < b then s else -s

theorem reverse_phase : ∀ a b : Fin 4, a ≠ b → phase a b * phase b a = -1 := by decide

theorem nonzero_difference : ∀ a b : Fin 4, ∀ t : Fin 3, addColor a b = nonzeroColor t → a ≠ b := by decide

/-- The directed tetrahedron edge signs multiply to the signed Vandermonde at a dual triangle. -/
theorem local_phase (x : Fin 3 → Fin 4) (c : Fin 3 → Fin 3)
    (h : ∀ j, addColor (x j) (x (j+1)) = nonzeroColor (c j)) :
    (∏ j, (colorValue (c j) - colorValue (c (j+1)))) =
      -2 * ∏ j, phase (x j) (x (j+1)) := by
  let readColor := fun a : Fin 4 => (⟨(a.val - 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
  have left : ∀ t, readColor (nonzeroColor t) = t := by decide
  let d := fun j => addColor (x j) (x (j+1))
  have he : c = fun j => readColor (d j) := funext fun j => (h j ▸ left (c j)).symm
  have nonzero : ∀ j, d j ≠ 0 := fun j => by rw [show d j = _ from h j]; exact Fin.ne_of_gt (show 0 < (c j).val + 1 from Nat.succ_pos _)
  have table : ∀ z : Fin 3 → Fin 4, (∀ j, addColor (z j) (z (j+1)) ≠ 0) →
      (∏ j, (colorValue (readColor (addColor (z j) (z (j+1)))) -
        colorValue (readColor (addColor (z (j+1)) (z ((j+1)+1)))))) =
        -2 * ∏ j, phase (z j) (z (j+1)) := by decide
  rw [he]
  exact table x nonzero

theorem phases_cancel [Fintype V] [Fintype E] {star : V → Fin 3 → E}
    (M : TreeCotree star F) (x : F → Fin 4)
    (hx : ∀ d, x (M.face d) ≠ x (M.face (next d))) :
    (∏ v, ∏ j, phase (x (M.face (v,j))) (x (M.face (next (v,j))))) = (-1 : ℤ) ^ Fintype.card E := by
  let p := fun d : V × Fin 3 => phase (x (M.face d)) (x (M.face (next d)))
  have hp (e : E) : (∏ side, p (M.ends (e,side))) = -1 := by
    rw [Fintype.prod_bool]
    simp only [p, M.reverseLeft, M.reverseRight]
    exact reverse_phase _ _ (hx (M.ends (e,true)))
  change (∏ v, ∏ j, p (v,j)) = _
  rw [← Fintype.prod_prod_type p, ← M.ends.prod_comp p, Fintype.prod_prod_type, Finset.prod_congr rfl (fun e _ => hp e)]
  simp

/-- Penrose's equal-sign identity, including the magnitude of the cubic Vandermonde,
for a single tree–cotree rotation system. -/
theorem planar_evaluation [Fintype E] [Fintype V] {star : V → Fin 3 → E}
    (M : TreeCotree star F) (hinj : ∀ v, Function.Injective (star v))
    (c : E → Fin 3) (hc : Good star c) :
    eval (fun e => colorValue (c e)) (orientationPolynomial (lineOrientation star hinj)) =
      (-2 : ℤ) ^ Fintype.card V * (-1 : ℤ) ^ Fintype.card E := by
  obtain ⟨x,hx⟩ := integrates M c hc
  let f := fun v j => x (M.face (v,j))
  have hv (v) := local_phase (f v) (fun j => c (star v j)) (fun j => hx (v,j))
  simp only [orientationPolynomial, eval_prod, map_sub, eval_X, lineOrientation]
  rw [Fintype.prod_prod_type, Finset.prod_congr rfl (fun v _ => hv v), Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [show (∏ v, ∏ j, phase (f v j) (f v (j+1))) = (-1 : ℤ) ^ Fintype.card E from
    phases_cancel M x (fun d => nonzero_difference _ _ _ (hx d))]

theorem planar_equal_sign [Fintype E] [Fintype V] {star : V → Fin 3 → E}
    (M : TreeCotree star F) (hinj : ∀ v, Function.Injective (star v))
    {c d : E → Fin 3} (hc : Good star c) (hd : Good star d) :
    0 < eval (fun e => colorValue (c e)) (orientationPolynomial (lineOrientation star hinj)) *
      eval (fun e => colorValue (d e)) (orientationPolynomial (lineOrientation star hinj)) := by
  rw [planar_evaluation M hinj c hc, planar_evaluation M hinj d hd]
  apply mul_self_pos.mpr
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))

/-- Proper coloring of the dual faces in four colors, read across every primal edge. -/
def ProperFaces {star : V → Fin 3 → E} (M : TreeCotree star F) (x : F → Fin 4) : Prop :=
  ∀ d, x (M.face d) ≠ x (M.face (next d))

theorem tait_iff_four_faces {star : V → Fin 3 → E} (M : TreeCotree star F) :
    (∃ c, Good star c) ↔ ∃ x, ProperFaces M x := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨x,hx⟩ := integrates M c hc
    exact ⟨x, fun d => nonzero_difference _ _ _ (hx d)⟩
  · rintro ⟨x,hx⟩
    let readColor := fun a : Fin 4 => (⟨(a.val - 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
    let edge := fun d : V × Fin 3 => readColor (addColor (x (M.face d)) (x (M.face (next d))))
    let c := fun e => edge (M.ends (e,false))
    have agrees (d : V × Fin 3) : c (star d.1 d.2) = edge d := by
      obtain ⟨⟨e,s⟩,rfl⟩ := M.ends.surjective d
      rw [M.edgeAt]
      cases s
      · rfl
      · simp only [c, edge, M.reverseLeft, M.reverseRight,
          addColor_comm (x (M.face (next (M.ends (e,true)))))]
    have triangle : ∀ z : Fin 3 → Fin 4, (∀ j, z j ≠ z (j+1)) →
        ∀ i j, readColor (addColor (z i) (z (i+1))) = readColor (addColor (z j) (z (j+1))) → i = j := by decide
    refine ⟨c, fun v i j he => ?_⟩
    exact triangle (fun l => x (M.face (v,l))) (fun l => hx (v,l)) i j
      ((agrees (v,i)).symm.trans (he.trans (agrees (v,j))))

theorem two_darts [Fintype V] [Fintype E] [DecidableEq E] {star : V → Fin 3 → E}
    (M : TreeCotree star F) (e : E) :
    endpointCount (fun d : V × Fin 3 => star d.1 d.2) Finset.univ e = 2 := by
  let h := fun d : V × Fin 3 => if star d.1 d.2 = e then 1 else 0
  change (Finset.univ.filter (fun d : V × Fin 3 => star d.1 d.2 = e)).card = 2
  calc
    _ = ∑ d, h d := by simp [h]
    _ = 2 := ?_
  rw [← M.ends.sum_comp h, Fintype.sum_prod_type]
  simp [h, M.edgeAt, Fintype.sum_bool]

/-- The planar cubic corollary, with the ordinary Tait coloring as its only coloring input. -/
theorem corollary_7_5_of_plane_tait [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    {star : V → Fin 3 → E} (M : TreeCotree star F) (hinj : ∀ v, Function.Injective (star v))
    (c : E → Fin 3) (hc : Good star c) :
    let G := underlying (lineOrientation star hinj)
    IsLeast {k | WithPalette G k} 3 ∧ IsLeast {k | FromLists G k} 3 :=
  corollary_7_5_of_tait_sign star hinj (two_darts M) c hc (fun _ hd => planar_equal_sign M hinj hd hc)

/-- The only coloring input here is the four-coloring of the dual map. -/
theorem corollary_7_5_of_four_faces [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    {star : V → Fin 3 → E} (M : TreeCotree star F) (hinj : ∀ v, Function.Injective (star v))
    (x : F → Fin 4) (hx : ProperFaces M x) :
    let G := underlying (lineOrientation star hinj)
    IsLeast {k | WithPalette G k} 3 ∧ IsLeast {k | FromLists G k} 3 := by
  obtain ⟨c,hc⟩ := (tait_iff_four_faces M).mpr ⟨x,hx⟩
  exact corollary_7_5_of_plane_tait M hinj c hc

end MathPapers.Combinatorics.PlanarColorSigns
