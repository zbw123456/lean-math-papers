import MathPapers.Combinatorics.PlanarColorSigns
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Combinatorics.SimpleGraph.Path

open MathPapers.Combinatorics.PlanarColorSigns MathPapers.Combinatorics.CubicEdgeColoring
open MathPapers.Combinatorics.CycleTriangleColoring MathPapers.Combinatorics.AlonTarsi
open Equiv

namespace MathPapers.Combinatorics.PlaneFourColorBridge

/-- Three dart permutations in the convention used by FourColor.Hypermap. -/
structure DartMap (D : Type*) where
  edge : Perm D
  node : Perm D
  face : Perm D
  relation : node * face * edge = 1

noncomputable def cycles {D : Type*} (p : Perm D) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p))

def linked {D : Type*} (H : DartMap D) (x y : D) : Prop :=
  y = H.edge x ∨ y = H.node x ∨ y = H.face x

noncomputable def components {D : Type*} (H : DartMap D) : ℕ :=
  Nat.card (Quotient (⟨Relation.EqvGen (linked H), Relation.EqvGen.is_equivalence _⟩ : Setoid D))

noncomputable def dartGenus {D : Type*} (H : DartMap D) : ℕ :=
  (2 * components H + Nat.card D - (cycles H.edge + (cycles H.node + cycles H.face))) / 2

def NoBridge {D : Type*} (H : DartMap D) : Prop :=
  ∀ d, ¬ H.face.SameCycle d (H.edge d)

/-- Finite combinatorial four-color theorem. The colors of darts are constant along face orbits. -/
def FiniteHypermapFourColor : Prop :=
  ∀ {D : Type} [Finite D] (H : DartMap D), dartGenus H = 0 → NoBridge H →
    ∃ k : D → Fin 4, (∀ d, k (H.edge d) ≠ k d) ∧ ∀ d, k (H.face d) = k d

variable {V E F : Type*} {star : V → Fin 3 → E}

def opposite (M : TreeCotree star F) : Perm (V × Fin 3) :=
  M.ends.symm.trans (((Equiv.refl E).prodCongr (Equiv.swap false true)).trans M.ends)

theorem opposite_ends (M : TreeCotree star F) (e : E) (s : Bool) :
    opposite M (M.ends (e,s)) = M.ends (e,!s) := by cases s <;> simp [opposite]

theorem opposite_twice (M : TreeCotree star F) (d : V × Fin 3) :
    opposite M (opposite M d) = d := by
  obtain ⟨⟨e,b⟩, rfl⟩ := M.ends.surjective d
  simp [opposite_ends]

theorem opposite_face (M : TreeCotree star F) (d : V × Fin 3) :
    M.face (opposite M d) = M.face (next d) := by
  obtain ⟨⟨e,b⟩, rfl⟩ := M.ends.surjective d
  cases b
  · exact (opposite_ends M e false) ▸ (M.reverseRight e).symm
  · exact (opposite_ends M e true) ▸ M.reverseLeft e

def rotation : Perm (V × Fin 3) := (Equiv.refl V).prodCongr (Equiv.addRight 1)

theorem rotation_apply (d : V × Fin 3) : rotation d = next d := rfl

/-- The node permutation is the reverse rotation so the face permutation follows one boundary. -/
def asDartMap (M : TreeCotree star F) : DartMap (V × Fin 3) where
  edge := opposite M
  node := rotation⁻¹
  face := rotation * opposite M
  relation := by
    apply Equiv.ext
    intro d
    change rotation.symm (rotation (opposite M (opposite M d))) = d
    rw [opposite_twice, Equiv.symm_apply_apply]

theorem faceStep (M : TreeCotree star F) (d : V × Fin 3) :
    M.face ((asDartMap M).face d) = M.face d := by
  change M.face (next (opposite M d)) = M.face d
  rw [← opposite_face, opposite_twice]

theorem sameOrbit_sameFace [Finite V] (M : TreeCotree star F) {d t : V × Fin 3}
    (h : (asDartMap M).face.SameCycle d t) : M.face d = M.face t := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, faceStep, ih]

/-- Distinct incident faces give exactly the needed no-bridge implication for the hypermap. -/
theorem noBridge_of_distinct_faces [Finite V] (M : TreeCotree star F)
    (hd : ∀ d, M.face d ≠ M.face (next d)) : NoBridge (asDartMap M) := by
  intro d h
  exact hd d ((sameOrbit_sameFace M h).trans (opposite_face M d))

/-- Transfer a hypermap face coloring to a Tait coloring at the unlabelled darts.
This also works when two components use the same arbitrary face labels. -/
theorem tait_of_dart_coloring (M : TreeCotree star F) (k : V × Fin 3 → Fin 4)
    (he : ∀ d, k ((asDartMap M).edge d) ≠ k d)
    (hf : ∀ d, k ((asDartMap M).face d) = k d) : ∃ c, Good star c := by
  let readColor := fun a : Fin 4 => (⟨(a.val - 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
  have corner (d : V × Fin 3) : k (next d) = k (opposite M d) := by
    have h := hf (opposite M d)
    simpa only [asDartMap, Equiv.Perm.mul_apply, rotation_apply, opposite_twice] using h
  let col := fun d => readColor (addColor (k d) (k (opposite M d)))
  have rev (d : V × Fin 3) : col (opposite M d) = col d := by
    simp only [col, opposite_twice, addColor_comm (k (opposite M d))]
  let c := fun e => col (M.ends (e,false))
  have agrees (d : V × Fin 3) : c (star d.1 d.2) = col d := by
    obtain ⟨⟨e,b⟩,rfl⟩ := M.ends.surjective d
    rw [M.edgeAt]
    cases b
    · rfl
    · exact (opposite_ends M e false) ▸ (rev (M.ends (e,false))).symm
  have triangle : ∀ z : Fin 3 → Fin 4, (∀ j, z j ≠ z (j+1)) →
      ∀ i j, readColor (addColor (z i) (z (i+1))) = readColor (addColor (z j) (z (j+1))) → i = j := by decide
  refine ⟨c, fun v i j hij => ?_⟩
  apply triangle (fun l => k (v,l)) (fun l eq => he (v,l) (eq.trans (corner (v,l))).symm) i j
  have H := (agrees (v,i)).symm.trans (hij.trans (agrees (v,j)))
  simpa only [col, ← corner] using H

/-- Alon's planar cubic corollary, reduced once to the universal finite-hypermap 4CT.
Euler characteristic and distinct incident faces are geometric input about the same map. -/
theorem corollary_7_5_of_hypermap_four_color {V E F : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {star : V → Fin 3 → E} (M : TreeCotree star F)
    (hinj : ∀ v, Function.Injective (star v)) (hsphere : dartGenus (asDartMap M) = 0)
    (hbridge : ∀ d, M.face d ≠ M.face (next d)) (fourColor : FiniteHypermapFourColor) :
    let G := underlying (lineOrientation star hinj)
    IsLeast {k | WithPalette G k} 3 ∧ IsLeast {k | FromLists G k} 3 := by
  obtain ⟨k,he,hf⟩ := fourColor _ hsphere (noBridge_of_distinct_faces M hbridge)
  obtain ⟨c,hc⟩ := tait_of_dart_coloring M k he hf
  exact corollary_7_5_of_plane_tait M hinj c hc


/-- A directed traversal of a primal edge other than the deleted one. -/
def stepWithout (M : TreeCotree star F) (deleted : E) (u v : V) : Prop :=
  ∃ e ≠ deleted, ∃ b : Bool, (M.ends (e,b)).1 = u ∧ (M.ends (e,!b)).1 = v

def NoPrimalBridge (M : TreeCotree star F) : Prop :=
  ∀ e, Relation.ReflTransGen (stepWithout M e) (M.ends (e,false)).1 (M.ends (e,true)).1

def parity (a : Fin 3 → Bool) : Bool := (a 0 ^^ a 1) ^^ a 2

theorem parity_xor : ∀ a b : Fin 3 → Bool,
    parity (fun j => a j ^^ b j) = (parity a ^^ parity b) := by decide

theorem parity_one_dart [DecidableEq V] (v : V) (d : V × Fin 3) :
    parity (fun j => decide ((v,j) = d)) = decide (v = d.1) := by
  obtain ⟨w,i⟩ := d
  by_cases h : v = w
  · subst w
    simpa using (show ∀ i : Fin 3, parity (fun j => decide (j = i)) = true by decide) i
  · simp [h, parity, Prod.mk.injEq]

theorem parity_edge [DecidableEq V] [DecidableEq E] (M : TreeCotree star F) (e : E) (v : V) :
    parity (fun j => decide (star v j = e)) =
      (decide (v = (M.ends (e,false)).1) ^^ decide (v = (M.ends (e,true)).1)) := by
  have he (d : V × Fin 3) : decide (star d.1 d.2 = e) =
      (decide (d = M.ends (e,false)) ^^ decide (d = M.ends (e,true))) := by
    obtain ⟨⟨a,b⟩,rfl⟩ := M.ends.surjective d
    cases b <;> by_cases ha : a = e <;> simp [ha, M.edgeAt]
  rw [show (fun j => decide (star v j = e)) = _ from funext (fun j => he (v,j)),
    parity_xor, parity_one_dart, parity_one_dart]

/-- An alternate path provides a mod-two circulation containing the distinguished edge. -/
theorem circulation_of_alternate_path [DecidableEq V] [DecidableEq E] (M : TreeCotree star F)
    (e : E) (h : Relation.ReflTransGen (stepWithout M e) (M.ends (e,false)).1 (M.ends (e,true)).1) :
    ∃ B : E → Bool, B e = true ∧ ∀ v, parity (fun j => B (star v j)) = false := by
  let x := (M.ends (e,false)).1
  let y := (M.ends (e,true)).1
  have walk {z : V} (hw : Relation.ReflTransGen (stepWithout M e) x z) :
      ∃ B : E → Bool, B e = false ∧ ∀ v, parity (fun j => B (star v j)) = (decide (v = x) ^^ decide (v = z)) := by
    induction hw with
    | refl => exact ⟨fun _ => false, rfl, by simp [parity]⟩
    | @tail u z _ step ih =>
      obtain ⟨B,hB,hp⟩ := ih
      obtain ⟨f,hf,b,hu,hz⟩ := step
      refine ⟨fun i => B i ^^ decide (i=f), by simp [hB,hf.symm], fun v => ?_⟩
      rw [parity_xor, hp, parity_edge M f v]
      have H : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide
      cases b
      · simp only [Bool.not_false] at hz
        simpa only [hu, hz] using H (decide (v=x)) (decide (v=u)) (decide (v=z))
      · simp only [Bool.not_true] at hz
        rw [hu,hz, Bool.xor_comm (decide (v=z))]
        exact H _ _ _
  obtain ⟨B,hB,hp⟩ := walk h
  refine ⟨fun i => B i ^^ decide (i=e), by simp [hB], fun v => ?_⟩
  rw [parity_xor, hp, parity_edge M e v]
  simp [x,y]

/-- If deleting each edge leaves an alternate path between its endpoints, its two faces are distinct. -/
theorem distinct_faces_of_no_primal_bridge (M : TreeCotree star F) (hb : NoPrimalBridge M) :
    ∀ d, M.face d ≠ M.face (next d) := by
  classical
  intro d h
  let e := star d.1 d.2
  obtain ⟨B,hB,hp⟩ := circulation_of_alternate_path M e (hb e)
  let bit := fun b : Bool => (if b then 1 else 0 : Fin 4)
  have H : ∀ a : Fin 3 → Bool, parity a = false → ∀ j,
      addColor (bit (a (j+1))) (bit (a (j+2))) = bit (a j) := by decide
  obtain ⟨f,hf⟩ := integrates_flow M (fun i => bit (B i)) (fun v => H _ (hp v))
  have z := hf d
  rw [← h, show star d.1 d.2 = e from rfl, hB] at z
  have zero : ∀ a, addColor a a = 0 := by decide
  rw [zero] at z
  exact (by decide : (0 : Fin 4) ≠ 1) z


theorem ends_ne (M : TreeCotree star F) (hinj : ∀ v, Function.Injective (star v)) (e : E) (b : Bool) :
    (M.ends (e,b)).1 ≠ (M.ends (e,!b)).1 := by
  intro h
  have he := (M.edgeAt e b).trans (M.edgeAt e (!b)).symm
  rw [h] at he
  have eq := M.ends.injective (Prod.ext h (hinj _ he))
  have := congrArg Prod.snd eq
  cases b <;> contradiction

/-- The ordinary simple graph on the primal vertices. -/
def primalGraph (M : TreeCotree star F) (hinj : ∀ v, Function.Injective (star v)) : SimpleGraph V where
  Adj u v := ∃ e, ∃ b : Bool, (M.ends (e,b)).1 = u ∧ (M.ends (e,!b)).1 = v
  symm := by
    rintro _ _ ⟨e,b,rfl,rfl⟩
    exact ⟨e,!b,rfl,by simp⟩
  loopless := by
    rintro _ ⟨e,b,h,t⟩
    exact ends_ne M hinj e b (h.trans t.symm)

/-- In a cubic graph, connectivity after every vertex deletion yields an alternate
path for every edge. The first step leaves the deleted endpoint along a different edge. -/
theorem no_primal_bridge_of_vertex_deletion (M : TreeCotree star F)
    (hinj : ∀ v, Function.Injective (star v))
    (hconn : ∀ v, ((primalGraph M hinj).induce {w | w ≠ v}).Connected) : NoPrimalBridge M := by
  intro e
  let s := M.ends (e,false)
  let a := s.1
  let b := (M.ends (e,true)).1
  let j := s.2 + 1
  obtain ⟨⟨f,t⟩,hd⟩ := M.ends.surjective (a,j)
  have hfa : (M.ends (f,t)).1 = a := by rw [hd]
  have hfj : star a j = f := by simpa only [hd] using M.edgeAt f t
  have hfe : f ≠ e := by
    intro he
    have hh : star a j = star a s.2 := hfj.trans (he.trans (M.edgeAt e false).symm)
    exact (by simp [j] : j ≠ s.2) (hinj _ hh)
  let w := (M.ends (f,!t)).1
  have hwa : w ≠ a := fun h => ends_ne M hinj f t (hfa.trans h.symm)
  have hba : b ≠ a := (ends_ne M hinj e false).symm
  let S := {u : V | u ≠ a}
  let u : S := ⟨w,hwa⟩
  let v : S := ⟨b,hba⟩
  let G := (primalGraph M hinj).induce S
  have walk := (G.reachable_iff_reflTransGen u v).mp ((hconn a).preconnected u v)
  have step (p q : S) (hpq : G.Adj p q) : stepWithout M e p.val q.val := by
    obtain ⟨g,z,hp,hq⟩ := hpq
    have hge : g ≠ e := by
      rintro rfl
      cases z
      · exact p.property hp.symm
      · exact q.property hq.symm
    exact ⟨g,hge,z,hp,hq⟩
  exact (Relation.ReflTransGen.single (show stepWithout M e a w from ⟨f,hfe,t,hfa,rfl⟩)).trans
    (walk.lift Subtype.val step)

/-- The only coloring input is the universal finite-hypermap four-color theorem. The
cubic graph has a genus-zero rotation with a fixed tree–cotree decomposition, and
deleting any one vertex leaves its ordinary primal graph connected. -/
theorem corollary_7_5_from_universal_4ct {V E F : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {star : V → Fin 3 → E} (M : TreeCotree star F)
    (hinj : ∀ v, Function.Injective (star v)) (hsphere : dartGenus (asDartMap M) = 0)
    (hconn : ∀ v, ((primalGraph M hinj).induce {w | w ≠ v}).Connected)
    (fourColor : FiniteHypermapFourColor) :
    let G := underlying (lineOrientation star hinj)
    IsLeast {k | WithPalette G k} 3 ∧ IsLeast {k | FromLists G k} 3 :=
  corollary_7_5_of_hypermap_four_color M hinj hsphere
    (distinct_faces_of_no_primal_bridge M (no_primal_bridge_of_vertex_deletion M hinj hconn)) fourColor

end MathPapers.Combinatorics.PlaneFourColorBridge
