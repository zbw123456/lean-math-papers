import MathPapers.Combinatorics.ColoringApplications
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The hereditary density bound from a single plane dual

Orient a simple bipartite graph from A to B. Give each edge its left and right
face in a coherently oriented dual. The sphere's circulation/tension duality
is imposed only on this whole graph. On deleting edges the proof contracts
their duals; it does not require additional input about subgraphs.
-/

open MathPapers.Combinatorics.ColoringApplications

namespace MathPapers.Combinatorics.PlanarDualColoring

variable {A B E F : Type*}

noncomputable def boundary [Fintype E] [DecidableEq A] (a : E → A) :
    (E → ℚ) →ₗ[ℚ] (A → ℚ) where
  toFun x i := ∑ e, if a e = i then x e else 0
  map_add' x y := by
    ext i
    simp [ite_add_zero, Finset.sum_add_distrib]
  map_smul' k x := by
    ext i
    simp [Finset.mul_sum, mul_ite]

/-- Equality of the primal circulation space and dual tension space. Both
incidence equations use plus signs since all primal edges point from A to B. -/
def PlaneDual [Fintype E] [DecidableEq A] [DecidableEq B] (a : E → A) (b : E → B)
    (left right : E → F) : Prop :=
  ∀ x : E → ℚ, (boundary a x = 0 ∧ boundary b x = 0) ↔
    ∃ z : F → ℚ, ∀ e, x e = z (left e) - z (right e)

noncomputable def extend [DecidableEq E] (S : Finset E) (x : S → ℚ) (e : E) : ℚ :=
  if h : e ∈ S then x ⟨e,h⟩ else 0

def imageEnd [DecidableEq A] (a : E → A) (S : Finset E) (e : S) : S.image a :=
  ⟨a e, Finset.mem_image_of_mem _ e.property⟩

theorem restrict_boundary [Fintype E] [DecidableEq E] [DecidableEq A]
    (a : E → A) (S : Finset E) (x : S → ℚ) :
    boundary a (extend S x) = 0 ↔ boundary (imageEnd a S) x = 0 := by
  have hsum (i : A) : boundary a (extend S x) i = ∑ e : S, if a e = i then x e else 0 := by
    change (∑ e, if a e = i then extend S x e else 0) = _
    rw [show (∑ e : S, if a e = i then x e else 0) = _ from Finset.sum_attach_eq_sum_dite S (fun e => if a e = i then x e else 0)]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ S <;> simp [extend, he]
  have hsub (i : S.image a) : boundary (imageEnd a S) x i = boundary a (extend S x) i := by
    rw [hsum]
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, imageEnd, Subtype.ext_iff]
  constructor
  · intro h
    ext i
    rw [hsub, h]
    rfl
  · intro h
    ext i
    by_cases hi : i ∈ S.image a
    · exact (hsub ⟨i,hi⟩).symm.trans (congrFun h ⟨i,hi⟩)
    · rw [hsum]
      exact Finset.sum_eq_zero (fun e _ => if_neg (fun h : a e = i => hi (h ▸ Finset.mem_image_of_mem a e.property)))

/-- Contract the dual edges corresponding to deleted primal edges. The quotient
identifies precisely those faces on which all allowable potentials agree. -/
theorem dual_restriction [Fintype E] [DecidableEq E] [DecidableEq A] [DecidableEq B]
    (a : E → A) (b : E → B) (l r : E → F) (h : PlaneDual a b l r) (S : Finset E) :
    ∃ rel : Setoid F, PlaneDual (imageEnd a S) (imageEnd b S)
      (fun e => Quotient.mk rel (l e)) (fun e => Quotient.mk rel (r e)) := by
  let P := {z : F → ℚ // ∀ e ∉ S, z (l e) = z (r e)}
  let rel := Setoid.ker fun f : F => fun z : P => z.val f
  let q := Quotient.mk rel
  have outside (e : E) (he : e ∉ S) : q (l e) = q (r e) :=
    Quotient.sound (funext fun z => z.property e he)
  refine ⟨rel, fun x => ?_⟩
  rw [← restrict_boundary a S x, ← restrict_boundary b S x, h]
  constructor
  · rintro ⟨z, hz⟩
    have const (e : E) (he : e ∉ S) : z (l e) = z (r e) := by
      have heq := hz e
      simpa [extend, he, eq_comm (a := (0 : ℚ)), sub_eq_zero] using heq
    let u : P := ⟨z,const⟩
    have same (f : F) : z ((q f).out) = z f :=
      congrFun (show (fun t : P => t.val ((q f).out)) = (fun t : P => t.val f) from Quotient.mk_out f) u
    refine ⟨fun f => z f.out, ?_⟩
    intro e
    change _ = z ((q (l e)).out) - z ((q (r e)).out)
    rw [same, same]
    simpa [extend, e.property] using hz e
  · rintro ⟨z, hz⟩
    refine ⟨fun f => z (q f), fun e => ?_⟩
    by_cases he : e ∈ S
    · simpa [extend, he] using hz ⟨e,he⟩
    · simp [extend, he, outside e he]


theorem other_flow_edge [Fintype E] [DecidableEq A] (a : E → A) (x : E → ℚ)
    (ha : boundary a x = 0) (e : E) (he : x e ≠ 0) :
    ∃ d, d ≠ e ∧ a d = a e ∧ x d ≠ 0 := by
  classical
  by_contra! hn
  have hv : (∑ d, if a d = a e then x d else 0) = 0 := congrFun ha (a e)
  rw [Finset.sum_eq_single e] at hv
  · exact he (by simpa using hv)
  · intro d _ hne
    by_cases hd : a d = a e <;> simp [hd, hn d hne]
  · simp

/-- A nonzero circulation on a simple bipartite graph uses at least four edges. -/
theorem flow_support_four [Fintype E] [DecidableEq A] [DecidableEq B]
    (a : E → A) (b : E → B) (hs : Function.Injective (fun e => (a e,b e)))
    (x : E → ℚ) (ha : boundary a x = 0) (hb : boundary b x = 0)
    (h : ∃ e, x e ≠ 0) : 4 ≤ (Finset.univ.filter (fun e => x e ≠ 0)).card := by
  classical
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hji,haj,hj⟩ := other_flow_edge a x ha i hi
  obtain ⟨k,hki,hbk,hk⟩ := other_flow_edge b x hb i hi
  have hbj : b j ≠ b i := fun h => hji (hs (Prod.ext haj h))
  have hkj : k ≠ j := fun h => hbj (h ▸ hbk)
  obtain ⟨u,huj,hbu,hu⟩ := other_flow_edge b x hb j hj
  have hui : u ≠ i := fun h => hbj (h ▸ hbu.symm)
  have huk : u ≠ k := fun h => hbj ((h ▸ hbu.symm).trans hbk)
  have inc : ({u,k,j,i} : Finset E) ⊆ Finset.univ.filter (fun e => x e ≠ 0) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [hi,hj,hk,hu]
  simpa [hji,hki,hkj,huj,hui,huk] using Finset.card_le_card inc

def facialEdges [Fintype E] [DecidableEq F] (l r : E → F) (q : F) : Finset E :=
  Finset.univ.filter fun e => l e ≠ r e ∧ (l e = q ∨ r e = q)

def activeFaces [Fintype E] [Fintype F] [DecidableEq F] (l r : E → F) : Finset F :=
  Finset.univ.filter fun q => (facialEdges l r q).Nonempty

theorem active_face_four [Fintype E] [Fintype F] [DecidableEq F] [DecidableEq A] [DecidableEq B]
    (a : E → A) (b : E → B) (l r : E → F) (hd : PlaneDual a b l r)
    (hs : Function.Injective (fun e => (a e,b e))) {q : F} (hq : q ∈ activeFaces l r) :
    4 ≤ (facialEdges l r q).card := by
  classical
  let z (f : F) : ℚ := if f = q then 1 else 0
  let x (e : E) := z (l e) - z (r e)
  have supp (e : E) : x e ≠ 0 ↔ l e ≠ r e ∧ (l e = q ∨ r e = q) := by
    by_cases hl : l e = q <;> by_cases hr : r e = q <;> simp [x,z,hl,hr,Ne.symm]
  have heq : Finset.univ.filter (fun e => x e ≠ 0) = facialEdges l r q := by
    ext e
    simp [facialEdges,supp]
  obtain ⟨e,he⟩ := (Finset.mem_filter.mp hq).2
  have hb := (hd x).mpr ⟨z,fun _ => rfl⟩
  rw [← heq] at he ⊢
  exact flow_support_four a b hs x hb.1 hb.2 ⟨e,(Finset.mem_filter.mp he).2⟩

theorem face_incidence_bound [Fintype E] [Fintype F] [DecidableEq F] (l r : E → F) :
    ∑ q ∈ activeFaces l r, (facialEdges l r q).card ≤ 2 * Fintype.card E := by
  classical
  simp only [facialEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : E, 2 := Finset.sum_le_sum fun e _ => by
      rw [← Finset.card_filter]
      have inc : ((activeFaces l r).filter fun q => l e ≠ r e ∧ (l e = q ∨ r e = q))
          ⊆ {l e, r e} := by
        intro q hq
        rcases (Finset.mem_filter.mp hq).2.2 with h | h <;> simp [← h]
      exact (Finset.card_le_card inc).trans (by
        by_cases h : l e = r e <;> simp [h])
    _ = _ := by simp [Nat.mul_comm]

noncomputable def potentialDifference [DecidableEq F] (l r : E → F) (K : Finset F) :
    (K → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun g e := (if h : l e ∈ K then g ⟨l e,h⟩ else 0) -
    (if h : r e ∈ K then g ⟨r e,h⟩ else 0)
  map_add' x y := by
    ext e
    by_cases hl : l e ∈ K <;> by_cases hr : r e ∈ K <;> simp [hl,hr] <;> ring
  map_smul' k x := by
    ext e
    by_cases hl : l e ∈ K <;> by_cases hr : r e ∈ K <;> simp [hl,hr,mul_sub]

theorem dual_density [Fintype A] [Fintype B] [Fintype E] [Fintype F] [DecidableEq A]
    [DecidableEq B] [DecidableEq F] (a : E → A) (b : E → B) (l r : E → F)
    (hd : PlaneDual a b l r) (hs : Function.Injective (fun e => (a e,b e))) :
    Fintype.card E ≤ (Fintype.card A + Fintype.card B) * 2 := by
  classical
  let K := activeFaces l r
  let D := (boundary a).prod (boundary b)
  let T := potentialDifference l r K
  have inc : LinearMap.ker D ≤ LinearMap.range T := by
    intro x hx
    change (boundary a x, boundary b x) = 0 at hx
    obtain ⟨z,hz⟩ := (hd x).mp ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
    refine ⟨fun q => z q, funext fun e => ?_⟩
    rw [hz e]
    by_cases he : l e = r e
    · simp [T,potentialDifference,he]
    · have hl : l e ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e, by simp [facialEdges,he]⟩
      have hr : r e ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e, by simp [facialEdges,he]⟩
      simp [T,potentialDifference,hl,hr]
  have hk := (Submodule.finrank_mono inc).trans T.finrank_range_le
  have hr := (LinearMap.range D).finrank_le
  have hD := D.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Module.finrank_prod, Fintype.card_coe] at hk hr hD
  have hf := Finset.sum_le_sum fun q hq => active_face_four a b l r hd hs hq
  have hc := face_incidence_bound l r
  simp only [Finset.sum_const, smul_eq_mul] at hf
  change K.card * 4 ≤ _ at hf
  omega


/-- Every edge-subgraph inherits the density estimate from the original dual. -/
theorem hereditary_dual_density [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq A]
    [DecidableEq B] (a : E → A) (b : E → B) (l r : E → F)
    (hd : PlaneDual a b l r) (hs : Function.Injective (fun e => (a e,b e))) (S : Finset E) :
    S.card ≤ ((S.image a).card + (S.image b).card) * 2 := by
  classical
  obtain ⟨rel,hr⟩ := dual_restriction a b l r hd S
  letI : Fintype (Quotient rel) := Fintype.ofFinite _
  have hs' : Function.Injective (fun e : S => (imageEnd a S e, imageEnd b S e)) := by
    intro e d h
    apply Subtype.ext
    apply hs
    exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h))
  simpa using dual_density _ _ _ _ hr hs'

theorem ends_disjSum [DecidableEq A] [DecidableEq B] (a : E → A) (b : E → B) (S : Finset E) :
    ends (Sum.inl ∘ a) (Sum.inr ∘ b) S = (S.image a).disjSum (S.image b) := by
  ext v
  cases v <;> simp [ends,eq_comm]

/-- Alon 7.4 on a single plane dual, allowing isolated vertices and bridges. -/
theorem theorem_7_4_of_plane_dual [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    [DecidableEq A] [DecidableEq B] (a : E → A) (b : E → B) (l r : E → F)
    (hd : PlaneDual a b l r) (hs : Function.Injective (fun e => (a e,b e)))
    (L : A ⊕ B → Finset ℤ) (hL : ∀ v, 3 ≤ (L v).card) :
    ∃ c : A ⊕ B → ℤ, (∀ v, c v ∈ L v) ∧ ∀ e, c (.inl (a e)) ≠ c (.inr (b e)) := by
  classical
  refine sparse_bipartite_list_coloring (Sum.inl ∘ a) (Sum.inr ∘ b) (fun _ => Sum.inl_ne_inr)
    (Sum.elim (fun _ => false) (fun _ => true)) (fun _ => Bool.false_ne_true) 2 (fun S => ?_) L hL
  simpa [ends_disjSum] using hereditary_dual_density a b l r hd hs S


/-- Combinatorial data of a spherical embedding with a primal tree and a disjoint
dual tree in each connected component. The permutations turn around the two
bipartition classes in opposite directions. Paths are dual-tree paths to a root;
the order eliminates the complementary primal forest from leaves inward. -/
structure SphericalMap (a : E → A) (b : E → B) (F : Type*) where
  leftFace : E → F
  rightFace : E → F
  turnA : Equiv.Perm E
  turnB : Equiv.Perm E
  alongA : ∀ e, a (turnA e) = a e
  alongB : ∀ e, b (turnB e) = b e
  atA : ∀ e, leftFace (turnA e) = rightFace e
  atB : ∀ e, leftFace (turnB e) = rightFace e
  cotree : Finset E
  path : F → List (E × Bool)
  link : ∀ e ∈ cotree, path (leftFace e) = (e,true) :: path (rightFace e) ∨
    path (rightFace e) = (e,false) :: path (leftFace e)
  order : E → ℕ
  leaf : ∀ e ∉ cotree,
    (∀ d ≠ e, a d = a e → d ∈ cotree ∨ order d < order e) ∨
    (∀ d ≠ e, b d = b e → d ∈ cotree ∨ order d < order e)

/-- Circulation around an incident-vertex rotation telescopes. -/
theorem turns_balance [Fintype E] [DecidableEq A] (a : E → A) (l r : E → F)
    (turn : Equiv.Perm E) (ha : ∀ e, a (turn e) = a e) (hf : ∀ e, l (turn e) = r e)
    (z : F → ℚ) : boundary a (fun e => z (l e) - z (r e)) = 0 := by
  ext i
  change (∑ e, if a e = i then z (l e) - z (r e) else 0) = 0
  have hsum := Equiv.sum_comp turn (fun e => if a e = i then z (l e) else 0)
  simp only [ha,hf] at hsum
  have term (e : E) : (if a e = i then z (l e) - z (r e) else 0) =
      (if a e = i then z (l e) else 0) - (if a e = i then z (r e) else 0) := by
    by_cases h : a e = i <;> simp [h]
  simp only [term, Finset.sum_sub_distrib, hsum, sub_self]

def pathIntegral (x : E → ℚ) : List (E × Bool) → ℚ
  | [] => 0
  | (e,s) :: p => (if s then x e else -x e) + pathIntegral x p

/-- Spherical tree–cotree duality derived from rotations and leaf removal. -/
theorem map_plane_dual [Fintype E] [DecidableEq A] [DecidableEq B]
    (a : E → A) (b : E → B) (M : SphericalMap a b F) :
    PlaneDual a b M.leftFace M.rightFace := by
  intro x
  let gradient (z : F → ℚ) (e : E) := z (M.leftFace e) - z (M.rightFace e)
  have hA (z : F → ℚ) : boundary a (gradient z) = 0 :=
    turns_balance a _ _ M.turnA M.alongA M.atA z
  have hB (z : F → ℚ) : boundary b (gradient z) = 0 :=
    turns_balance b _ _ M.turnB M.alongB M.atB z
  constructor
  · rintro ⟨ha,hb⟩
    let z := fun q => pathIntegral x (M.path q)
    let residual := x - gradient z
    have za : boundary a residual = 0 := by simp [residual,ha,hA]
    have zb : boundary b residual = 0 := by simp [residual,hb,hB]
    have treeZero (e : E) (he : e ∈ M.cotree) : residual e = 0 := by
      change x e - (pathIntegral x (M.path _) - pathIntegral x (M.path _)) = 0
      rcases M.link e he with h | h <;> rw [h] <;> simp [pathIntegral]
    have allZero (e : E) : residual e = 0 := by
      induction e using (measure M.order).wf.induction with
      | h e ih =>
        by_cases he : e ∈ M.cotree
        · exact treeZero e he
        · by_contra hn
          rcases M.leaf e he with h | h
          · obtain ⟨d,hne,hs,hd⟩ := other_flow_edge a residual za e hn
            exact hd ((h d hne hs).elim (treeZero d) (ih d))
          · obtain ⟨d,hne,hs,hd⟩ := other_flow_edge b residual zb e hn
            exact hd ((h d hne hs).elim (treeZero d) (ih d))
    exact ⟨z, fun e => sub_eq_zero.mp (allZero e)⟩
  · rintro ⟨z,hz⟩
    have he : x = gradient z := funext hz
    exact he ▸ ⟨hA z,hB z⟩

/-- Alon 7.4. A finite simple bipartite graph presented by one spherical
tree–cotree embedding admits a proper coloring from lists of at least three. -/
theorem theorem_7_4 [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    [DecidableEq A] [DecidableEq B] (a : E → A) (b : E → B)
    (M : SphericalMap a b F) (hs : Function.Injective (fun e => (a e,b e)))
    (L : A ⊕ B → Finset ℤ) (hL : ∀ v, 3 ≤ (L v).card) :
    ∃ c : A ⊕ B → ℤ, (∀ v, c v ∈ L v) ∧ ∀ e, c (.inl (a e)) ≠ c (.inr (b e)) :=
  theorem_7_4_of_plane_dual a b _ _ (map_plane_dual a b M) hs L hL

end MathPapers.Combinatorics.PlanarDualColoring
