import MathPapers.Combinatorics.GraphIdeals

/-! # The Kleitman–Lovász clique ideal (Alon, Theorem 9.2)

Following Lovász, Stable sets and polynomials, Theorem 2.4, collapse diagonals
one at a time and divide off a star. Colors are independent indeterminates:
identification consequently works over arbitrary fields.
-/

open MvPolynomial MathPapers.Combinatorics.AlonGraphIdeals

namespace MathPapers.Combinatorics.AlonCliqueColor

variable {V W K : Type*} [Field K]

/-- The complete-graph polynomial in the vertex order of the given list. -/
noncomputable def cliqueProduct (K : Type*) [Field K] {V : Type*} : List V → MvPolynomial V K
  | [] => 1
  | x :: xs => (xs.map (fun y => X x - X y)).prod * cliqueProduct K xs

noncomputable def cliqueIdeal (K V : Type*) [Field K] (k : ℕ) : Ideal (MvPolynomial V K) :=
  Ideal.span {p | ∃ l : List V, l.length = k + 1 ∧ p = cliqueProduct K l}

def Vanishes (k : ℕ) (p : MvPolynomial V K) : Prop := ∀ c : V → Fin k, rename c p = 0

theorem rename_cliqueProduct (f : V → W) (l : List V) :
    rename f (cliqueProduct K l) = cliqueProduct K (l.map f) := by
  induction l with
  | nil => simp [cliqueProduct]
  | cons a l ih => simp [cliqueProduct, map_list_prod, List.map_map, Function.comp_def, ih]

theorem cliqueProduct_duplicate (l : List V) (h : ¬ l.Nodup) : cliqueProduct K l = 0 := by
  classical
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a ∈ l
    · have hz : (l.map (fun b => (X a - X b : MvPolynomial V K))).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, sub_self _⟩)
      simp [cliqueProduct, hz]
    · simp [cliqueProduct, ih (fun hn => h (List.nodup_cons.mpr ⟨ha, hn⟩))]

theorem rename_mem_cliqueIdeal (f : V → W) {k : ℕ} {p : MvPolynomial V K}
    (hp : p ∈ cliqueIdeal K V k) : rename f p ∈ cliqueIdeal K W k := by
  change p ∈ Ideal.comap (rename f).toRingHom (cliqueIdeal K W k)
  refine (Ideal.span_le.mpr ?_) hp
  rintro _ ⟨l, hl, rfl⟩
  change rename f (cliqueProduct K l) ∈ cliqueIdeal K W k
  rw [rename_cliqueProduct]
  exact Ideal.subset_span ⟨l.map f, by simpa using hl, rfl⟩

theorem vanishes_of_mem {k : ℕ} {p : MvPolynomial V K} (hp : p ∈ cliqueIdeal K V k) : Vanishes k p := by
  intro c
  change p ∈ RingHom.ker (rename c).toRingHom
  refine (Ideal.span_le.mpr ?_) hp
  rintro _ ⟨l, hl, rfl⟩
  change rename c (cliqueProduct K l) = 0
  rw [rename_cliqueProduct]
  apply cliqueProduct_duplicate
  intro h
  have := h.length_le_card
  simp [hl] at this

theorem vanishes_rename {k : ℕ} {p : MvPolynomial V K} (hp : Vanishes k p) (f : V → W) :
    Vanishes k (rename f p) := fun c => by rw [rename_rename]; exact hp _

/-- The difference between a polynomial and a substitution is divisible by d
if every substituted variable differs from the old one by a multiple of d. -/
theorem dvd_sub_rename (d : MvPolynomial V K) (r : V → V) (hr : ∀ j, d ∣ X j - X (r j))
    (p : MvPolynomial V K) : d ∣ p - rename r p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul, rename_X, show p * X j - rename r p * X (r j) =
      (p - rename r p) * X j + rename r p * (X j - X (r j)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hr j) _)

noncomputable def star (K : Type*) [Field K] (s : Finset V) : MvPolynomial (Option V) K :=
  ∏ i ∈ s, (X none - X (some i))

/-- Growing a k-clique by the distinguished vertex uses one factor of the star per vertex. -/
theorem star_clique_mem [Fintype V] (l : List V) {k : ℕ} (hl : l.length = k + 1) :
    star K Finset.univ * rename some (cliqueProduct K l) ∈ cliqueIdeal K (Option V) (k+1) := by
  classical
  by_cases hn : l.Nodup
  · have hd := Finset.prod_dvd_prod_of_subset l.toFinset Finset.univ
        (fun i => (X none - X (some i) : MvPolynomial (Option V) K)) (Finset.subset_univ _)
    rw [List.prod_toFinset _ hn] at hd
    obtain ⟨a, ha⟩ := hd
    rw [star, ha, mul_right_comm, rename_cliqueProduct]
    apply Ideal.mul_mem_right
    apply Ideal.subset_span
    refine ⟨none :: l.map some, by simp [hl], ?_⟩
    simp [cliqueProduct, List.map_map, Function.comp_def]
  · simp [cliqueProduct_duplicate l hn]

theorem star_lift_mem [Fintype V] {k : ℕ} {q : MvPolynomial V K} (hq : q ∈ cliqueIdeal K V k) :
    star K Finset.univ * rename some q ∈ cliqueIdeal K (Option V) (k+1) := by
  induction hq using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨l, hl, rfl⟩ := hg
    exact star_clique_mem l hl
  | zero => simp
  | add a b _ _ ha hb => simpa [mul_add] using (cliqueIdeal K (Option V) (k+1)).add_mem ha hb
  | smul a b _ hb =>
    change _ * rename some (a * b) ∈ _
    rw [map_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hb


/-- Induction hypothesis for all palette sizes at a given vertex type. -/
def Complete (K V : Type*) [Field K] : Prop :=
  ∀ (k : ℕ) (p : MvPolynomial V K), Vanishes k p → p ∈ cliqueIdeal K V k

theorem diagonal_remainder [DecidableEq V] (hV : Complete K V) {k : ℕ}
    {p : MvPolynomial (Option V) K} (hp : Vanishes k p) (S : Finset V) :
    ∃ q, p - star K S * q ∈ cliqueIdeal K (Option V) k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p, by simp [star]⟩
  | insert i S hi ih =>
    obtain ⟨q, hq⟩ := ih
    let down : Option V → V := fun a => a.getD i
    let up : V → Option V := fun j => if j = i then none else some j
    let r := up ∘ down
    have rn : r none = none := by simp [r, up, down]
    have rs (j : V) (hj : j ≠ i) : r (some j) = some j := by simp [r, up, down, hj]
    have hstar : rename r (star K S) = star K S := by
      simp only [star, map_prod, map_sub, rename_X, rn]
      exact Finset.prod_congr rfl fun j hj => by rw [rs j (fun h => hi (h ▸ hj))]
    have hvan : Vanishes k (star K S * q) := by
      intro c
      have h := vanishes_of_mem hq c
      rw [map_sub, hp c, zero_sub, neg_eq_zero] at h
      exact h
    have hdiag := rename_mem_cliqueIdeal up (hV k _ (vanishes_rename hvan down))
    rw [rename_rename] at hdiag
    change rename r (star K S * q) ∈ _ at hdiag
    rw [map_mul, hstar] at hdiag
    have hdiv : X none - X (some i) ∣ q - rename r q := by
      apply dvd_sub_rename
      intro j
      cases j with
      | none => simp [rn]
      | some j =>
        by_cases hj : j = i
        · subst j
          simp only [r, Function.comp_apply, down, Option.getD_some, up, if_pos rfl]
          exact dvd_sub_comm.mpr dvd_rfl
        · simp [rs _ hj]
    obtain ⟨q', heq⟩ := hdiv
    refine ⟨q', ?_⟩
    rw [show star K (insert i S) = (X none - X (some i)) * star K S by simp [star, hi]]
    have ident : p - (X none - X (some i)) * star K S * q' =
        (p - star K S * q) + star K S * rename r q := by
      linear_combination star K S * heq
    rw [ident]
    exact (cliqueIdeal K (Option V) k).add_mem hq hdiag

theorem option_rename (f : V → W) (q : MvPolynomial (Option V) K) :
    optionEquivLeft K W (rename (Option.map f) q) =
      Polynomial.map (rename f).toRingHom (optionEquivLeft K V q) := by
  induction q using MvPolynomial.induction_on with
  | C => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    cases j <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem option_some (q : MvPolynomial V K) :
    optionEquivLeft K V (rename some q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, optionEquivLeft_X_some]

theorem star_times_quotient [Fintype V] {k : ℕ} (hV : Complete K V)
    (q : MvPolynomial (Option V) K) (hq : Vanishes (k+1) (star K Finset.univ * q)) :
    star K Finset.univ * q ∈ cliqueIdeal K (Option V) (k+1) := by
  classical
  let q' := optionEquivLeft K V q
  have hcoeff (t : ℕ) : q'.coeff t ∈ cliqueIdeal K V k := by
    apply hV
    intro c
    let e := finSuccEquiv k
    have he := hq (e.symm ∘ Option.map c)
    have he' := congrArg (rename e) he
    simp only [rename_rename, Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp,
      map_zero] at he'
    have hz : rename (Option.map c) (star K Finset.univ * q) = 0 := by
      simpa [Function.comp_def] using he'
    have hstar : rename (Option.map c) (star K Finset.univ) ≠ 0 := by
      simp only [star, map_prod, map_sub, rename_X, Option.map_none, Option.map_some,
        Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, sub_ne_zero]
      intro i h
      exact Option.noConfusion (X_injective h)
    rw [map_mul] at hz
    have hq0 := (mul_eq_zero.mp hz).resolve_left hstar
    have hmap := congrArg (optionEquivLeft K (Fin k)) hq0
    rw [option_rename, map_zero] at hmap
    simpa [Polynomial.coeff_map] using congrArg (fun P : Polynomial (MvPolynomial (Fin k) K) => P.coeff t) hmap
  have hrep : q = ∑ t ∈ q'.support, rename some (q'.coeff t) * X none ^ t := by
    apply (optionEquivLeft K V).injective
    simpa only [map_sum, map_mul, map_pow, option_some, optionEquivLeft_X_none] using q'.as_sum_support_C_mul_X_pow
  rw [hrep, Finset.mul_sum]
  refine Ideal.sum_mem _ fun t _ => ?_
  rw [← mul_assoc]
  exact Ideal.mul_mem_right _ _ (star_lift_mem (hcoeff t))

theorem complete_option [Fintype V] (hV : Complete K V) : Complete K (Option V) := by
  classical
  intro k p hp
  cases k with
  | zero =>
    have h1 : (1 : MvPolynomial (Option V) K) ∈ cliqueIdeal K (Option V) 0 :=
      Ideal.subset_span ⟨[none], rfl, by simp [cliqueProduct]⟩
    simpa using (cliqueIdeal K (Option V) 0).mul_mem_left p h1
  | succ k =>
    obtain ⟨q, hq⟩ := diagonal_remainder hV hp Finset.univ
    have hv : Vanishes (k+1) (star K Finset.univ * q) := by
      intro c
      have he := vanishes_of_mem hq c
      rwa [map_sub, hp c, zero_sub, neg_eq_zero] at he
    have ha := (cliqueIdeal K (Option V) (k+1)).add_mem hq (star_times_quotient hV q hv)
    simpa using ha

theorem complete_finite [Finite V] : Complete K V := by
  refine Finite.induction_empty_option (P := fun A => Complete K A) ?_ ?_ (fun _h => complete_option _h) V
  · intro α β e h k p hp
    have hmem := rename_mem_cliqueIdeal e (h k _ (vanishes_rename hp e.symm))
    simpa only [rename_rename, Equiv.self_comp_symm, rename_id_apply] using hmem
  · intro k p hp
    let c : PEmpty → Fin k := PEmpty.elim
    exact (show p = 0 from (rename_injective c (fun x => x.elim)).eq_iff.mp
      (by simpa only [map_zero] using hp c)) ▸ Ideal.zero_mem _


theorem graph_vanishes_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V) (k : ℕ) :
    Vanishes k (graphPolynomial K G) ↔ ¬ AdmitsColoring G k := by
  classical
  have hcolor (c : V → Fin k) :
      rename c (graphPolynomial K G) ≠ 0 ↔ ∀ i j, G.Adj i j → c i ≠ c j := by
    simp only [graphPolynomial, map_prod, map_sub, rename_X, Finset.prod_ne_zero_iff, sub_ne_zero,
      X_injective.ne_iff]
    constructor
    · intro h i j hij
      rcases lt_or_gt_of_ne hij.ne with hlt | hgt
      · exact h (i,j) ((mem_edgePairs ..).mpr ⟨hlt, hij⟩)
      · exact (h (j,i) ((mem_edgePairs ..).mpr ⟨hgt, hij.symm⟩)).symm
    · intro h e he
      exact h _ _ ((mem_edgePairs ..).mp he).2
  constructor
  · rintro h ⟨c, hc⟩
    exact (hcolor c).mpr hc (h c)
  · intro h c
    by_contra hc
    exact h ⟨c, (hcolor c).mp hc⟩

/-- Kleitman–Lovász for any finite ordered vertex set and coefficient field. -/
theorem graph_mem_cliqueIdeal_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V) (k : ℕ) :
    ¬ AdmitsColoring G k ↔ graphPolynomial K G ∈ cliqueIdeal K V k := by
  rw [← graph_vanishes_iff (K := K)]
  exact ⟨complete_finite k _, vanishes_of_mem⟩


theorem cliqueProduct_perm_dvd {l m : List V} (h : l.Perm m) :
    cliqueProduct K l ∣ cliqueProduct K m := by
  induction h with
  | nil => exact dvd_refl _
  | cons a h ih =>
    simp only [cliqueProduct, (h.map (fun j => (X a - X j : MvPolynomial V K))).prod_eq]
    exact mul_dvd_mul_left _ ih
  | swap a b l =>
    refine ⟨-1, ?_⟩
    simp only [cliqueProduct, List.map_cons, List.prod_cons]
    ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- The complete graph on S with isolated vertices outside S. -/
def cliqueOn (S : Finset V) : SimpleGraph V where
  Adj i j := i ∈ S ∧ j ∈ S ∧ i ≠ j
  symm := fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless := fun _ h => h.2.2 rfl

theorem sorted_cliqueProduct [Fintype V] [LinearOrder V] (l : List V) (hl : l.Pairwise (· < ·)) :
    cliqueProduct K l = graphPolynomial K (cliqueOn l.toFinset) := by
  classical
  induction l with
  | nil =>
    have h : edgePairs (cliqueOn (∅ : Finset V)) = ∅ := by
      ext; simp [mem_edgePairs, cliqueOn]
    simp [cliqueProduct, graphPolynomial, h]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    let T := l.toFinset
    have hmin (x) (hx : x ∈ T) : a < x := ha x (List.mem_toFinset.mp hx)
    have haT : a ∉ T := fun h => lt_irrefl _ (hmin _ h)
    have hpair : edgePairs (cliqueOn (insert a T)) =
        T.image (Prod.mk a) ∪ edgePairs (cliqueOn T) := by
      ext ⟨x,y⟩
      simp only [mem_edgePairs, cliqueOn, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, hxa | hx, hya | hy, _⟩
        · exact (hxy.ne (hxa.trans hya.symm)).elim
        · exact Or.inl ⟨y, hy, hxa.symm, rfl⟩
        · exact (not_lt_of_ge (hya ▸ (hmin x hx).le) hxy).elim
        · exact Or.inr ⟨hxy, hx, hy, hxy.ne⟩
      · rintro (⟨z, hz, rfl, rfl⟩ | ⟨hxy, hx, hy, _⟩)
        · exact ⟨hmin z hz, Or.inl rfl, Or.inr hz, (hmin z hz).ne⟩
        · exact ⟨hxy, Or.inr hx, Or.inr hy, hxy.ne⟩
    have hd : Disjoint (T.image (Prod.mk a)) (edgePairs (cliqueOn T)) := by
      apply Finset.disjoint_left.mpr
      rintro _ hx hy
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      exact haT ((mem_edgePairs _ _).mp hy).2.1
    rw [cliqueProduct, ih hl, graphPolynomial, List.toFinset_cons]
    change _ = ∏ e ∈ edgePairs (cliqueOn (insert a T)), (X e.1 - X e.2)
    rw [hpair, Finset.prod_union hd, Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    rw [List.prod_toFinset _ (hl.imp (fun he => ne_of_lt he))]

/-- The original ideal has one graph generator per (k+1)-vertex subset. -/
theorem cliqueIdeal_eq_graph_span [Fintype V] [LinearOrder V] (k : ℕ) :
    cliqueIdeal K V k = Ideal.span {p | ∃ S : Finset V, S.card = k+1 ∧ p = graphPolynomial K (cliqueOn S)} := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    by_cases hn : l.Nodup
    · let S := l.toFinset
      have hp : (S.sort (· ≤ ·)).Perm l := (S.sort_perm_toList (· ≤ ·)).trans (List.toFinset_toList hn)
      apply Ideal.mem_of_dvd _ (cliqueProduct_perm_dvd hp)
      rw [sorted_cliqueProduct _ (Finset.sort_sorted_lt S), Finset.sort_toFinset]
      exact Ideal.subset_span ⟨S, (List.toFinset_card_of_nodup hn).trans hl, rfl⟩
    · rw [cliqueProduct_duplicate l hn]
      exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro _ ⟨S, hS, rfl⟩
    have he := sorted_cliqueProduct (K := K) _ (Finset.sort_sorted_lt S)
    rw [Finset.sort_toFinset] at he
    rw [← he]
    exact Ideal.subset_span ⟨S.sort (· ≤ ·), (Finset.length_sort _).trans hS, rfl⟩

theorem theorem_9_2 [Fintype V] [LinearOrder V] (G : SimpleGraph V) (k : ℕ) :
    ¬ AdmitsColoring G k ↔ graphPolynomial K G ∈
      Ideal.span {p | ∃ S : Finset V, S.card = k+1 ∧ p = graphPolynomial K (cliqueOn S)} := by
  rw [← cliqueIdeal_eq_graph_span (K := K) (V := V) k]
  exact graph_mem_cliqueIdeal_iff G k

end MathPapers.Combinatorics.AlonCliqueColor
