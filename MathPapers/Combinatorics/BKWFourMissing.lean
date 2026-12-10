import MathPapers.Combinatorics.BKWFourWeights

/-! A rank missing from a column of a Latin rectangle on n+1 symbols is
missing from some row. The four-column interpolation then forces distinct
left ranks and the prescribed column omissions. -/
namespace MathPapers.Combinatorics.BKWFourMissing

open Finset BKWFourWeights
open scoped BigOperators

theorem missing_in_row {n : ℕ} (a : Fin n → Fin (n+1)) (e : Fin n → Fin n → Fin (n+1))
    (rows : ∀ i, Function.Surjective (Fin.cons (a i) (e i)))
    (cols : ∀ j, Function.Injective (fun i => e i j)) (j : Fin n) :
    ∃ k, ∀ i, e i j ≠ a k := by
  have absent : ¬Function.Surjective (fun i => e i j) := by
    intro full
    have := Fintype.card_le_of_surjective _ full
    simp at this
  unfold Function.Surjective at absent
  push_neg at absent
  obtain ⟨z,hz⟩ := absent
  by_contra! h
  have never (i) : a i ≠ z := by
    intro eq
    obtain ⟨w,hw⟩ := h i
    exact hz w (hw.trans eq)
  have pick (i) : ∃ t, e i t = z := by
    obtain ⟨t,ht⟩ := rows i z
    refine Fin.cases (fun eq => False.elim (never i (by simpa using eq))) (fun v eq => ⟨v,by simpa using eq⟩) t ht
  choose p hp using pick
  have inject : Function.Injective p := by
    intro i k eq
    apply cols (p i)
    exact (hp i).trans (by simpa [eq] using (hp k).symm)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inject j
  exact hz i (by simpa [hi] using hp i)

def Forced (a : Fin 4 → Fin 5) (e : Fin 4 → Fin 4 → Fin 5) : Prop :=
  Function.Injective a ∧ ∀ i j, e i j ≠ j.castSucc

instance (a : Fin 4 → Fin 5) (e : Fin 4 → Fin 4 → Fin 5) : Decidable (Forced a e) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem forced_of_nonzero (a : Fin 4 → Fin 5) (e : Fin 4 → Fin 4 → Fin 5)
    (low : ∀ i, (a i).val < 4)
    (rows : ∀ i, Function.Surjective (Fin.cons (a i) (e i)))
    (cols : ∀ j, Function.Injective (fun i => e i j))
    (nz : ∀ j, column j a (fun i => e i j) ≠ 0) : Forced a e := by
  choose k miss using fun j => missing_in_row a e rows cols j
  let f (i : Fin 4) : Fin 4 := ⟨(a i).val,low i⟩
  have unique (j i) (same : f i = j) : i = k j := by
    by_contra ne
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq ne
    have eq : (a i).val = j.val := congrArg Fin.val same
    apply nz j
    rw [column_value j a _ (k j) (cols j) (miss j),
      prod_eq_zero (mem_univ l) (by rw [hl,eq]; simp),mul_zero]
  have inj : Function.Injective f := by
    intro i l eq
    exact (unique (f l) i eq).trans (unique (f l) l rfl).symm
  refine ⟨fun i l eq => inj (Fin.ext (congrArg (fun t : Fin 5 => t.val) eq)),?_⟩
  intro i j
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj j
  have hk := unique j u hu
  have val : (a u).val = j.val := congrArg Fin.val hu
  have cast : a (k j) = j.castSucc := by rw [←hk]; exact Fin.ext val
  exact cast ▸ miss j i

def unit (j : Fin 4) : ℤ := ![-6,2,-2,6] j

theorem erased_product (j k : Fin 4) (a : Fin 4 → Fin 5)
    (low : ∀ i, (a i).val < 4) (inj : Function.Injective a) (hit : a k = j.castSucc) :
    (∏ l : Fin 3, ((j.val : ℤ)-(a (k.succAbove l)).val)) = unit j := by
  let f (l : Fin 3) : Fin 4 := ⟨(a (k.succAbove l)).val,low _⟩
  have fi : Function.Injective f := by
    intro u v eq; exact Fin.succAbove_right_injective (p := k) (inj (Fin.ext (congrArg (fun t : Fin 4 => t.val) eq)))
  have im : univ.image f = univ.erase j := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨l,_,rfl⟩ := mem_image.mp hx
      refine mem_erase.mpr ⟨fun eq => ?_,mem_univ _⟩
      apply Fin.succAbove_ne k l
      apply inj
      rw [hit]
      exact Fin.ext (congrArg (fun t : Fin 4 => t.val) eq)
    · rw [card_image_of_injective _ fi]
      simp
  have eq := prod_image (f := fun x : Fin 4 => (j.val : ℤ)-x.val) (s := univ) (g := f) fi.injOn
  rw [im] at eq
  exact eq.symm.trans ((by decide : ∀ z : Fin 4, (∏ x ∈ univ.erase z, ((z.val : ℤ)-x.val)) = unit z) j)

theorem product_columns (a : Fin 4 → Fin 5) (e : Fin 4 → Fin 4 → Fin 5)
    (low : ∀ i, (a i).val < 4) (rows : ∀ i, Function.Surjective (Fin.cons (a i) (e i)))
    (cols : ∀ j, Function.Injective (fun i => e i j)) :
    (∏ j, column j a (fun i => e i j)) = if Forced a e then 20160^4*144 else 0 := by
  split
  · rename_i h
    let f (i : Fin 4) : Fin 4 := ⟨(a i).val,low i⟩
    have inj : Function.Injective f := fun _ _ eq => h.1 (Fin.ext (congrArg (fun t : Fin 4 => t.val) eq))
    have term (j : Fin 4) : column j a (fun i => e i j) = 20160 * unit j := by
      obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj j
      have hit : a k = j.castSucc := Fin.ext (congrArg (fun t : Fin 4 => t.val) hk)
      rw [column_value j a _ k (cols j) (fun u => hit.symm ▸ h.2 u j),erased_product j k a low h.1 hit]
    rw [prod_congr rfl (fun j _ => term j)]
    decide
  · rename_i no
    apply Classical.byContradiction
    intro h
    exact no (forced_of_nonzero a e low rows cols (fun j => (prod_ne_zero_iff.mp h) j (mem_univ _)))

end MathPapers.Combinatorics.BKWFourMissing
