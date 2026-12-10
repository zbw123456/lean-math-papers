import Mathlib.GroupTheory.Perm.Fin

/-! Local tournament directions, relabelling and the parity of backwards edges.
A transposition proof for Häggkvist–Janssen, Lemma 2.2, as used in CGMN, Lemma 10. -/
namespace MathPapers.Combinatorics.CGMNTournament

open Finset
variable {n : ℕ}

@[ext]
structure Draw (n : ℕ) where
  arc : Fin n → Fin n → Bool
  loop : ∀ x, arc x x = false
  reverse : ∀ {x y}, x ≠ y → arc y x = !(arc x y)

instance : Finite (Draw n) := Finite.of_injective Draw.arc fun _ _ h => Draw.ext h

def out (d : Draw n) (x : Fin n) := univ.filter (fun y => d.arc x y)

def degree (d : Draw n) (x : Fin n) := (out d x).card

def relabel (d : Draw n) (p : Equiv.Perm (Fin n)) : Draw n where
  arc x y := d.arc (p x) (p y)
  loop x := d.loop (p x)
  reverse h := d.reverse (p.injective.ne h)

theorem degree_relabel (d : Draw n) (p : Equiv.Perm (Fin n)) (x : Fin n) :
    degree (relabel d p) x = degree d (p x) := by
  have eq : (out (relabel d p) x).image p = out d (p x) := by
    ext y
    simp only [mem_image, out, mem_filter, mem_univ, true_and, relabel]
    refine ⟨?_,fun h => ⟨p.symm y,by simpa using h,p.apply_symm_apply y⟩⟩
    rintro ⟨x,h,rfl⟩
    exact h
  unfold degree
  rw [← eq,card_image_of_injective _ p.injective]

theorem swap_degrees (d : Draw n) {a b : Fin n} (same : degree d a = degree d b) :
    degree (relabel d (Equiv.swap a b)) = degree d := by
  funext x
  rw [degree_relabel]
  rcases eq_or_ne x a with rfl | ha
  · simpa using same.symm
  rcases eq_or_ne x b with rfl | hb
  · simpa using same
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

def weight (d : Draw n) (x y : Fin n) : ℤ :=
  if x=y then 0 else if d.arc x y then 1 else -1

theorem weight_swap (d : Draw n) (x y : Fin n) : weight d x y = -weight d y x := by
  by_cases h : x=y
  · simp [weight,h]
  · cases hxy : d.arc x y <;> simp [weight,h,Ne.symm h,d.reverse h,hxy]

def sign (d : Draw n) : ℤ := ∏ x, ∏ y ∈ Ioi x, weight d x y

theorem weight_relabel (d : Draw n) (p : Equiv.Perm (Fin n)) (x y : Fin n) :
    weight (relabel d p) x y = weight d (p x) (p y) := by simp [weight,relabel]

theorem sign_relabel (d : Draw n) (p : Equiv.Perm (Fin n)) :
    sign (relabel d p) = (p.sign : ℤ) * sign d := by
  simp only [sign,weight_relabel]
  exact p.prod_Ioi_comp_eq_sign_mul_prod (weight_swap d)

theorem sign_swap (d : Draw n) {a b : Fin n} (h : a ≠ b) :
    sign (relabel d (Equiv.swap a b)) = -sign d := by
  rw [sign_relabel, Equiv.Perm.sign_swap h]
  simp

def backwards (d : Draw n) := ∑ x, ((Ioi x).filter (fun y => d.arc x y = false)).card

theorem sign_backwards (d : Draw n) : sign d = (-1 : ℤ)^backwards d := by
  unfold sign backwards
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro x _
  rw [← prod_const]
  rw [prod_filter]
  apply prod_congr rfl
  intro y hy
  have ne := (mem_Ioi.mp hy).ne
  cases hd : d.arc x y <;> simp [weight,ne,hd]


def ordered (d : Draw n) := ∃ p : Equiv.Perm (Fin n), ∀ x y, d.arc x y = decide (p y < p x)

def ofOrder (p : Equiv.Perm (Fin n)) : Draw n where
  arc x y := decide (p y < p x)
  loop _ := by simp
  reverse := by
    intro x y ne
    have := p.injective.ne ne
    rcases lt_or_gt_of_ne this with h | h <;> simp [h,not_lt_of_gt h]

theorem below_card (p : Equiv.Perm (Fin n)) (x : Fin n) :
    (univ.filter (fun y => p y < p x)).card = (p x).val := by
  have eq : (univ.filter (fun y => p y < p x)).image p = Iio (p x) := by
    ext y
    simp only [mem_image,mem_filter,mem_univ,true_and,mem_Iio]
    exact ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨p.symm y,by simpa using h,p.apply_symm_apply y⟩⟩
  rw [← Fin.card_Iio (p x),← eq,card_image_of_injective _ p.injective]

theorem degree_ofOrder (p : Equiv.Perm (Fin n)) (x : Fin n) :
    degree (ofOrder p) x = (p x).val := by simpa [degree,out,ofOrder] using below_card p x

theorem degree_lt (d : Draw n) (x : Fin n) : degree d x < n := by
  have sub : out d x ⊂ univ :=
    ssubset_iff_of_subset (subset_univ _)|>.2 ⟨x,mem_univ _,by simp [out,d.loop]⟩
  simpa [degree] using card_lt_card sub

def score (d : Draw n) (x : Fin n) : Fin n := ⟨degree d x,degree_lt d x⟩

theorem ordered_of_distinct (d : Draw n) (distinct : Function.Injective (degree d)) : ordered d := by
  have inj : Function.Injective (score d) := fun _ _ h => distinct (congrArg Fin.val h)
  let p := Equiv.ofBijective (score d) ⟨inj,Finite.surjective_of_injective inj⟩
  have rank (x) : (p x).val = degree d x := rfl
  suffices all : ∀ k x, degree d x = k → ∀ y, d.arc x y = decide (p y < p x) from
    ⟨p,fun x => all _ x rfl⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x kx
    have sub : univ.filter (fun y => p y < p x) ⊆ out d x := by
      intro y hy
      have lt := (mem_filter.mp hy).2
      have smaller : degree d y < k := by simpa only [← kx,← rank] using lt
      have reverse := ih _ smaller y rfl x
      have xy : x ≠ y := fun e => lt.ne ((congrArg p e).symm)
      rw [d.reverse xy,decide_eq_false (not_lt_of_gt lt)] at reverse
      simpa [out] using reverse
    have eq := eq_of_subset_of_card_le sub (by rw [below_card,rank]; rfl)
    intro y
    have hmem : (p y < p x) ↔ d.arc x y = true := by
      simpa [out] using (show y ∈ univ.filter (fun z => p z < p x) ↔ y ∈ out d x from eq ▸ Iff.rfl)
    cases hd : d.arc x y <;> simp_all

theorem repeated_of_not_ordered (d : Draw n) (h : ¬ordered d) :
    ∃ a b, a ≠ b ∧ degree d a = degree d b := by
  by_contra! no
  exact h (ordered_of_distinct d fun a b eq => by_contra fun ne => no a b ne eq)

theorem ordered_unique (d : Draw n) (p : Equiv.Perm (Fin n))
    (h : ∀ x, degree d x = (p x).val) : d = ofOrder p := by
  have inj : Function.Injective (degree d) := fun x y e => p.injective (Fin.ext ((h x).symm.trans (e.trans (h y))))
  obtain ⟨q,hq⟩ := ordered_of_distinct d inj
  have eq : d = ofOrder q := Draw.ext (funext fun x => funext (hq x))
  rw [eq]
  congr 1
  ext x
  exact (degree_ofOrder q x).symm.trans (eq ▸ h x)


theorem ordered_iff (d : Draw n) : ordered d ↔ Function.Injective (degree d) := by
  refine ⟨?_,ordered_of_distinct d⟩
  rintro ⟨p,hp⟩ x y eq
  have eqd : d = ofOrder p := Draw.ext (funext fun x => funext (hp x))
  rw [eqd,degree_ofOrder,degree_ofOrder] at eq
  exact p.injective (Fin.ext eq)

theorem ordered_iff_transitive (d : Draw n) :
    ordered d ↔ ∀ x y z, d.arc x y = true → d.arc y z = true → d.arc x z = true := by
  constructor
  · rintro ⟨p,h⟩ x y z hxy hyz
    simp only [h,decide_eq_true_eq] at *
    exact lt_trans hyz hxy
  · intro trans
    have drops {x y : Fin n} (xy : d.arc x y = true) : degree d y < degree d x := by
      apply card_lt_card
      apply (ssubset_iff_of_subset _).2
      · exact ⟨y,mem_filter.mpr ⟨mem_univ _,xy⟩,by simp [out,d.loop]⟩
      · exact fun z hz => mem_filter.mpr ⟨mem_univ _,trans x y z xy (mem_filter.mp hz).2⟩
    apply ordered_of_distinct
    intro x y heq
    by_contra ne
    cases hxy : d.arc x y with
    | true => exact (drops hxy).ne heq.symm
    | false =>
      have hyx : d.arc y x = true := by simp [d.reverse ne,hxy]
      exact (drops hyx).ne heq

theorem swap_twice (d : Draw n) (a b : Fin n) :
    relabel (relabel d (Equiv.swap a b)) (Equiv.swap a b) = d := by
  ext x y
  simp [relabel]

end MathPapers.Combinatorics.CGMNTournament
