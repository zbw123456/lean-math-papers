import MathPapers.Combinatorics.BKWTwoBankMatching

/-! Each assigned neighbour either escapes the opposite palette or
copies its partner whenever the partner lies in the same palette. -/
namespace MathPapers.Combinatorics.BKWTwoBankProjection
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWTwoBankFixed BKWTwoBankMatching
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

def pick (A B : Finset ℕ) (u : ℕ) :=
  if h : (A \ B).Nonempty then (A \ B).min' h else project A u

theorem pick_mem (A B : Finset ℕ) (pos : A.Nonempty) (u : ℕ) : pick A B u∈A := by
  unfold pick
  split
  · exact (mem_sdiff.mp (min'_mem ..)).1
  · exact project_mem A pos u

theorem pick_mono (A B : Finset ℕ) : Monotone (pick A B) := by
  intro u v le
  unfold pick
  split
  · exact le_rfl
  · exact project_mono A le

theorem coincide (A B : Finset ℕ) (cap : B.card≤A.card) (u)
    (hu : u∈B) (ht : pick A B u∈B) : pick A B u=u := by
  by_cases h : (A \ B).Nonempty
  · rw [pick,dif_pos h] at ht
    exact ((mem_sdiff.mp (min'_mem _ h)).2 ht).elim
  · have eq : A=B := eq_of_subset_of_card_le
      (fun x hx => by by_contra no; exact h ⟨x,mem_sdiff.mpr ⟨hx,no⟩⟩) cap
    rw [pick,dif_neg h]
    exact project_fix _ u (eq.symm ▸ hu)

def partner (G : Multi n m) (x y : Fin n) :=
  let T := (nbr G univ y).erase x
  if h : T.Nonempty then T.min' h else x

theorem pair (G : Multi n m) (x y : Fin n) (hx : x∈nbr G univ y)
    (two : (nbr G univ y).card=2) : nbr G univ y={x,partner G x y} := by
  have eq : ((nbr G univ y).erase x).card=1 := by rw [card_erase_of_mem hx,two]
  obtain ⟨z,hz⟩ := card_eq_one.mp eq
  have p : partner G x y=z := by
    have nonempty : ((nbr G univ y).erase x).Nonempty := card_pos.mp (by omega)
    simp only [partner,dif_pos nonempty]
    exact mem_singleton.mp (hz ▸ min'_mem _ nonempty)
  rw [p,← hz,insert_erase hx]

def update (G : Multi n m) (a : Fin n → Fin n) (A : Fin n → Finset ℕ)
    (f : Fin n → ℕ) (x : Fin n) := pick (A x) (A (a x)) (f (partner G x (a x)))

def colours (G : Multi n m) (a : Fin n → Fin n) (A : Fin n → Finset ℕ) :=
  orbit (update G a A) (budget A)

theorem equation (G : Multi n m) (a : Fin n → Fin n) (A : Fin n → Finset ℕ)
    (pos : ∀ x, (A x).Nonempty) (x) :
    colours G a A x = pick (A x) (A (a x)) (colours G a A (partner G x (a x))) := by
  have mono : Monotone (update G a A) := fun _ _ le i => pick_mono _ _ (le _)
  have always (f i) : update G a A f i∈A i := pick_mem _ _ (pos _) _
  exact congrFun (stable A (update G a A) mono always) x

theorem allowed (G : Multi n m) (a : Fin n → Fin n) (A : Fin n → Finset ℕ)
    (pos : ∀ x, (A x).Nonempty) (x) : colours G a A x∈A x := by
  rw [equation G a A pos x]
  exact pick_mem _ _ (pos _) _

theorem save (G : Multi n m) (a : Fin n → Fin n) (A : Fin n → Finset ℕ)
    (pos : ∀ x, (A x).Nonempty) (x y) (hx : x∈nbr G univ y)
    (matchxy : a x=y) (two : (nbr G univ y).card=2) (cap : (A y).card≤(A x).card) :
    ∃ c, (A y).erase c ⊆ A y \ BKWShorePrecolor.neighborColors G (colours G a A) y := by
  let f := colours G a A
  let z := partner G x y
  have eq : f x = pick (A x) (A y) (f z) := by simpa [f,z,matchxy] using equation G a A pos x
  have rel (h : f z∈A y) (h' : f x∈A y) : f x=f z := by
    rw [eq] at h' ⊢
    exact coincide _ _ cap _ h h'
  have image : BKWShorePrecolor.neighborColors G f y={f x,f z} := by
    rw [BKWShorePrecolor.neighborColors,pair G x y hx two,image_insert,image_singleton]
  change ∃ c, (A y).erase c ⊆ A y \ BKWShorePrecolor.neighborColors G f y
  rw [image]
  by_cases hit : f x∈A y
  · refine ⟨f x,?_⟩
    intro t ht
    obtain ⟨ne,inside⟩ := mem_erase.mp ht
    refine mem_sdiff.mpr ⟨inside,?_⟩
    rintro h
    rcases mem_insert.mp h with he|hz
    · exact ne he
    · have he := mem_singleton.mp hz
      exact ne (he.trans (rel (he ▸ inside) hit).symm)
  · refine ⟨f z,?_⟩
    intro t ht
    obtain ⟨ne,inside⟩ := mem_erase.mp ht
    refine mem_sdiff.mpr ⟨inside,?_⟩
    intro h
    rcases mem_insert.mp h with he|hz
    · exact hit (he ▸ inside)
    · exact ne (mem_singleton.mp hz)

end MathPapers.Combinatorics.BKWTwoBankProjection
