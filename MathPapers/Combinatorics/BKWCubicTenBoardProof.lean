import MathPapers.Combinatorics.BKWCubicTenBoardData
import MathPapers.Combinatorics.BKWFourFivePatterns

/-! Interpret the finite board tests and restore the row and column
labels of an arbitrary five by five Boolean incidence matrix. -/
namespace MathPapers.Combinatorics.BKWCubicTenBoardProof
open Finset BKWCubicTenBoardData BKWFourFivePatterns
abbrev Board := Fin 5 → Fin 5 → Bool

theorem all_iff (p : Fin 5 → Bool) : allFive p=true ↔ ∀ i, p i=true := by
  simp only [allFive,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩

theorem count_eq (f : Fin 5 → Bool) : count f=(univ.filter (fun i => f i=true)).card := by
  exact (by decide : ∀ g : Fin 5 → Bool, count g=(univ.filter (fun i => g i=true)).card) f

theorem count_comp (e : Fin 5 ≃ Fin 5) (f : Fin 5 → Bool) : count (f ∘ e)=count f := by
  let T := univ.filter (fun i => (f ∘ e) i=true)
  have eq : T.map e.toEmbedding=univ.filter (fun i => f i=true) := by
    ext j
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨i,rfl⟩ := e.surjective j
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩
  rw [count_eq,count_eq,←eq,card_map]

def columnRank (f : Fin 5 → Bool) := orderRank (fun i => (if f i then 0 else 5)+i.val)

theorem column_injective (f : Fin 5 → Bool) : Function.Injective (columnRank f) := by
  apply order_injective
  intro i j eq
  apply Fin.ext
  change (if f i then 0 else 5)+i.val = (if f j then 0 else 5)+j.val at eq
  cases a : f i <;> cases b : f j <;> simp only [a,b,Bool.false_eq_true,if_false,if_true] at eq <;> omega

theorem first_row (f : Fin 5 → Bool) (deg : count f=2 ∨ count f=3) (j : Fin 5) :
    bit (if count f=2 then 0 else 10) (columnRank f j)=f j :=
  (by decide : ∀ (f : Fin 5 → Bool), count f=2 ∨ count f=3 → ∀ j,
    bit (if count f=2 then 0 else 10) (columnRank f j)=f j) f deg j

theorem tag_exists (f : Fin 5 → Bool) (deg : count f=2 ∨ count f=3) :
    ∃ t : Fin 20, (10≤t.val ↔ count f=3) ∧ ∀ j, bit t.val j=f j :=
  (by decide : ∀ (f : Fin 5 → Bool), count f=2 ∨ count f=3 →
    ∃ t : Fin 20, (10≤t.val ↔ count f=3) ∧ ∀ j, bit t.val j=f j) f deg

theorem tag_unique (t u : Fin 20) (eq : ∀ j, bit t.val j=bit u.val j) : t=u :=
  (by decide : ∀ t u : Fin 20, (∀ j, bit t.val j=bit u.val j) → t=u) t u eq

def sortRows (t : Fin 5 → Fin 20) := orderRank (fun i => 5*(t i).val+i.val)

theorem sort_injective (t : Fin 5 → Fin 20) : Function.Injective (sortRows t) := by
  apply order_injective
  intro i j eq
  apply Fin.ext
  change 5*(t i).val+i.val=5*(t j).val+j.val at eq
  omega

noncomputable def sortedEquiv (t : Fin 5 → Fin 20) : Fin 5 ≃ Fin 5 :=
  Equiv.ofBijective (sortRows t) ⟨sort_injective t,Finite.surjective_of_injective (sort_injective t)⟩

theorem sorted (t : Fin 5 → Fin 20) : Monotone (fun i => (t ((sortedEquiv t).symm i)).val) := by
  intro i j hij
  obtain ⟨a,rfl⟩ := (sortedEquiv t).surjective i
  obtain ⟨b,rfl⟩ := (sortedEquiv t).surjective j
  simp only [Equiv.symm_apply_apply]
  by_contra! less
  have lt : 5*(t b).val+b.val < 5*(t a).val+a.val := by omega
  have h := order_strict (key:=fun i => 5*(t i).val+i.val) lt
  exact (not_lt_of_ge hij) h

theorem select (R : Board) (degrees : ∀ i, count (R i)=2 ∨ count (R i)=3) :
    ∃ (e : Fin 5 ≃ Fin 5) (t : Fin 5 → Fin 20),
      (∀ i j, bit (t i).val (e j)=R i j) ∧ (∀ i, 10≤(t i).val ↔ count (R i)=3) ∧
      ((∃ i, (t i).val=0) ∨ (∃ i, (t i).val=10) ∧ ∀ i, 10≤(t i).val) := by
  classical
  have seed : ∃ a : Fin 5, count (R a)=2 ∨ (∀ i, count (R i)=3) := by
    by_cases h : ∃ i, count (R i)=2
    · obtain ⟨i,hi⟩ := h; exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr (fun i => (degrees i).resolve_left (fun eq => h ⟨i,eq⟩))⟩
  obtain ⟨a,choice⟩ := seed
  let e := Equiv.ofBijective (columnRank (R a)) ⟨column_injective _,Finite.surjective_of_injective (column_injective _)⟩
  have encoded (i) := tag_exists (R i ∘ e.symm) (by rw [count_comp]; exact degrees i)
  choose t ht bits using encoded
  have bit_eq (i j) : bit (t i).val (e j)=R i j := by simpa using bits i (e j)
  have sizes (i) : 10≤(t i).val ↔ count (R i)=3 := by simpa only [count_comp] using ht i
  refine ⟨e,t,bit_eq,sizes,?_⟩
  rcases choice with low|high
  · left
    have eq : t a=(0 : Fin 20) := by
      apply tag_unique
      intro k
      obtain ⟨j,rfl⟩ := e.surjective k
      exact (bit_eq a j).trans (by simpa only [low,if_pos rfl] using (first_row (R a) (degrees a) j).symm)
    exact ⟨a,congrArg Fin.val eq⟩
  · right
    have eq : t a=(10 : Fin 20) := by
      apply tag_unique
      intro k
      obtain ⟨j,rfl⟩ := e.surjective k
      exact (bit_eq a j).trans (by simpa [high a] using (first_row (R a) (degrees a) j).symm)
    exact ⟨⟨a,congrArg Fin.val eq⟩,fun i => (sizes i).mpr (high i)⟩

end MathPapers.Combinatorics.BKWCubicTenBoardProof
