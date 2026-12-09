import MathPapers.Combinatorics.BKWSevenGirth
import MathPapers.Combinatorics.BKWSevenDiamond

/-! A drawing can be a proper subgraph of a cellular map. Auxiliary vertices
and edges in the cell decomposition do not count toward the input density. -/
noncomputable section
namespace MathPapers.Combinatorics.BKWSevenSurface
open Finset Matrix BKWCut BKWSevenState BKWSevenIncidence BKWSevenEuler BKWSevenGirth BKWSevenDensity
variable {n m : ℕ}

structure Drawing (G : Multi n m) (χ : ℤ) where
  vertices : ℕ
  edges : ℕ
  regions : ℕ
  ambient : Multi vertices edges
  cells : CellMap ambient regions χ
  v : Fin n ↪ Fin vertices
  e : Fin m ↪ Fin edges
  first : ∀ i, ambient.first.get (e i)=v (G.first.get i)
  second : ∀ i, ambient.second.get (e i)=v (G.second.get i)

theorem support_iff (G : Multi n m) (A : Finset (Fin m)) (x) : x ∈ support G A ↔ ∃ e ∈ A, incident G x e := by
  simp [support,degree,incidentRows,card_pos,Finset.Nonempty]

theorem mapped_support {G : Multi n m} {χ} (d : Drawing G χ) (A : Finset (Fin m)) :
    support d.ambient (A.map d.e) = (support G A).map d.v := by
  ext x
  rw [support_iff,mem_map]
  constructor
  · rintro ⟨_,h,incd⟩
    obtain ⟨e,he,rfl⟩ := mem_map.mp h
    rcases incd with a|a
    · exact ⟨_,ends_support G he (Or.inl rfl), (a.trans (d.first e)).symm⟩
    · exact ⟨_,ends_support G he (Or.inr rfl), (a.trans (d.second e)).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨e,he,h⟩ := (support_iff ..).mp hy
    refine ⟨d.e e,mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rcases h with rfl|rfl
    · exact Or.inl (d.first e).symm
    · exact Or.inr (d.second e).symm

theorem flag_sum (G : Multi n m) (B : Finset (Fin m)) (x : Fin n) :
    (inc G.first.get G.second.get).mulVec (flag B) x = ∑ e ∈ B, inc G.first.get G.second.get x e := by
  classical
  simp [Matrix.mulVec,dotProduct,flag,mul_ite,Finset.sum_ite_mem]

theorem pull_cycle {G : Multi n m} {χ} (d : Drawing G χ) (B : Finset (Fin m))
    (h : (inc d.ambient.first.get d.ambient.second.get).mulVec (flag (B.map d.e))=0) :
    (inc G.first.get G.second.get).mulVec (flag B)=0 := by
  funext x
  have hh := congrFun h (d.v x)
  rw [flag_sum,Finset.sum_map] at hh
  simpa [flag_sum,inc,d.first,d.second] using hh

theorem drawing_faces_on {G : Multi n m} {χ} (d : Drawing G χ) (A : Finset (Fin m)) {g}
    (dense : (support G A).card < A.card)
    (gr : ∀ B ⊆ A, B.Nonempty → (inc G.first.get G.second.get).mulVec (flag B)=0 → g≤B.card) :
    ∃ f : ℕ, χ+A.card ≤ ((support G A).card : ℤ)+f ∧ g*f ≤ 2*A.card := by
  classical
  let T := A.map d.e
  have s : (support d.ambient T).card=(support G A).card := by simp [T,mapped_support]
  have e : T.card=A.card := card_map ..
  have den : (support d.ambient T).card < T.card := by omega
  have ne : T.Nonempty := card_pos.mp (by omega)
  refine ⟨_,by simpa [e,s] using restricted_euler d.cells T ne,?_⟩
  rw [←e]
  apply facial_bound d.cells T den
  intro B sub nonempty cycle
  let H := A.filter fun i => d.e i ∈ B
  have same : H.map d.e=B := by
    ext j
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hi).2
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (sub hj)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hj⟩,rfl⟩
  rw [←same] at nonempty cycle ⊢
  rw [card_map]
  exact gr H (filter_subset ..) (by simpa using nonempty) (pull_cycle d H cycle)

theorem drawing_faces {G : Multi n m} {χ} (d : Drawing G χ) (A : Finset (Fin m)) {g}
    (dense : (support G A).card < A.card) (gr : girthAtLeast G g) :
    ∃ f : ℕ, χ+A.card ≤ ((support G A).card : ℤ)+f ∧ g*f ≤ 2*A.card :=
  drawing_faces_on d A dense (fun B _ => gr B)

theorem nonnegative_mad {G : Multi n m} {χ} (d : Drawing G χ) (nonneg : 0 ≤ χ) {g}
    (three : 3 ≤ g) (gr : girthAtLeast G g) : madLE G (2*g) (g-2) := by
  intro A
  by_cases dense : (support G A).card < A.card
  · obtain ⟨f,eu,fc⟩ := drawing_faces d A dense gr
    exact euler_girth (by omega) (by omega) fc
  · have le : A.card ≤ (support G A).card := by omega
    have mul := Nat.mul_le_mul_right (g-2) le
    have mono := Nat.mul_le_mul_left (support G A).card (Nat.sub_le g 2)
    nlinarith only [mul,mono]

def simple (G : Multi n m) := ∀ x, Set.InjOn (opposite G x) (star G x : Set (Fin m))

theorem other_incident (G : Multi n m) {x e} (h : incident G x e) : incident G (opposite G x e) e := by
  rcases h with rfl|rfl <;> simp [opposite,incident,G.distinct]

theorem simple_count {G : Multi n m} (simpG : simple G) (A : Finset (Fin m)) :
    2*A.card ≤ (support G A).card*((support G A).card-1) := by
  rw [←handshake]
  calc
    _ ≤ ∑ _x ∈ support G A, ((support G A).card-1) := sum_le_sum fun x hx => by
      rw [←card_erase_of_mem hx]
      apply card_le_card_of_injOn (opposite G x)
      · intro e he
        obtain ⟨ea,i⟩ := mem_filter.mp he
        exact mem_erase.mpr ⟨BKWSevenDiamond.opposite_ne G i,ends_support G ea (other_incident G i)⟩
      · exact (simpG x).mono (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
    _ = _ := by simp

theorem incidence_one (G : Multi n m) {x e} (h : incident G x e) : inc G.first.get G.second.get x e=1 := by
  rcases h with rfl|rfl <;> simp [inc,G.distinct,Ne.symm (G.distinct e)]

theorem other_row (G : Multi n m) {B : Finset (Fin m)} (cycle : (inc G.first.get G.second.get).mulVec (flag B)=0)
    {e x} (he : e ∈ B) (i : incident G x e) : ∃ f ∈ B.erase e, incident G x f := by
  by_contra! no
  have h := congrFun cycle x
  rw [flag_sum,←Finset.add_sum_erase _ _ he,incidence_one G i] at h
  have z : ∑ f ∈ B.erase e, inc G.first.get G.second.get x f=0 := by
    apply sum_eq_zero
    intro f hf
    have a : G.first.get f ≠ x := fun eq => no f hf (Or.inl eq.symm)
    have b : G.second.get f ≠ x := fun eq => no f hf (Or.inr eq.symm)
    simp [inc,a,b]
  simp [z] at h

theorem simple_girth {G : Multi n m} (sg : simple G) : girthAtLeast G 3 := by
  intro B ne cycle
  obtain ⟨e,he⟩ := ne
  by_contra! few
  obtain ⟨a,ha,ia⟩ := other_row G cycle he (Or.inl rfl : incident G (G.first.get e) e)
  obtain ⟨b,hb,ib⟩ := other_row G cycle he (Or.inr rfl : incident G (G.second.get e) e)
  have size := card_erase_add_one he
  have eq := (Finset.card_le_one.mp (show (B.erase e).card ≤ 1 by omega)) a ha b hb
  subst b
  have opp : opposite G (G.first.get e) a = G.second.get e := by
    rcases ia with i|i <;> rcases ib with j|j <;> simp_all [opposite,G.distinct,Ne.symm (G.distinct a)] <;> exact G.distinct e (i.trans j.symm)
  have same : a=e := sg _ (mem_filter.mpr ⟨mem_univ _,ia⟩) (mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩)
    (by simpa [opposite] using opp)
  exact (mem_erase.mp ha).1 same

theorem negative_mad {G : Multi n m} {c : ℕ} (d : Drawing G (-(c:ℤ))) (sg : simple G) :
    madLE G (BKWSevenThreshold.surfaceT c) 1 := by
  intro A
  simp only [Nat.mul_one]
  apply euler_negative (simple_count sg A)
  by_cases dense : (support G A).card < A.card
  · obtain ⟨f,eu,fc⟩ := drawing_faces d A dense (simple_girth sg)
    omega
  · omega

end MathPapers.Combinatorics.BKWSevenSurface
