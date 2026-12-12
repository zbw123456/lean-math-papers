import MathPapers.Combinatorics.JMSBoundLabels

/-! Halfedges are indexed separately. Distinct representatives are only needed at a single host. -/
namespace MathPapers.Combinatorics.JMSBoundSpokes
open Finset BKWCut
variable {n m h : ℕ} {C : Type*}

def fan (host : Fin h → Fin n) (x : Fin n) := univ.filter (fun i => host i = x)

def Subcubic (G : Multi n m) (host : Fin h → Fin n) :=
  ∀ x, (BKWCut.star G x).card + (fan host x).card ≤ 3

def Fit (G : Multi n m) (host : Fin h → Fin n) (H : Fin h → Finset C)
    (v : Fin n → C) (c : Fin m → C) (a : Fin h → C) :=
  (∀ i, a i ∈ H i) ∧ (∀ i, a i ≠ v (host i)) ∧
  (∀ i e, incident G (host i) e → a i ≠ c e) ∧
  ∀ i j, host i = host j → a i = a j → i = j

theorem representatives (host : Fin h → Fin n) (P : Fin h → Finset C)
    (room : ∀ i, (fan host (host i)).card ≤ (P i).card) :
    ∃ a : Fin h → C, (∀ i, a i ∈ P i) ∧ ∀ i j, host i = host j → a i = a j → i = j := by
  classical
  have pick (x) : ∃ f : ↥(fan host x) → C, Function.Injective f ∧ ∀ i, f i ∈ P i.val := by
    let Q : ↥(fan host x) → Finset C := fun i => P i.val
    apply (all_card_le_biUnion_card_iff_existsInjective' Q).mp
    intro S
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    have le := room i.val
    rw [(mem_filter.mp i.property).2] at le
    have card : S.card ≤ (fan host x).card := by simpa using card_le_univ S
    exact (card.trans le).trans (card_le_card fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩)
  choose f inj mem using pick
  have self (i) : i ∈ fan host (host i) := by simp [fan]
  let a (i) := f (host i) ⟨i,self i⟩
  have value (i x) (hi : i ∈ fan host x) : a i = f x ⟨i,hi⟩ := by
    have eq := (mem_filter.mp hi).2
    subst x
    rfl
  refine ⟨a,fun i => mem (host i) ⟨i,self i⟩,fun i j same eq => ?_⟩
  have hj : j ∈ fan host (host i) := mem_filter.mpr ⟨mem_univ _,same.symm⟩
  rw [value i _ (self i),value j _ hj] at eq
  exact congrArg Subtype.val (inj _ eq)

theorem fill (G : Multi n m) (host : Fin h → Fin n) (cap : Subcubic G host)
    (H : Fin h → Finset C) (hh : ∀ i, 4 ≤ (H i).card) (v : Fin n → C) (c : Fin m → C) :
    ∃ a, Fit G host H v c a := by
  classical
  let used (x) := insert (v x) ((BKWCut.star G x).image c)
  let P (i) := H i \ used (host i)
  have room (i) : (fan host (host i)).card ≤ (P i).card := by
    have size : (used (host i)).card ≤ (BKWCut.star G (host i)).card + 1 :=
      (card_insert_le ..).trans (Nat.succ_le_succ card_image_le)
    have le : (H i).card ≤ (P i).card + (used (host i)).card := card_le_card_sdiff_add_card
    have := cap (host i)
    have := hh i
    omega
  obtain ⟨a,mem,inj⟩ := representatives host P room
  have avoid (i) : a i ∉ used (host i) := (mem_sdiff.mp (mem i)).2
  refine ⟨a,fun i => (mem_sdiff.mp (mem i)).1,fun i eq => ?_,fun i e hit eq => ?_,inj⟩
  · exact avoid i (mem_insert.mpr (Or.inl eq))
  · exact avoid i (mem_insert_of_mem (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hit⟩,eq.symm⟩))

end MathPapers.Combinatorics.JMSBoundSpokes
