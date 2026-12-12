import MathPapers.Combinatorics.BKWContactStar

namespace MathPapers.Combinatorics.BKWTripleContactSlots
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWBalancedOrder
open ACKTransversals HMTPartitionLayers MZNCompleteBipartite BKWSectionSevenQuestions
open BKWShannon BKWSectionSeven BKWDecomposition
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

open BKWThreeFullPairs

theorem key (P : Finset ℕ) (h : 3≤P.card) (b c : ℕ) :
    ∃ k, ∀ a, P⊆{a,b,c} → a=k := by
  obtain ⟨k,hk,out⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({b,c} : Finset ℕ).card<P.card from lt_of_le_of_lt Finset.card_le_two h)
  exact ⟨k,fun a p => ((mem_insert.mp (p hk)).resolve_right out).symm⟩

theorem pair (S : Finset ℕ) (h : 2≤S.card) (a b) (p : S⊆{a,b}) :
    S={a,b} ∧ a≠b := by
  refine ⟨eq_of_subset_of_card_le p (Finset.card_le_two.trans h),?_⟩
  rintro rfl
  have := h.trans (card_le_card p)
  simp at this

theorem slots (I : Nodes n) (R : Fin n → Finset ℕ) (s : Fin n → ℕ) (Q : Finset ℕ)
    (room : ∀ i, 2≤(R i).card) (h : ∀ a∈Q, ∃ i∈I, R i⊆{a,s i}) :
    Q.card≤I.card ∧ (I.card≤Q.card → ∀ i∈I, ∃ a∈Q, R i⊆{a,s i}) := by
  choose i hit row using fun a : ↥Q => h a.val a.property
  let f (a : ↥Q) : ↥I := ⟨i a,hit a⟩
  have inj : Function.Injective f := by
    intro a b eq
    have same : i a=i b := congrArg Subtype.val eq
    obtain ⟨p,ne⟩ := pair _ (room _) _ _ (row a)
    have mem : a.val∈R (i b) := by rw [←same,p]; simp
    have out := mem_insert.mp (row b mem)
    rw [same] at ne
    exact Subtype.ext (out.resolve_right (fun k => ne (mem_singleton.mp k)))
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at count
  refine ⟨count,fun le u hu => ?_⟩
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe];omega⟩).surjective
  obtain ⟨a,eq⟩ := onto ⟨u,hu⟩
  have same : i a=u := congrArg Subtype.val eq
  exact ⟨a.val,a.property,by rw [←same]; exact row a⟩


theorem tri (S : Finset ℕ) (h : 3≤S.card) (a b c) (p : S⊆{a,b,c}) :
    S={a,b,c} ∧ a≠b ∧ a≠c ∧ b≠c := by
  have cap : ({a,b,c} : Finset ℕ).card≤3 := (card_insert_le ..).trans (Nat.add_le_add_right Finset.card_le_two 1)
  have no : a∉({b,c} : Finset ℕ) := by
    intro hit
    rw [insert_eq_of_mem hit] at p
    exact (by decide : ¬3≤2) ((h.trans (card_le_card p)).trans Finset.card_le_two)
  refine ⟨eq_of_subset_of_card_le p (cap.trans h),fun eq => no (mem_insert.mpr (.inl eq)),
    fun eq => no (mem_insert.mpr (.inr (mem_singleton.mpr eq))),?_⟩
  rintro rfl
  rw [insert_eq_of_mem (mem_singleton_self b)] at p
  exact (by decide : ¬3≤2) ((h.trans (card_le_card p)).trans Finset.card_le_two)

theorem twice (S : Finset ℕ) (h : 2≤S.card) (c) : ∃ d∈S, d≠c := by
  obtain ⟨d,p⟩ := card_pos.mp (show 0<(S.erase c).card by
    have := pred_card_le_card_erase (s:=S) (a:=c); omega)
  exact ⟨d,(mem_erase.mp p).2,(mem_erase.mp p).1⟩

theorem reverse (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ)
    (bad : blocks X R A B C) : blocks X R A C B := by
  intro a ma c mc b mb
  obtain ⟨u,hu,sub⟩ := bad a ma b mb c mc
  exact ⟨u,hu,by rw [pair_comm c b]; exact sub⟩

theorem forced (X : Nodes n) (R : Fin n → Finset ℕ) (A B C : Finset ℕ) (x)
    (room : ∀ i, 2≤(R i).card) (large : 3≤(R x).card)
    (bad : blocks X R A B C) (b) (ba : b∈A) (bb : b∈B) (c) (mc : c∈C) :
    ∃ i∈X.erase x, R i={b,c} := by
  obtain ⟨i,hi,sub⟩ := bad b ba b bb c mc
  rw [insert_eq_of_mem (mem_insert_self b {c})] at sub
  have cap := (card_le_card sub).trans Finset.card_le_two
  exact ⟨i,mem_erase.mpr ⟨fun h => by subst i; omega,hi⟩,(pair _ (room i) _ _ sub).1⟩

end MathPapers.Combinatorics.BKWTripleContactSlots
