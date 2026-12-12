import MathPapers.Combinatorics.BKWCubicSubgraph
import MathPapers.Combinatorics.BKWTwoHighShore

/-! Extend arbitrary finite item lists from a subset to an already verified
total-colouring host. Lists on different graph objects are independent. -/
namespace MathPapers.Combinatorics.BKWPartialHost
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWCubicPullback
variable {n m k l : ℕ}

def need (v e : ℕ) : Item n m → ℕ := Sum.elim (fun _ => v) (fun _ => e)

def legalOn (G : Multi n m) (S : Active n m) (P : Item n m → Finset ℕ) (c : Item n m → ℕ) :=
  (∀ i ∈ S, c i ∈ P i) ∧ ∀ i ∈ S, ∀ j ∈ S, conflict G i j → c i≠c j

theorem on_subset (G : Multi n m) (S : Active n m) (P : Item n m → Finset ℕ)
    (H : Multi k l) (f : Item n m → Item k l) (inj : ∀ i ∈ S, ∀ j ∈ S, f i=f j → i=j)
    (edge : ∀ i ∈ S, ∀ j ∈ S, conflict G i j → conflict H (f i) (f j))
    {v e : ℕ} (host : mixedChoosable H v e) (room : ∀ i∈S, need v e (f i) ≤ (P i).card) :
    ∃ c, legalOn G S P c := by
  let g : ↥S ↪ Item k l := ⟨fun i => f i.val,fun i j eq => Subtype.ext (inj i i.property j j.property eq)⟩
  obtain ⟨T,large,old⟩ := extend_lists g (fun i => P i.val) (need v e) (fun i => room i i.property)
  let V := Vector.ofFn fun x => (T (.inl x)).sort (·≤·)
  let E := Vector.ofFn fun x => (T (.inr x)).sort (·≤·)
  obtain ⟨⟨a,b⟩,ok⟩ := host V E (fun x => by simpa [V,BKWRegularize.row_get,need] using large (.inl x))
    (fun x => by simpa [E,BKWRegularize.row_get,need] using large (.inr x))
  obtain ⟨mem,sep⟩ := BKWCoreInduced.legal_on_items H V E a b ok
  let paint := Sum.elim a.get b.get
  have inside (j) : paint j ∈ T j := by
    cases j with
    | inl x => simpa [paint,lists,V,BKWRegularize.row_get] using mem (.inl x)
    | inr x => simpa [paint,lists,E,BKWRegularize.row_get] using mem (.inr x)
  refine ⟨fun i => paint (f i),fun i hi => ?_,fun i hi j hj h => sep _ _ (edge i hi j hj h)⟩
  have eq : T (f i) = P i := old ⟨i,hi⟩
  exact eq ▸ inside (f i)

theorem one_last (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (u : Item n m) (c : Item n m → ℕ)
    (ok : legalOn G (univ.erase u) (fun i => (lists V E i).toFinset) c)
    (space : (neighbors G univ u).card < (lists V E u).toFinset.card) : ∃ w, totalLegal G V E w := by
  obtain ⟨z,hz⟩ := sdiff_nonempty_of_card_lt_card ((card_image_le (s:=neighbors G univ u) (f:=c)).trans_lt space)
  obtain ⟨inList,out⟩ := mem_sdiff.mp hz
  let d (i) := if i=u then z else c i
  have away (i) (adj : conflict G u i) : z≠c i := fun same => out (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,adj⟩,same.symm⟩)
  apply total_of_items G V E d
  · intro i
    by_cases h : i=u
    · subst i; simpa [d] using inList
    · simpa [d,h] using ok.1 i (mem_erase.mpr ⟨h,mem_univ _⟩)
  · intro i j rel
    by_cases a : i=u
    · subst i
      have b : j≠u := fun eq => BKWSevenPaint.no_self G u (eq ▸ rel)
      simpa [d,b] using away j rel
    · by_cases b : j=u
      · subst j; simpa [d,a] using (away i (flip_conflict G rel)).symm
      · simpa [d,a,b] using ok.2 i (mem_erase.mpr ⟨a,mem_univ _⟩) j (mem_erase.mpr ⟨b,mem_univ _⟩) rel

theorem representatives (S : Active n m) (P : Item n m → Finset ℕ) (room : ∀ i ∈ S, S.card≤(P i).card) :
    ∃ c : Item n m → ℕ, (∀ i ∈ S, c i ∈ P i) ∧ ∀ i ∈ S, ∀ j ∈ S, c i=c j → i=j := by
  classical
  let F (i : ↥S) := P i.val
  have hall (T : Finset (↥S)) : T.card ≤ (T.biUnion F).card := by
    by_cases nz : T.Nonempty
    · obtain ⟨x,hx⟩ := nz
      have cap : T.card ≤ S.card := by simpa using T.card_le_univ
      exact cap.trans ((room x x.property).trans (card_le_card (subset_biUnion_of_mem F hx)))
    · simp [not_nonempty_iff_eq_empty.mp nz]
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  let c (i) := if h : i∈S then f ⟨i,h⟩ else 0
  refine ⟨c,fun i hi => ?_,fun i hi j hj eq => ?_⟩
  · simpa [c,hi,F] using mem ⟨i,hi⟩
  · exact congrArg Subtype.val (inj (by simpa [c,hi,hj] using eq : f ⟨i,hi⟩ = f ⟨j,hj⟩))

theorem first_set (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (S : Active n m)
    (H : Multi k l) (f : Item n m → Item k l) (inj : ∀ i∈Sᶜ, ∀ j∈Sᶜ, f i=f j → i=j)
    (edge : ∀ i∈Sᶜ, ∀ j∈Sᶜ, conflict G i j → conflict H (f i) (f j)) {v e}
    (host : mixedChoosable H v e) (initial : ∀ i∈S, S.card ≤ (lists V E i).toFinset.card)
    (room : ∀ i∈Sᶜ, need v e (f i) + (neighbors G S i).card ≤ (lists V E i).toFinset.card) :
    ∃ w, totalLegal G V E w := by
  classical
  let P (i) := (lists V E i).toFinset
  obtain ⟨a,mem,sep⟩ := representatives S P initial
  let blocked (i) := (neighbors G S i).image a
  let Q (i) := P i \ blocked i
  have count (i) (hi : i∈Sᶜ) : need v e (f i) ≤ (Q i).card := by
    have le : (blocked i).card ≤ (neighbors G S i).card := card_image_le
    have low : (P i).card - (blocked i).card ≤ (Q i).card := le_card_sdiff _ _
    have big := room i hi
    change _ ≤ (P i).card at big
    omega
  obtain ⟨b,ok⟩ := on_subset G Sᶜ Q H f inj edge host count
  let c (i) := if i∈S then a i else b i
  have cross (i j) (hi : i∉S) (hj : j∈S) (rel : conflict G i j) : b i ≠ a j := fun eq =>
    (mem_sdiff.mp (ok.1 i (mem_compl.mpr hi))).2 (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,rel⟩,eq.symm⟩)
  apply total_of_items G V E c
  · intro i
    by_cases h : i∈S
    · simpa [c,h,P] using mem i h
    · simpa [c,h,P] using (mem_sdiff.mp (ok.1 i (mem_compl.mpr h))).1
  · intro i j rel
    by_cases hi : i∈S <;> by_cases hj : j∈S
    · have ne : a i≠a j := fun eq => BKWSevenPaint.no_self G j ((sep i hi j hj eq) ▸ rel)
      simpa [c,hi,hj] using ne
    · simpa [c,hi,hj] using (cross j i hj hi (flip_conflict G rel)).symm
    · simpa [c,hi,hj] using cross i j hi hj rel
    · simpa [c,hi,hj] using ok.2 i (mem_compl.mpr hi) j (mem_compl.mpr hj) rel

end MathPapers.Combinatorics.BKWPartialHost
