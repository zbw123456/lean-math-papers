import MathPapers.Combinatorics.CGMNLemmaEight
import Mathlib.Combinatorics.Hall.Finite

/-! A local consequence of the exact degrees in CGMN Proposition 12.
Precolour a vertex and its star. Each remaining column loses just the
new edge colour. Hall's condition can therefore use the actual lists. -/
namespace MathPapers.Combinatorics.CGMNSquareExtension

open Finset CompleteTotalLists BKWCompleteBipartite
variable {r : ℕ}

def joinRow {α : Type*} (root : α) (old : Fin r → α) (i : Fin (r+1)) : α := Fin.lastCases root old i

theorem row_last {α : Type*} (root : α) (old : Fin r → α) :
    joinRow root old (Fin.last r) = root := Fin.lastCases_last ..

theorem row_old {α : Type*} (root : α) (old : Fin r → α) (i : Fin r) :
    joinRow root old i.castSucc = old i := Fin.lastCases_castSucc ..

def edgeBudget (i : Fin r) (j : Fin (r+1)) := r+1 + JanssenRectangle.high i j

/-- The extra slot is needed on r-i of the columns in row i. -/
theorem high_count (i : Fin r) :
    (univ.filter (fun j : Fin (r+1) => JanssenRectangle.high i j = 1)).card = r-i.val := by
  let cols := univ.filter (fun j : Fin (r+1) => JanssenRectangle.high i j = 1)
  have interval : cols.image Fin.val = Ico 1 (r+1-i.val) := by
    ext j
    constructor
    · rintro hj
      obtain ⟨col,hc,rfl⟩ := mem_image.mp hj
      have := (mem_filter.mp hc).2
      simp only [JanssenRectangle.high,ite_eq_left_iff,zero_ne_one,imp_false,not_not] at this
      exact mem_Ico.mpr (by omega)
    · intro hj
      obtain ⟨lo,hi⟩ := mem_Ico.mp hj
      let col : Fin (r+1) := ⟨j,by omega⟩
      exact mem_image.mpr ⟨col,mem_filter.mpr ⟨mem_univ _,by
        have h : col.val ≠ 0 ∧ i.val + col.val < r+1 := by dsimp [col]; omega
        simp [JanssenRectangle.high,h]⟩,rfl⟩
  have count := congrArg Finset.card interval
  rw [card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at count
  change cols.card = r-i.val
  omega

theorem high_total (r : ℕ) :
    2 * (∑ i : Fin r, (univ.filter (fun j : Fin (r+1) => JanssenRectangle.high i j = 1)).card)
      = r * (r+1) := by
  simp_rw [high_count]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rw [Nat.mul_add,ih]
    ring

/-- Root and star colours may be supplied. The remaining lists need only
contain the number of colours prescribed by the rectangle's rank profile. -/
theorem extend_star (L M : Fin (r+1) → Finset ℕ) (N : Fin (r+1) → Fin (r+1) → Finset ℕ)
    (root : ℕ) (star : Fin (r+1) → ℕ) (rootMem : root ∈ L (Fin.last r))
    (starMem : ∀ j, star j ∈ N (Fin.last r) j) (apart : ∀ j, star j ≠ root)
    (inj : Function.Injective star) (hl : ∀ i : Fin r, r+3 ≤ (L i.castSucc).card)
    (hm : ∀ j, r+1 ≤ (((M j).erase root).erase (star j)).card)
    (hn : ∀ i : Fin r, ∀ j, edgeBudget i j ≤ ((N i.castSucc j).erase (star j)).card) :
    Nonempty (Coloring L M N) := by
  obtain ⟨w⟩ := CGMNLemmaEight.profile_coloring (fun i => L i.castSucc)
    (fun j => ((M j).erase root).erase (star j)) (fun i j => (N i.castSucc j).erase (star j)) hl hm hn
  have terminal (j) := Finset.mem_erase.mp (w.bm j)
  have inner (i j) := Finset.mem_erase.mp (w.em i j)
  refine ⟨{ l := joinRow root w.l, b := w.b, e := joinRow star w.e
            lm := ?_, bm := fun j => (mem_erase.mp (terminal j).2).2, em := ?_,
            across := ?_, atLeft := ?_, atRight := ?_, inRow := ?_, inColumn := ?_ }⟩
  · intro i
    exact Fin.lastCases (by simpa only [row_last] using rootMem)
      (fun a => by simpa only [row_old] using w.lm a) i
  · intro i
    exact Fin.lastCases (by simpa only [row_last] using starMem)
      (fun a j => by simpa only [row_old] using (inner a j).2) i
  · intro i
    exact Fin.lastCases (fun j => by simpa only [row_last] using (mem_erase.mp (terminal j).2).1.symm)
      (fun a j => by simpa only [row_old] using w.across a j) i
  · intro i
    exact Fin.lastCases (by simpa only [row_last] using apart)
      (fun a j => by simpa only [row_old] using w.atLeft a j) i
  · intro i
    exact Fin.lastCases (fun j => by simpa only [row_last] using (terminal j).1.symm)
      (fun a j => by simpa only [row_old] using w.atRight a j) i
  · intro i
    exact Fin.lastCases (by simpa only [row_last] using inj)
      (fun a => by simpa only [row_old] using w.inRow a) i
  · intro j i k
    induction i using Fin.lastCases <;> induction k using Fin.lastCases
    · exact fun _ => rfl
    · rename_i k
      exact fun eq => ((inner k j).1 (by simpa only [row_old,row_last] using eq.symm)).elim
    · rename_i i
      exact fun eq => ((inner i j).1 (by simpa only [row_old,row_last] using eq)).elim
    · rename_i i k
      exact fun eq => congrArg Fin.castSucc ((w.inColumn j) (by simpa only [row_old] using eq))

/-- The allowed star colours keep all adjacent tight cells large enough. -/
def choices (N : Fin (r+1) → Fin (r+1) → Finset ℕ) (root : ℕ) (j : Fin (r+1)) :=
  ((N (Fin.last r) j).erase root).filter (fun c => ∀ i : Fin r,
    edgeBudget i j ≤ ((N i.castSucc j).erase c).card)

theorem hall_extension (L M : Fin (r+1) → Finset ℕ) (N : Fin (r+1) → Fin (r+1) → Finset ℕ)
    (root : ℕ) (rootMem : root ∈ L (Fin.last r))
    (hall : ∀ S : Finset (Fin (r+1)), S.card ≤ (S.biUnion (choices N root)).card)
    (hl : ∀ i : Fin r, r+3 ≤ (L i.castSucc).card) (hm : ∀ j, r+3 ≤ (M j).card) :
    Nonempty (Coloring L M N) := by
  obtain ⟨s,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' _).1 hall
  have good (j) := mem_filter.mp (mem j)
  apply extend_star L M N root s rootMem (fun j => (mem_erase.mp (good j).1).2)
    (fun j => (mem_erase.mp (good j).1).1) inj hl _ (fun i j => (good j).2 i)
  intro j
  have first := Finset.pred_card_le_card_erase (s := M j) (a := root)
  have second := Finset.pred_card_le_card_erase (s := (M j).erase root) (a := s j)
  have h := hm j
  omega

theorem large_star_extension (L M : Fin (r+1) → Finset ℕ) (N : Fin (r+1) → Fin (r+1) → Finset ℕ)
    (rootMem : (L (Fin.last r)).Nonempty) (hl : ∀ i : Fin r, r+3 ≤ (L i.castSucc).card)
    (hm : ∀ j, r+3 ≤ (M j).card) (star : ∀ j, r+2 ≤ (N (Fin.last r) j).card)
    (safe : ∀ j c, c ∈ N (Fin.last r) j → ∀ i : Fin r,
      edgeBudget i j ≤ ((N i.castSucc j).erase c).card) :
    Nonempty (Coloring L M N) := by
  obtain ⟨root,mem⟩ := rootMem
  apply hall_extension L M N root mem _ hl hm
  intro S
  rcases S.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · simp
  · have supply : (N (Fin.last r) j).erase root ⊆ choices N root j :=
      fun c hc => mem_filter.mpr ⟨hc,safe j c (mem_erase.mp hc).2⟩
    have row := Finset.pred_card_le_card_erase (s := N (Fin.last r) j) (a := root)
    have size := star j
    have full := Finset.card_le_univ S
    simp only [Fintype.card_fin] at full
    exact (by omega : S.card ≤ ((N (Fin.last r) j).erase root).card).trans
      (card_le_card (supply.trans (subset_biUnion_of_mem (choices N root) hj)))

theorem triangular_square (L M : Fin (r+1) → Finset ℕ) (N : Fin (r+1) → Fin (r+1) → Finset ℕ)
    (rootMem : (L (Fin.last r)).Nonempty) (hl : ∀ i : Fin r, r+3 ≤ (L i.castSucc).card)
    (hm : ∀ j, r+3 ≤ (M j).card) (star : ∀ j, r+2 ≤ (N (Fin.last r) j).card)
    (hn : ∀ i : Fin r, ∀ j, edgeBudget i j + 1 ≤ (N i.castSucc j).card) :
    Nonempty (Coloring L M N) := by
  apply large_star_extension L M N rootMem hl hm star
  intro j c _ i
  have loss := Finset.pred_card_le_card_erase (s := N i.castSucc j) (a := c)
  have bound := hn i j
  omega

/-- All edge budgets can be the BKW budget when the tight, high-rank
cells avoid the precoloured row's available colours in their own column. -/
theorem separated_square (L M : Fin (r+1) → Finset ℕ) (N : Fin (r+1) → Fin (r+1) → Finset ℕ)
    (rootMem : (L (Fin.last r)).Nonempty) (hl : ∀ i : Fin r, r+3 ≤ (L i.castSucc).card)
    (hm : ∀ j, r+3 ≤ (M j).card) (hn : ∀ i j, r+2 ≤ (N i j).card)
    (sep : ∀ i : Fin r, ∀ j, JanssenRectangle.high i j = 1 → (N i.castSucc j).card = r+2 →
      Disjoint (N (Fin.last r) j) (N i.castSucc j)) :
    Nonempty (Coloring L M N) := by
  apply large_star_extension L M N rootMem hl hm (hn _)
  intro j c hc i
  have bound := hn i.castSucc j
  have loss := Finset.pred_card_le_card_erase (s := N i.castSucc j) (a := c)
  have rank : JanssenRectangle.high i j ≤ 1 := by unfold JanssenRectangle.high; split <;> decide
  unfold edgeBudget
  by_cases tight : JanssenRectangle.high i j = 1 ∧ (N i.castSucc j).card = r+2
  · have out := Finset.disjoint_left.mp (sep i j tight.1 tight.2) hc
    rw [Finset.erase_eq_of_not_mem out,tight.1,tight.2]
  · omega

/-- The indexed condition transfers to the repository's endpoint-table
definition of a total colouring, on the square complete bipartite graph. -/
theorem separated_square_total {r : ℕ} (V : BKWVariableLists.Input ((r+1)+(r+1)) ℕ)
    (E : BKWVariableLists.Input ((r+1)*(r+1)) ℕ)
    (hv : ∀ x, r+3 ≤ (V.get x).toFinset.card) (he : ∀ e, r+2 ≤ (E.get e).toFinset.card)
    (sep : ∀ i : Fin r, ∀ j : Fin (r+1), JanssenRectangle.high i j = 1 →
      (E.get (BKWCompleteBipartite.edge i.castSucc j)).toFinset.card = r+2 →
      Disjoint (E.get (BKWCompleteBipartite.edge (Fin.last r) j)).toFinset
        (E.get (BKWCompleteBipartite.edge i.castSucc j)).toFinset) :
    ∃ w, BKWTotalColoring.totalLegal (BKWCompleteBipartite.graph (r+1) (r+1)) V E w := by
  have rootNonempty : (V.get (left (r+1) (Fin.last r))).toFinset.Nonempty :=
    Finset.card_pos.mp ((by omega : 0 < r+3).trans_le (hv _))
  obtain ⟨w⟩ := separated_square (r := r) (fun i => (V.get (left (r+1) i)).toFinset)
    (fun j => (V.get (right (r+1) j)).toFinset) (fun i j => (E.get (edge i j)).toFinset)
    rootNonempty
    (fun i => hv _) (fun j => hv _) (fun i j => he _) sep
  exact to_totalLegal V E w

end MathPapers.Combinatorics.CGMNSquareExtension
