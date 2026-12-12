import MathPapers.Combinatorics.BKWLatinSevenRows
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange

/-! A finite catalogue with ordinary list permutations and checked normalization. -/
namespace MathPapers.Combinatorics.BKWLatinSevenCatalogue

open BKWLatinSevenFiber BKWLatinSevenRows Equiv Finset

def readRow (w : List X) (j : X) : X := w[j.val]?.getD 0

def catalogue (i : Fin 5) : List (List X) :=
  (List.finRange 7).permutations.filter fun w =>
    decide (readRow w 0 = i.succ.succ ∧ Apart (readRow w) id ∧ Apart (readRow w) (fun j => j+1))

theorem read_ofFn (p : Row) : readRow (List.ofFn p) = p := by
  funext j
  simp only [readRow,List.getElem?_ofFn,dif_pos j.isLt,Option.getD_some]

theorem ofFn_read (w : List X) (hw : w.length = 7) : List.ofFn (readRow w) = w := by
  apply List.ext_getElem
  · simpa using hw.symm
  · intro j h h'
    rw [List.getElem_ofFn]
    simp [readRow,h']

theorem catalogue_nodup (i : Fin 5) : (catalogue i).Nodup :=
  (List.nodup_permutations _ (List.nodup_finRange _)).filter _

theorem mem_catalogue (i : Fin 5) (w : List X) :
    w ∈ catalogue i ↔ (w.Perm (List.finRange 7)) ∧
      readRow w 0 = i.succ.succ ∧ Apart (readRow w) id ∧ Apart (readRow w) (fun j => j+1) := by
  simp only [catalogue,List.mem_filter,List.mem_permutations,decide_eq_true_eq]

theorem ofFn_mem (i : Fin 5) (v : Choice i) : List.ofFn (v.val : Row) ∈ catalogue i := by
  apply (mem_catalogue _ _).mpr
  rw [read_ofFn]
  exact ⟨by simpa [List.ofFn_eq_map] using v.val.map_finRange_perm, v.property⟩

theorem perm_read (w : List X) (good : w.Perm (List.finRange 7)) :
    Function.Bijective (readRow w) := by
  apply Finite.injective_iff_bijective.mp
  rw [←List.nodup_ofFn, ofFn_read w (by simpa using good.length_eq)]
  exact good.nodup_iff.mpr (List.nodup_finRange _)

noncomputable def catalogueEquiv (i : Fin 5) : Choice i ≃ {w : List X // w ∈ catalogue i} where
  toFun a := ⟨List.ofFn a.val, ofFn_mem i a⟩
  invFun a := ⟨Equiv.ofBijective (readRow a.val) (perm_read a.val ((mem_catalogue _ _).mp a.property).1),
    ((mem_catalogue _ _).mp a.property).2⟩
  left_inv a := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact congrFun (read_ofFn _) x
  right_inv a := by
    apply Subtype.ext
    exact ofFn_read _ (by simpa using ((mem_catalogue _ _).mp a.property).1.length_eq)

def borderOK (w : List X) : Bool :=
  (List.finRange 7).all fun j => readRow w j != j && readRow w j != j+1

theorem borderOK_iff (w : List X) :
    borderOK w = true ↔ Apart (readRow w) id ∧ Apart (readRow w) (fun j => j+1) := by
  simp [borderOK,List.all_eq_true,Apart,forall_and]

def quick (i : Fin 5) : List (List X) :=
  ((((List.finRange 7).erase i.succ.succ).permutations').map (i.succ.succ :: ·)).filter borderOK

theorem quick_nodup (i : Fin 5) : (quick i).Nodup := by
  apply List.Nodup.filter
  apply List.Nodup.map (fun _ _ h => (List.cons.inj h).2)
  exact (List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ (List.Nodup.erase _ (List.nodup_finRange _)))

theorem quick_perm (i : Fin 5) : (quick i).Perm (catalogue i) := by
  apply (List.perm_ext_iff_of_nodup (quick_nodup i) (catalogue_nodup i)).mpr
  intro w
  rw [mem_catalogue]
  simp only [quick,List.mem_filter,List.mem_map,List.mem_permutations',borderOK_iff]
  constructor
  · rintro ⟨⟨tail,perm,rfl⟩,hp⟩
    exact ⟨(List.cons_perm_iff_perm_erase).mpr ⟨List.mem_finRange _,perm⟩,rfl,hp⟩
  · rintro ⟨perm,first,props⟩
    cases w with
    | nil => have := perm.length_eq; simp at this
    | cons a t =>
      change a = i.succ.succ at first
      subst a
      exact ⟨⟨t,(List.cons_perm_iff_perm_erase.mp perm).2,rfl⟩,props⟩

end MathPapers.Combinatorics.BKWLatinSevenCatalogue
