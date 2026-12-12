import MathPapers.Combinatorics.BKWLatinTrade
import Mathlib.Data.Fin.VecNotation

/-! Representatives of the seven possible second-row cycle types, and six
explicit sign-reversing trades. The remaining representative is the long cycle. -/
namespace MathPapers.Combinatorics.BKWLatinTypes

open Equiv Finset BKWLatinBorder BKWLatinRelabel BKWLatinTrade
open scoped BigOperators

def word {k : ℕ} : List (Fin k × Fin k) → Perm (Fin k)
  | [] => 1
  | (a,b)::xs => (word xs).trans (Equiv.swap a b)

def parity {k : ℕ} : List (Fin k × Fin k) → ℤˣ
  | [] => 1
  | (a,b)::xs => (if a=b then 1 else -1) * parity xs

theorem word_sign {k : ℕ} (xs : List (Fin k × Fin k)) : (word xs).sign = parity xs := by
  induction xs with
  | nil => simp [word,parity]
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    by_cases h : a=b
    · subst b; simp [word,parity,ih]
    · simp [word,parity,h,Equiv.Perm.sign_trans,Equiv.Perm.sign_swap h,ih]

def representativeWords : Fin 7 → List (Idx × Idx) :=
  ![[(4,6),(4,5),(2,3),(0,1)],
    [(2,6),(2,5),(2,4),(2,3),(0,1)],
    [(5,6),(3,4),(0,2),(0,1)],
    [(3,6),(3,5),(3,4),(0,2),(0,1)],
    [(4,6),(4,5),(0,3),(0,2),(0,1)],
    [(5,6),(0,4),(0,3),(0,2),(0,1)],
    [(0,6),(0,5),(0,4),(0,3),(0,2),(0,1)]]

def rep (k : Fin 7) : P := word (representativeWords k)

def symbolWords : Fin 6 → List (Fin 7 × Fin 7) :=
  ![[],
    [(4,5),(3,6)],
    [],
    [(4,6)],
    [(5,6)],
    []]

def columnWords : Fin 6 → List (Fin 7 × Fin 7) :=
  ![[(2,3)],
    [(3,5),(2,6)],
    [(3,4)],
    [(4,5),(3,6)],
    [(4,6)],
    [(5,6)]]

def tailWords : Fin 6 → List (Fin 5 × Fin 5) :=
  ![[],
    [(2,3),(1,4)],
    [],
    [(2,4)],
    [(3,4)],
    []]

def rowWords : Fin 6 → Fin 7 → List (Idx × Idx) :=
  ![![[],
    [],
    [(0,1)],
    [(0,1)],
    [],
    [],
    []],
    ![[(4,5),(3,6)],
    [(4,5),(3,6)],
    [(4,5),(3,6),(0,1)],
    [(4,5),(3,6),(0,1)],
    [(4,5),(3,6),(0,1)],
    [(4,5),(3,6),(0,1)],
    [(4,5),(3,6),(0,1)]],
    ![[],
    [],
    [],
    [(0,1)],
    [(0,1)],
    [],
    []],
    ![[(4,6)],
    [(4,6)],
    [(4,6)],
    [(4,6),(0,1)],
    [(4,6),(0,1)],
    [(4,6),(0,1)],
    [(4,6),(0,1)]],
    ![[(5,6)],
    [(5,6)],
    [(5,6)],
    [(5,6)],
    [(5,6),(0,1)],
    [(5,6),(0,1)],
    [(5,6),(0,1)]],
    ![[],
    [],
    [],
    [],
    [],
    [(0,1)],
    [(0,1)]]]

def trade (k : Fin 6) : Trade (rep k.castSucc) where
  symbols := word (symbolWords k)
  columns := word (columnWords k)
  rows j := word (rowWords k j)
  tailRows := word (tailWords k)
  first := (by decide : ∀ a : Fin 6, ∀ j, (word (rowWords a j) 0=0 ∧ word (symbolWords a) (word (columnWords a) j)=j) ∨ (word (rowWords a j) 0=1 ∧ word (symbolWords a) (rep a.castSucc (word (columnWords a) j))=j)) k
  second := (by decide : ∀ a : Fin 6, ∀ j, (word (rowWords a j) 1=0 ∧ word (symbolWords a) (word (columnWords a) j)=rep a.castSucc j) ∨ (word (rowWords a j) 1=1 ∧ word (symbolWords a) (rep a.castSucc (word (columnWords a) j))=rep a.castSucc j)) k
  tail := (by decide : ∀ a : Fin 6, ∀ i : Fin 5, ∀ j, word (rowWords a j) i.succ.succ = (word (tailWords a) i).succ.succ) k
  col_zero := (by decide : ∀ a : Fin 6, word (columnWords a) 0=0) k
  fixed_col := (by decide : ∀ a : Fin 6, ∀ i, word (symbolWords a) (word (rowWords a 0) i) = i) k
  undo_symbol := (by decide : ∀ a : Fin 6, ∀ x, word (symbolWords a) (word (symbolWords a) x)=x) k
  undo_col := (by decide : ∀ a : Fin 6, ∀ j, word (columnWords a) (word (columnWords a) j)=j) k
  undo_row := (by decide : ∀ a : Fin 6, ∀ i j, word (rowWords a (word (columnWords a) j)) (word (rowWords a j) i)=i) k
  parity := by
    simp only [word_sign]
    exact (by decide : ∀ a : Fin 6, (parity (columnWords a)*parity (symbolWords a))^5 * (parity (symbolWords a))^7 * (∏ j, parity (rowWords a j)) = -1) k

theorem short_vanishes (k : Fin 6) : fiberSum (rep k.castSucc) = 0 := vanishes (trade k)

theorem long_is_shift : rep 6 = Equiv.addRight (1 : Idx) := Equiv.ext (by decide : ∀ j, rep 6 j = j+1)

end MathPapers.Combinatorics.BKWLatinTypes
