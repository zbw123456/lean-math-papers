import MathPapers.Combinatorics.BKWCrownLatin
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange

/-! A row-by-row search for the idempotent Latin squares of order five.
The last row is chosen first, so that each completed list is in its usual order. -/
namespace MathPapers.Combinatorics.BKWCrownCatalogue

open BKWCrownLatin

abbrev Word := List I
abbrev Grid := List Word

def entry (w : Word) (j : I) : I := w[j.val]?.getD 0

def read (b : Grid) (i j : I) : I := entry (b[i.val]?.getD []) j

def encode (a : I → I → I) : Grid := List.ofFn fun i => List.ofFn (a i)

theorem read_row (f : I → I) : entry (List.ofFn f) = f := by
  funext j
  simp only [entry, List.getElem?_ofFn, dif_pos j.isLt, Option.getD_some]

theorem read_encode (a : I → I → I) : read (encode a) = a := by
  funext i j
  simp only [read, encode, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
  exact congrFun (read_row _) j

def catalogue (i : I) : List Word :=
  (List.finRange 5).permutations'.filter fun w => entry w i == i

theorem mem_catalogue (a : Idempotent) (i : I) :
    List.ofFn (a.val.val i) ∈ catalogue i := by
  simp only [catalogue, List.mem_filter, List.mem_permutations', beq_iff_eq]
  refine ⟨?_, (congrFun (read_row _) i).trans (a.property i)⟩
  let e := BKWLatinBorder.rowPerm a.val i
  simpa [e, BKWLatinBorder.rowPerm, List.ofFn_eq_map] using e.map_finRange_perm

def apart (w v : Word) : Bool :=
  (List.finRange 5).all fun j => entry w j != entry v j

theorem rows_apart (a : Idempotent) {i k : I} (hne : i ≠ k) :
    apart (List.ofFn (a.val.val i)) (List.ofFn (a.val.val k)) = true := by
  simp only [apart, List.all_eq_true, List.mem_finRange, forall_const, read_row, bne_iff_ne]
  intro j eq
  exact hne ((a.val.property.2 j).1 eq)

def searchWith (rows : I → List Word) : List I → Grid → List Grid
  | [], prior => [prior]
  | i :: rest, prior =>
    (rows i).flatMap fun w =>
      if prior.all (apart w) then searchWith rows rest (w :: prior) else []

theorem search_contains (a : Idempotent) (todo doneRows : List I)
    (distinct : (todo.reverse ++ doneRows).Nodup) :
    (todo.reverse ++ doneRows).map (fun i => List.ofFn (a.val.val i)) ∈
      searchWith catalogue todo (doneRows.map (fun i => List.ofFn (a.val.val i))) := by
  induction todo generalizing doneRows with
  | nil => simp [searchWith]
  | cons i tail ih =>
    have eq : (i :: tail).reverse ++ doneRows = tail.reverse ++ i :: doneRows := by simp
    rw [eq] at distinct ⊢
    have away : i ∉ doneRows := (List.nodup_cons.mp ((List.nodup_append.mp distinct).2.1)).1
    have allowed : (doneRows.map (fun k => List.ofFn (a.val.val k))).all
        (apart (List.ofFn (a.val.val i))) = true := by
      rw [List.all_eq_true]
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact rows_apart a (by rintro rfl; exact away hj)
    rw [searchWith, List.mem_flatMap]
    refine ⟨_, mem_catalogue a i, ?_⟩
    rw [allowed, if_pos rfl]
    exact ih (i :: doneRows) distinct

def squares : List Grid := searchWith catalogue (List.finRange 5).reverse []

theorem encode_mem (a : Idempotent) : encode a.val.val ∈ squares := by
  have h := search_contains a (List.finRange 5).reverse [] (by simp [List.nodup_finRange])
  simpa [squares, encode, List.ofFn_eq_map] using h

def valid (b : Grid) : Prop :=
  encode (read b) = b ∧ (∀ i, Function.Injective (read b i)) ∧
    (∀ j, Function.Injective (fun i => read b i j)) ∧ ∀ i, read b i i = i

instance validDecidable (b : Grid) : Decidable (valid b) := by
  unfold valid Function.Injective
  infer_instance

def decode (b : Grid) (h : valid b) : Idempotent :=
  ⟨⟨read b, fun i => Finite.injective_iff_bijective.mp (h.2.1 i),
            fun j => Finite.injective_iff_bijective.mp (h.2.2.1 j)⟩, h.2.2.2⟩

def equivOfValid (h : ∀ b ∈ squares, valid b) : Idempotent ≃ {b : Grid // b ∈ squares.toFinset} where
  toFun a := ⟨_, List.mem_toFinset.mpr (encode_mem a)⟩
  invFun b := decode b.val (h _ (List.mem_toFinset.mp b.property))
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact read_encode _
  right_inv b := Subtype.ext (h _ (List.mem_toFinset.mp b.property)).1

end MathPapers.Combinatorics.BKWCrownCatalogue
