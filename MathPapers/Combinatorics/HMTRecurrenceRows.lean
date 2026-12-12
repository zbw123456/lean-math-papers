import MathPapers.Combinatorics.HMTSelectorParity
import MathPapers.Combinatorics.HMTMinimalPalette

/-! Explicit, computably indexed list families in HMT Theorem 3. -/
namespace MathPapers.Combinatorics.HMTRecurrenceRows
open Finset HMTPartitionLayers HMTSelectorParity
variable {k a b : ℕ}

def bitIndex (k : ℕ) : Bits k ≃ Fin (2^k) :=
  (Equiv.piCongrRight fun _ : Fin k => finTwoEquiv.symm).trans finFunctionFinEquiv

def index (k a : ℕ) : ((Fin (k+1) × Fin a) ⊕ Bits k) ≃ Fin ((k+1)*a+2^k) :=
  (Equiv.sumCongr finProdFinEquiv (bitIndex k)).trans finSumFinEquiv

def label (i : Fin k) (v : Bool) : ℕ := 2*i.val+v.toNat

theorem label_eq {i j : Fin k} {v w} (eq : label i v = label j w) : i=j ∧ v=w := by
  cases v <;> cases w <;> simp [label,Bool.toNat] at eq ⊢ <;> omega

theorem label_lt (i : Fin k) (v) : label i v < 2*k := by cases v <;> simp [label,Bool.toNat]; omega

def pair (i : Fin k) : Finset ℕ := {label i false,label i true}

def translate (k : ℕ) (A : Finset ℕ) := A.image fun z => 2*k+z

def enlarged (i : Fin k) (A : Finset ℕ) := pair i ∪ translate k A

theorem pair_member (i : Fin k) (z) : z ∈ pair i ↔ ∃ d, label i d = z := by
  constructor
  · intro h
    rcases (by simpa only [pair,mem_insert,mem_singleton] using h : z=label i false ∨ z=label i true) with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  · rintro ⟨d,rfl⟩
    cases d <;> simp [pair]

theorem enlarged_card (i : Fin k) (A : Finset ℕ) : (enlarged i A).card = A.card+2 := by
  have ne : label i false ≠ label i true := fun eq => Bool.false_ne_true (label_eq eq).2
  have dis : Disjoint (pair i) (translate k A) := by
    apply disjoint_left.mpr
    intro z hz hA
    obtain ⟨v,rfl⟩ := (pair_member ..).mp hz
    obtain ⟨x,_,eq⟩ := mem_image.mp hA
    have := label_lt i v
    omega
  rw [enlarged,card_union_of_disjoint dis]
  have sent : (translate k A).card = A.card := card_image_of_injective A (fun x y eq => by omega)
  simp [pair,ne,sent,Nat.add_comm]

def transversal (f : Bits k) := univ.image fun i => label i (f i)

theorem trans_card (f : Bits k) : (transversal f).card=k := by
  rw [transversal,card_image_of_injective _ (fun _ _ h => (label_eq h).1)]
  simp

def family (left : Bool) (L : Fin a → Finset ℕ) (u : (Fin (k+1) × Fin a) ⊕ Bits k) : Finset ℕ :=
  match u with
  | .inl (i,j) => enlarged i (L j)
  | .inr t => transversal (if left then encode true t else mirror (encode false t))

def rows (k : ℕ) (left : Bool) (L : Fin a → Finset ℕ) (s : Fin ((k+1)*a+2^k)) := family left L ((index k a).symm s)

@[simp]
theorem rows_index (left : Bool) (L : Fin a → Finset ℕ) (u) : rows k left L (index k a u) = family left L u := by simp [rows]

theorem row_size (k : ℕ) (left : Bool) (L : Fin a → Finset ℕ) (sz : ∀j, (L j).card+2=k+1) (s) :
    (rows k left L s).card = k+1 := by
  unfold rows family
  split
  · rw [enlarged_card]; apply sz
  · exact trans_card _

theorem left_trans {f : Bits (k+1)} (ok : outside f) (L : Fin a → Finset ℕ) :
    ∃ i, rows k true L i = transversal f := by
  refine ⟨index k a (.inr (Fin.tail f)),?_⟩
  rw [rows_index]
  change transversal (encode true (Fin.tail f)) = _
  rw [←show parity f=true from ok,encode_all]

theorem right_trans {f : Bits (k+1)} (ok : inside f) (R : Fin b → Finset ℕ) :
    ∃ j, rows k false R j = transversal f := by
  refine ⟨index k b (.inr (Fin.tail (mirror f))),?_⟩
  rw [rows_index]
  change transversal (mirror (encode false (Fin.tail (mirror f)))) = _
  rw [←show parity (mirror f)=false from ok,encode_all,mirror_twice]

end MathPapers.Combinatorics.HMTRecurrenceRows
