import MathPapers.Combinatorics.BKWMatchingInterface
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring

/-! Shared bit-level protocol. Rows are deduplicated and carry multiplicity one.
The external Lean process reads exactly the bits for the proved input coding. -/
namespace MathPapers.Combinatorics.BKWMatchingWire
open BKWMatchingInterface

def numeral (k : ℕ) := List.replicate k.bits.length false ++ true :: k.bits

def edge {n} (p : Pair n) := numeral p.val.1.val ++ numeral p.val.2.val ++ numeral 1

def encode (n : ℕ) (rows : List (Pair n)) :=
  let rs := rows.dedup
  numeral n ++ numeral rs.length ++ rs.flatMap edge

def ascii (b : Bool) : Char := if b then '1' else '0'

def bits (s : List Char) := s.map (· == '1')

def line (packet : List Bool) := packet.map ascii

theorem read_line (p : List Bool) : bits (line p) = p := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> simp_all [bits,line,ascii]

theorem numeral_size (k : ℕ) : (numeral k).length ≤ 2*k+3 := by
  have pow : k < 2^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have sz := Nat.size_le.mpr pow
  simp only [numeral,List.length_append,List.length_replicate,List.length_cons,Nat.size_eq_bits_len]; omega

theorem encoded_size (n : ℕ) (rows : List (Pair n)) : (encode n rows).length ≤ 16*(n+rows.length+2)^2 := by
  have per (p : Pair n) : (edge p).length ≤ 4*n+11 := by
    have := numeral_size p.val.1.val; have := numeral_size p.val.2.val
    have := numeral_size 1; have := p.val.1.isLt; have := p.val.2.isLt
    simp only [edge,List.length_append]; omega
  have flat (xs : List (Pair n)) : (xs.flatMap edge).length ≤ xs.length*(4*n+11) := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]; have := per a; omega
  have le : rows.dedup.length ≤ rows.length := (List.dedup_sublist rows).length_le
  have a := (flat rows.dedup).trans (Nat.mul_le_mul_right _ le)
  have := numeral_size n; have := numeral_size rows.dedup.length
  simp only [encode,List.length_append]
  ring_nf at a ⊢
  omega

end MathPapers.Combinatorics.BKWMatchingWire
