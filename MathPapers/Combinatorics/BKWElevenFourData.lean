import MathPapers.Combinatorics.BKWCubicTenBoardProof

/-! States record missing columns as six-bit masks. Each transition
will be checked using its row and column permutations. -/
namespace MathPapers.Combinatorics.BKWElevenFourData
open Finset BKWCubicTenBoardData

abbrev I := Fin 5
abbrev J := Fin 6
abbrev Mask := J → Bool
abbrev Pattern := I → Mask

def bits (b : ℕ) (j : J) := b.testBit j.val

def pair (n : Fin 15) : Mask := bits ([3,5,9,17,33,6,10,18,34,12,20,36,24,40,48].getD n.val 0)

def add (D : Pattern) (k : I) (y : Mask) : Pattern := fun i => if i=k then y else D i

def extra (D : Pattern) : Mask := fun j => decide (∀ i : I, i≠4 → D i j=false)

def last (D : Pattern) (n : Fin 16) : Mask :=
  if h : n.val<15 then pair ⟨n.val,h⟩ else extra D

def six (f : Mask) : ℕ := (f 0).toNat+(f 1).toNat+(f 2).toNat+(f 3).toNat+(f 4).toNat+(f 5).toNat

def valid (D : Pattern) := 2≤six (D 4) ∧ ∀ j, 1≤count (fun i => D i j) ∧ count (fun i => D i j)≤3

instance (D : Pattern) : Decidable (valid D) := by unfold valid; infer_instance

structure Move (t : ℕ) where
  tag : Fin t
  r : I → I
  c : J → J

def works {t : ℕ} (a : I) (D : Pattern) (T : Fin t → Pattern) (w : Move t) :=
  (∀ i j, w.r i=w.r j → i=j) ∧ (∀ i j, w.c i=w.c j → i=j) ∧
  (∀ i, i≤a → w.r i≤a) ∧ (∀ i, a < i → w.r i=i) ∧
  ∀ i j, i≤a → T w.tag i j=D (w.r i) (w.c j)

instance {t : ℕ} (a : I) (D : Pattern) (T : Fin t → Pattern) (w : Move t) :
    Decidable (works a D T w) := by unfold works; infer_instance

def stage0 (h : Fin 1) (i : I) : Mask :=
  bits (([[0,0,0,0,0]].getD h.val []).getD i.val 0)

def stage1 (h : Fin 1) (i : I) : Mask :=
  bits (([[3,0,0,0,0]].getD h.val []).getD i.val 0)

def stage2 (h : Fin 3) (i : I) : Mask :=
  bits (([[3,3,0,0,0],[3,5,0,0,0],[3,12,0,0,0]].getD h.val []).getD i.val 0)

def stage3 (h : Fin 8) (i : I) : Mask :=
  bits (([[3,3,3,0,0],[3,3,5,0,0],[3,3,12,0,0],[3,5,9,0,0],[3,5,6,0,0],[3,5,10,0,0],[3,5,24,0,0],[3,12,48,0,0]].getD h.val []).getD i.val 0)

def stage4 (h : Fin 21) (i : I) : Mask :=
  bits (([[3,3,3,3,0],[3,3,3,5,0],[3,3,3,12,0],[3,3,5,5,0],[3,3,5,9,0],[3,3,5,6,0],[3,3,5,10,0],[3,3,5,12,0],[3,3,5,24,0],[3,3,12,12,0],[3,3,12,20,0],[3,3,12,48,0],[3,5,9,17,0],[3,5,9,6,0],[3,5,9,18,0],[3,5,9,48,0],[3,5,6,24,0],[3,5,10,12,0],[3,5,10,20,0],[3,5,10,48,0],[3,5,24,40,0]].getD h.val []).getD i.val 0)

def host (h : Fin 15) (i : I) : Mask :=
  bits (([[48,12,3,3,3],[56,6,5,3,3],[48,10,5,3,3],[48,12,5,3,3],[40,24,5,3,3],[34,18,9,5,3],[48,6,9,5,3],[36,18,9,5,3],[48,18,9,5,3],[48,48,9,5,3],[48,12,12,3,3],[40,20,12,3,3],[40,24,6,5,3],[48,12,10,5,3],[40,20,10,5,3]].getD h.val []).getD i.val 0)

end MathPapers.Combinatorics.BKWElevenFourData
