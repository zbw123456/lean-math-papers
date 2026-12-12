import MathPapers.Combinatorics.CGMNRecognizedRectangle
import Mathlib.Data.Fin.Tuple.Sort

/-! Average number of short columns in a prefix of rows sorted by that number.
All sums count actual short cells; overlaps between different rows are allowed. -/
namespace MathPapers.Combinatorics.CGMNShortDensity
open Finset CGMNShortRows CGMNColumnSelection
variable {a t : ℕ}

def missing (G : Fin a → Finset (Fin t)) (i : Fin a) := (univ \ G i).card
def shortCount (G : Fin a → Finset (Fin t)) := ∑ i,missing G i
def common (G : Fin a → Finset (Fin t)) := univ.filter (fun j => ∀ i,j∈G i)
def sorted (d : Fin a → ℕ) := Tuple.sort d

theorem prefix_le_suffix (d : Fin a → ℕ) (mono : Monotone d) (k : Fin a) :
    (univ \ prefixRows k).card * (∑ i∈prefixRows k,d i) ≤
      (prefixRows k).card * (∑ j∈univ \ prefixRows k,d j) := by
  let P := prefixRows k
  let Q := univ \ P
  have cmp (i) (hi : i∈P) (j) (hj : j∈Q) : d i≤d j := by
    have left := (mem_filter.mp hi).2
    have not_in := (mem_sdiff.mp hj).2
    have far : ¬ j.val+k.val<a := fun e => not_in (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact mono (show i.val≤j.val by omega)
  calc Q.card*(∑ i∈P,d i) = ∑ j∈Q,∑ i∈P,d i := by simp
       _ ≤ ∑ j∈Q,∑ i∈P,d j := sum_le_sum (fun j hj => sum_le_sum (fun i hi => cmp i hi j hj))
       _ = P.card*(∑ j∈Q,d j) := by simp [mul_sum]

theorem prefix_average (d : Fin a → ℕ) (mono : Monotone d) (k : Fin a) :
    a*(∑ i∈prefixRows k,d i) ≤ (a-k.val)*(∑ i,d i) := by
  let P := prefixRows k
  let Q := univ \ P
  have total : (∑ i∈P,d i)+(∑ j∈Q,d j)=∑ i,d i := sum_add_sum_compl P d
  have nP : P.card=a-k.val := prefix_size k
  have card : Q.card+P.card=a := by simpa [Q] using card_sdiff_add_card_eq_card (s:=P) (t:=univ) (subset_univ P)
  have cmp := prefix_le_suffix d mono k
  change Q.card*(∑ i∈P,d i)≤P.card*(∑ j∈Q,d j) at cmp
  calc a*(∑ i∈P,d i) = P.card*(∑ i∈P,d i)+Q.card*(∑ i∈P,d i) := by rw [←Nat.add_mul, Nat.add_comm P.card Q.card, card]
       _ ≤ P.card*(∑ i∈P,d i)+P.card*(∑ j∈Q,d j) := Nat.add_le_add_left cmp _
       _ = (a-k.val)*(∑ i,d i) := by rw [←Nat.mul_add,total,nP]

theorem sorted_prefix (G : Fin a → Finset (Fin t)) (k : Fin a) :
    let p := sorted (missing G)
    a*((prefixRows k).biUnion (fun i => univ \ G (p i))).card ≤ (a-k.val)*shortCount G := by
  let p := sorted (missing G)
  have avg := prefix_average (missing G ∘ p) (Tuple.monotone_sort _) k
  have tsum : (∑ i,missing G (p i))=shortCount G := Equiv.sum_comp p (missing G)
  calc a*((prefixRows k).biUnion (fun i => univ \ G (p i))).card ≤ a*(∑ i∈prefixRows k,missing G (p i)) :=
          Nat.mul_le_mul_left _ card_biUnion_le
       _ ≤ (a-k.val)*shortCount G := by simpa only [Function.comp_apply,tsum] using avg

end MathPapers.Combinatorics.CGMNShortDensity
