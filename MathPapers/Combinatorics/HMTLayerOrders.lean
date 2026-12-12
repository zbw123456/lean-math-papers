import MathPapers.Combinatorics.HMTTheoremThree

/-! Hanson–MacGillivray–Toft Corollary 1.1. All ratios can be rounded
up before taking the minimum, since the order of a graph is integral. -/
namespace MathPapers.Combinatorics.HMTLayerOrders
open Finset HMTPartitionLayers HMTMinimalPalette HMTSmallOrders HMTBadFamilies HMTTheoremThree
variable {k n bound limit : ℕ}

def weight (N k l : ℕ) := (N-k).choose l + containCount N k l

def layerCeil (N k l : ℕ) := (2*N.choose l + (weight N k l-1)) / weight N k l

def bestLayer (N k : ℕ) := (range (N+1)).sup (layerCeil N k)

noncomputable def lowerBound (k : ℕ) := sInf {z | ∃ N, 2*k-1 ≤ N ∧ bestLayer N k = z}

theorem weight_pos {N l : ℕ} (size : 2*k-1 ≤ N) (layer : l ≤ N) : 0 < weight N k l := by
  by_cases small : l ≤ N-k
  · exact lt_of_lt_of_le (Nat.choose_pos small) (Nat.le_add_right ..)
  · have kl : k ≤ l := by omega
    unfold weight containCount
    rw [if_pos kl]
    exact lt_of_lt_of_le (Nat.choose_pos (Nat.sub_le_sub_right layer k)) (Nat.le_add_left ..)

theorem ceil_bound {N l : ℕ} (pos : 0 < weight N k l)
    (room : 2*N.choose l ≤ n * weight N k l) : layerCeil N k l ≤ n := by
  unfold layerCeil
  rw [Nat.div_le_iff_le_mul_add_pred pos, Nat.mul_comm (weight N k l) n]
  omega

theorem certificate (h : HMTTheoremTwo.badOrder n k) : ∃ N, 2*k-1 ≤ N ∧
    N.choose 2 ≤ n*k.choose 2 ∧ ∀ l, 2*N.choose l ≤ n*weight N k l := by
  obtain ⟨a,b,rfl,L,R,sizes,fail⟩ := from_graph h
  obtain ⟨X,Y,exactSize,no,pairs⟩ := minimal L R sizes fail
  refine ⟨(pool X Y).card,lemma_2 X Y exactSize no,pair_count X Y exactSize pairs,?_⟩
  exact theorem_1 _ X Y (fun i => ⟨left_sub ..,exactSize.1 i⟩) (fun j => ⟨right_sub ..,exactSize.2 j⟩) no

theorem corollary_1_1 (k : ℕ) : lowerBound k ≤ leastOrder k := by
  obtain ⟨N,hn,_,counts⟩ := certificate (attained k)
  apply (Nat.sInf_le (s := {z | ∃ N, 2*k-1 ≤ N ∧ bestLayer N k = z}) (show ∃ P, 2*k-1 ≤ P ∧ bestLayer P k = bestLayer N k from ⟨N,hn,rfl⟩)).trans
  apply Finset.sup_le
  intro l hl
  have layer : l ≤ N := Nat.le_of_lt_succ (mem_range.mp hl)
  exact ceil_bound (weight_pos hn layer) (counts l)

-- A factorial quotient evaluates the small numerical tables without
-- expanding the exponential binary recursion for Pascal's triangle.
def binom (N l : ℕ) := if l ≤ N then N.factorial/(l.factorial*(N-l).factorial) else 0

theorem binom_eq (N l : ℕ) : binom N l = N.choose l := by
  unfold binom
  split
  · rename_i h
    exact (Nat.choose_eq_factorial_div_factorial h).symm
  · rename_i h
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def midWeight (N k : ℕ) := binom (N-k) (N/2) +
  if k ≤ N/2 then binom (N-k) (N/2-k) else 0

theorem mid_eq (N k : ℕ) : midWeight N k = weight N k (N/2) := by
  simp only [midWeight,weight,containCount,binom_eq]

def rejects (k cap limit : ℕ) := decide (cap*binom k 2 < binom limit 2 ∧
  ∀ j : Fin limit, 2*k-1 ≤ j.val → cap*midWeight j.val k < 2*binom j.val (j.val/2))

theorem lower_of_table (test : rejects k bound limit = true) : bound < leastOrder k := by
  obtain ⟨cap,low⟩ := of_decide_eq_true test
  simp only [binom_eq] at cap
  obtain ⟨N,hn,pair,mid⟩ := certificate (attained k)
  by_contra! h
  have lt : N < limit := by
    by_contra! outside
    have := (Nat.choose_le_choose 2 outside).trans (pair.trans (Nat.mul_le_mul_right _ h))
    omega
  have lower := low ⟨N,lt⟩ hn
  change bound * midWeight N k < 2 * binom N (N / 2) at lower
  rw [mid_eq,binom_eq] at lower
  exact (not_le_of_gt lower) ((mid (N/2)).trans (Nat.mul_le_mul_right _ h))

set_option maxRecDepth 8192

theorem four_lower : 25 ≤ leastOrder 4 := lower_of_table (limit := 18) (by decide)
theorem five_lower : 47 ≤ leastOrder 5 := lower_of_table (limit := 31) (by decide)
theorem six_lower : 89 ≤ leastOrder 6 := lower_of_table (limit := 52) (by decide)
theorem seven_lower : 168 ≤ leastOrder 7 := lower_of_table (limit := 85) (by decide)
theorem eight_lower : 320 ≤ leastOrder 8 := lower_of_table (limit := 135) (by decide)

end MathPapers.Combinatorics.HMTLayerOrders
