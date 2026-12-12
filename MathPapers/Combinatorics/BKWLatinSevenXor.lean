import MathPapers.Combinatorics.BKWLatinSevenCover

/-! Seven one-hot digits per column cover seven symbols precisely when their
exclusive-or contains all seven bits. The forward direction uses finiteness. -/
namespace MathPapers.Combinatorics.BKWLatinSevenXor

open BKWLatinSevenFiber BKWLatinSevenMasks BKWLatinSevenCover

def xorRows : List Row → ℕ
  | [] => 0
  | r :: rs => mask r ^^^ xorRows rs

theorem xor_clean (rs : List Row) : Clean (xorRows rs) := by
  induction rs with
  | nil => intro k _; simp [xorRows]
  | cons r rs ih => exact clean_xor (clean_mask r) ih

theorem xor_test (rs : List Row) (k : ℕ) :
    (xorRows rs).testBit k = (rs.map (fun r => (mask r).testBit k)).foldr (· ^^ ·) false := by
  induction rs with
  | nil => simp [xorRows]
  | cons r rs ih => simp [xorRows,Nat.testBit_xor,ih]

theorem xor_witness (rs : List Row) (k : ℕ) (h : (xorRows rs).testBit k = true) :
    ∃ r ∈ rs, (mask r).testBit k = true := by
  induction rs with
  | nil => simp [xorRows] at h
  | cons r rs ih =>
    by_cases hr : (mask r).testBit k = true
    · exact ⟨r,List.mem_cons_self,hr⟩
    · have htail : (xorRows rs).testBit k = true := by simpa [xorRows,Nat.testBit_xor,hr] using h
      obtain ⟨s,hs,hb⟩ := ih htail
      exact ⟨s,List.mem_cons_of_mem _ hs,hb⟩

theorem single_xor (i : X) :
    (List.ofFn (fun k : X => decide (k=i))).foldr (· ^^ ·) false = true := by
  exact (by decide : ∀ i : X, (List.ofFn (fun k : X => decide (k=i))).foldr (· ^^ ·) false = true) i

theorem xor_iff (a : X → Row) :
    xorRows (List.ofFn a) = 2^49-1 ↔ ∀ j, Function.Bijective (fun i => a i j) := by
  constructor
  · intro full j
    apply Finite.surjective_iff_bijective.mp
    intro v
    have bit : (xorRows (List.ofFn a)).testBit (address j v) = true := by
      rw [full,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (address_lt _ _)
    obtain ⟨r,hr,hv⟩ := xor_witness _ _ bit
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨i,by simpa only [mask_at,decide_eq_true_eq] using hv⟩
  · intro bij
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 49
    · rw [decide_eq_true hk]
      let j : X := ⟨k / 7,by omega⟩
      let v : X := ⟨k % 7, Nat.mod_lt _ (by decide)⟩
      have index : address j v = k := by change 7*(k/7)+k%7=k; omega
      obtain ⟨i,hi⟩ := (bij j).2 v
      rw [←index,xor_test,List.map_ofFn]
      have key : (fun r : X => (mask (a r)).testBit (address j v)) =
          fun r : X => decide (r=i) := by
        funext r
        rw [mask_at,←hi]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun e => (bij j).1 e,fun e => congrArg (fun z => a z j) e⟩
      simpa only [Function.comp_def,key] using single_xor i
    · exact (xor_clean _ k (Nat.le_of_not_gt hk)).trans (decide_eq_false hk).symm

theorem or_eq_xor {a b : ℕ} (h : a &&& b = 0) : a ||| b = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hh := congrArg (fun x : ℕ => x.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at hh
  rw [Nat.testBit_or,Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

end MathPapers.Combinatorics.BKWLatinSevenXor
