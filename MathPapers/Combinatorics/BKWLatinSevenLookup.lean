import MathPapers.Combinatorics.BKWLatinSevenCertificate

/-! A sorted certificate tree implements the same signed histogram as the
original list of admissible last-row pairs. -/
namespace MathPapers.Combinatorics.BKWLatinSevenLookup

open BKWLatinSevenJoin BKWLatinSevenCertificate

def observed (k : ℕ) (ws : List Witness) : Tally :=
  (ws.map fun w : Witness => if w.key = k then BKWLatinSevenJoin.singleton w.sign else 0).sum

theorem observed_append (k : ℕ) (a b : List Witness) :
    observed k (a ++ b) = observed k a + observed k b := by simp [observed]

theorem observed_absent (k : ℕ) (a : List Witness) (absent : ∀ w ∈ a, w.key ≠ k) :
    observed k a = 0 := by
  induction a with
  | nil => rfl
  | cons w a ih =>
    have hw := absent w List.mem_cons_self
    have tail := ih (fun v hv => absent _ (List.mem_cons_of_mem _ hv))
    change (if w.key = k then BKWLatinSevenJoin.singleton w.sign else 0) + observed k a = 0
    simp [hw,tail]

theorem Bucket_in_key (b : Bucket) {w : Witness} (hw : w ∈ (bucketItems b)) : w.key = b.key := by
  have hh := (bucket_has_iff b w).mpr hw
  simp only [bucketHas,Bool.and_eq_true,beq_iff_eq] at hh
  exact hh.1.symm

theorem bucket_observed (k : ℕ) (b : Bucket) :
    observed k (bucketItems b) = if b.key = k then (bucketMass b) else 0 := by
  by_cases eq : b.key = k
  · have positive (xs : List ℕ) : observed k (xs.map (fun n => ⟨n,b.key,false⟩)) = (xs.length,0) := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        change (if b.key = k then BKWLatinSevenJoin.singleton false else 0) + observed k _ = _
        rw [if_pos eq,ih]
        apply Prod.ext <;> simp [BKWLatinSevenJoin.singleton,Nat.add_comm]
    have negative (xs : List ℕ) : observed k (xs.map (fun n => ⟨n,b.key,true⟩)) = (0,xs.length) := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        change (if b.key = k then BKWLatinSevenJoin.singleton true else 0) + observed k _ = _
        rw [if_pos eq,ih]
        apply Prod.ext <;> simp [BKWLatinSevenJoin.singleton,Nat.add_comm]
    rw [if_pos eq,bucketItems,observed_append,positive,negative]
    simp [bucketMass]
  · rw [if_neg eq]
    exact observed_absent _ _ (fun _ hw h => eq ((Bucket_in_key b hw).symm.trans h))

theorem bounds (t : Tree) (lo hi : ℕ) (valid : treeSorted t lo hi = true) :
    ∀ w ∈ (treeItems t), lo ≤ w.key ∧ w.key < hi := by
  induction t generalizing lo hi with
  | empty => simp [treeItems]
  | node l b r ihl ihr =>
    simp only [treeSorted,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨⟨lb,ub⟩,hl⟩,hr⟩ := valid
    intro w hw
    simp only [treeItems,List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · have h := ihl lo b.key hl w hw
      omega
    · rw [Bucket_in_key b hw]
      exact ⟨lb,ub⟩
    · have h := ihr (b.key+1) hi hr w hw
      omega

def lookup (t : Tree) (k : ℕ) : Tally := ((treeFind t k).map bucketMass).getD 0

theorem lookup_items (t : Tree) (lo hi k : ℕ) (valid : treeSorted t lo hi = true) :
    lookup t k = observed k (treeItems t) := by
  induction t generalizing lo hi with
  | empty => rfl
  | node l b r ihl ihr =>
    simp only [treeSorted,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨_,hl⟩,hr⟩ := valid
    rw [treeItems,observed_append,observed_append,bucket_observed,lookup,treeFind]
    by_cases h : k < b.key
    · rw [if_pos h,if_neg (Ne.symm (ne_of_lt h))]
      have z := observed_absent k (treeItems r) (fun w hw => by have bd := bounds _ _ _ hr w hw; omega)
      simp [z,←ihl _ _ hl,lookup]
    · by_cases d : b.key < k
      · rw [if_neg h,if_pos d,if_neg (ne_of_lt d)]
        have z := observed_absent k (treeItems l) (fun w hw => by have bd := bounds _ _ _ hl w hw; omega)
        simp [z,←ihr _ _ hr,lookup]
      · have eq : b.key = k := by omega
        have zl := observed_absent k (treeItems l) (fun w hw => by have bd := bounds _ _ _ hl w hw; omega)
        have zr := observed_absent k (treeItems r) (fun w hw => by have bd := bounds _ _ _ hr w hw; omega)
        simp [h,d,eq,zl,zr]

theorem observed_labelled (k i : ℕ) (qs : List Term) :
    observed k (labelled i qs) = (histogram qs).getD k 0 := by
  rw [histogram_spec]
  induction qs generalizing i with
  | nil => rfl
  | cons q qs ih =>
    change (if q.used = k then BKWLatinSevenJoin.singleton (lateSign q) else 0) + observed k (labelled (i+1) qs) = _
    rw [ih]
    rfl

theorem certified_lookup (t : Tree) (qs : List Term) (hi : ℕ) (sort : treeSorted t 0 hi = true)
    (validated : verifies t 0 qs = true) (size : (treeSize t) = qs.length) (k : ℕ) :
    lookup t k = (histogram qs).getD k 0 := by
  rw [lookup_items t 0 hi k sort,←observed_labelled k 0 qs]
  exact ((certificate_perm t qs validated size).map _).sum_eq.symm

end MathPapers.Combinatorics.BKWLatinSevenLookup
