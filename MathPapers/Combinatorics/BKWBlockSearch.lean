import MathPapers.Combinatorics.BKWVertexGraph

/-! Recover a block from two of its vertices by discarding components beyond separators. -/
namespace MathPapers.Combinatorics.BKWBlockSearch

open BKWVertexGraph BKWCut
variable {n m : ℕ}

def firstVertex (p : Fin n → Bool) := ((List.finRange n).filter p).head?

theorem first_some {p : Fin n → Bool} {v} (h : firstVertex p = some v) : p v = true := by
  exact (List.mem_filter.mp (List.mem_of_mem_head? (by simpa [firstVertex] using h : v ∈ ((List.finRange n).filter p).head?))).2

theorem first_none {p : Fin n → Bool} (h : firstVertex p = none) (v) : ¬p v = true := by
  have empty := List.head?_eq_none_iff.mp h
  intro hv
  have mem := List.mem_filter.mpr ⟨List.mem_finRange v,hv⟩
  rw [empty] at mem
  exact List.not_mem_nil mem

def branchSet (G : Multi n m) (S : Nodes n) (a b v : Fin n) :=
  component G (S.erase v) (if a = v then b else a)

def separator (G : Multi n m) (S : Nodes n) (a b : Fin n) :=
  firstVertex fun v => decide (v ∈ S ∧ branchSet G S a b v ≠ S.erase v)

def isolate (G : Multi n m) (a b : Fin n) : ℕ → Nodes n → Nodes n
  | 0,S => S
  | k+1,S => match separator G S a b with
    | none => S
    | some v => isolate G a b k (insert v (branchSet G S a b v))

theorem isolate_block (G : Multi n m) {D B : Nodes n} (hb : block G D B)
    {a b : Fin n} (ab : a ≠ b) (ha : a ∈ B) (hB : b ∈ B) (k) (S : Nodes n)
    (lo : B ⊆ S) (hi : S ⊆ D) (con : connected G S) (fuel : S.card ≤ k) :
    isolate G a b k S = B := by
  induction k generalizing S with
  | zero =>
    have := Finset.card_pos.mpr ⟨a,lo ha⟩
    omega
  | succ k ih =>
    cases cut : separator G S a b with
    | none =>
      have stable (v) (hv : v ∈ S) : branchSet G S a b v = S.erase v := by
        by_contra h
        exact first_none cut v (decide_eq_true ⟨hv,h⟩)
      simp only [isolate,cut]
      apply hb.2.2 _ lo hi
      exact ⟨con,fun v hv => (stable v hv) ▸ component_connected G _ _⟩
    | some v =>
      obtain ⟨vs,ne⟩ := of_decide_eq_true (first_some cut)
      let r := if a = v then b else a
      let K := branchSet G S a b v
      have rb : r ∈ B.erase v := by
        by_cases av : a = v <;> simp [r,av,ha,hB,show a = v → b ≠ v from fun eq => eq ▸ Ne.symm ab]
      have rs := Finset.erase_subset_erase v lo rb
      obtain ⟨rk,ks,closed⟩ := component_spec G (S.erase v) rs
      change r ∈ K at rk
      change K ⊆ S.erase v at ks
      have kv : v ∉ K := fun h => Finset.not_mem_erase v S (ks h)
      have toS := ks.trans (Finset.erase_subset v S)
      have nk : K ≠ S := fun eq => kv (eq ▸ vs)
      obtain ⟨x,xk,y,ys,yk,xy⟩ := con K toS ⟨r,rk⟩ nk
      have yv : y = v := by
        exact Classical.byContradiction fun h => yk (closed x xk y (Finset.mem_erase.mpr ⟨h,ys⟩) xy)
      have con' : connected G (insert v K) := connected_insert G (component_connected G _ _) xk (yv ▸ xy)
      have Bcon : connected G (B.erase v) := by
        by_cases vb : v ∈ B
        · exact hb.2.1.2 v vb
        · simpa [Finset.erase_eq_of_not_mem vb] using hb.2.1.1
      have keep : B.erase v ⊆ K := connected_subset G Bcon (Finset.erase_subset_erase v lo) ⟨r,rb,rk⟩ closed
      have lo' : B ⊆ insert v K := by
        intro z hz
        by_cases zv : z = v
        · simp [zv]
        · exact Finset.mem_insert_of_mem (keep (Finset.mem_erase.mpr ⟨zv,hz⟩))
      have inc := Finset.insert_subset vs toS
      have lt : (insert v K).card < S.card := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ks,ne⟩)
        rw [Finset.card_insert_of_not_mem kv]
        rw [Finset.card_erase_of_mem vs] at this
        omega
      simp only [isolate,cut]
      exact ih (insert v K) lo' (inc.trans hi) con' (by omega)

end MathPapers.Combinatorics.BKWBlockSearch
