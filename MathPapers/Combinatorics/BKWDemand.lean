import MathPapers.Combinatorics.BKWVariableLists

/-! The weighted budget of BKW Theorem 1 and the effect of one absorbing matching. -/
namespace MathPapers.Combinatorics.BKWDemand

open BKWReference BKWListColoring BKWKernel BKWVariableLists
variable {m : ℕ} {C : Type*} [DecidableEq C]

def active (g : Edge m → ℕ) := Finset.univ.filter fun e => 0 < g e

def decrease (g : Edge m → ℕ) (M : Finset (Edge m)) (e : Edge m) :=
  if e ∈ M then g e - 1 else g e

def weighted (G : Graph m) (r : Vector ℤ m) (g : Edge m → ℕ) (e : Edge m) :=
  ∑ f ∈ outgoing G r Finset.univ e, g f

def feasible (G : Graph m) (r : Vector ℤ m) (L : Input m C) (cs : List C) (g : Edge m → ℕ) :=
  ∀ e, 0 < g e → g e + weighted G r g e ≤ (available L e cs).card

theorem decrease_le (g : Edge m → ℕ) (M : Finset (Edge m)) (e) : decrease g M e ≤ g e := by
  unfold decrease
  split <;> omega

theorem weighted_drop (G : Graph m) (r : Vector ℤ m) (g : Edge m → ℕ) (M : Finset (Edge m))
    {e f} (seen : sees G r e f) (hf : f ∈ M) (pos : 0 < g f) :
    weighted G r (decrease g M) e < weighted G r g e := by
  apply Finset.sum_lt_sum (fun i _ => decrease_le g M i)
  exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,seen⟩,by simp [decrease,hf]; omega⟩

theorem feasible_after (G : Graph m) (r : Vector ℤ m) (L : Input m C) (c : C) (cs : List C)
    (g : Edge m → ℕ) (M : Finset (Edge m)) (sub : M ⊆ offered L (active g) c)
    (absorb : absorbs G r (offered L (active g) c) M) (h : feasible G r L (c :: cs) g) :
    feasible G r L cs (decrease g M) := by
  intro e he
  have le := decrease_le g M e
  have pos := he.trans_le le
  have old := h e pos
  have weak : weighted G r (decrease g M) e ≤ weighted G r g e :=
    Finset.sum_le_sum (fun i _ => decrease_le g M i)
  by_cases hc : c ∈ palette L e
  · have eq : available L e (c :: cs) = insert c (available L e cs) := by
      ext k
      by_cases hk : k = c <;> simp [available,hk,hc]
    rw [eq] at old
    have := Finset.card_insert_le c (available L e cs)
    obtain hit | ⟨f,hf,seen⟩ := absorb e (Finset.mem_filter.mpr ⟨by simpa [active] using pos,hc⟩)
    · have eq' : decrease g M e = g e - 1 := if_pos hit
      omega
    · have fpos : 0 < g f := (Finset.mem_filter.mp (Finset.mem_filter.mp (sub hf)).1).2
      have := weighted_drop G r g M seen hf fpos
      omega
  · have eq : available L e (c :: cs) = available L e cs := by
      ext k
      by_cases hk : k = c <;> simp [available,hk,hc]
    rw [eq] at old
    omega

/-- Each row contains exactly its demand in distinct offered colours. A colour class is a matching. -/
def valid (G : Graph m) (L : Input m C) (g : Edge m → ℕ) (v : Edge m → List C) : Prop :=
  (∀ e, (v e).Nodup ∧ (v e).length = g e ∧ ∀ k ∈ v e, k ∈ L.get e) ∧
  ∀ e f, adjacent G e f → ∀ k ∈ v e, k ∈ v f → e = f

def prepend (M : Finset (Edge m)) (c : C) (v : Edge m → List C) (e : Edge m) :=
  if e ∈ M then c :: v e else v e

omit [DecidableEq C] in
theorem prepend_mem (M : Finset (Edge m)) (c : C) (v : Edge m → List C) (e k) :
    k ∈ prepend M c v e ↔ (k = c ∧ e ∈ M) ∨ k ∈ v e := by
  by_cases he : e ∈ M <;> simp [prepend,he]

theorem prepend_valid (G : Graph m) (L : Input m C) (g : Edge m → ℕ) (M : Finset (Edge m))
    (c : C) (v : Edge m → List C) (sub : M ⊆ offered L (active g) c)
    (hm : matching G M) (fresh : ∀ e, c ∉ v e) (h : valid G L (decrease g M) v) :
    valid G L g (prepend M c v) := by
  constructor
  · intro e
    obtain ⟨nd,len,mem⟩ := h.1 e
    by_cases he : e ∈ M
    · obtain ⟨a,b⟩ := Finset.mem_filter.mp (sub he)
      have pos : 0 < g e := (Finset.mem_filter.mp a).2
      have hc : c ∈ L.get e := List.mem_toFinset.mp b
      simp only [prepend,if_pos he,List.nodup_cons,List.length_cons]
      rw [len]
      simp only [decrease,if_pos he]
      exact ⟨⟨fresh e,nd⟩,by omega,fun k hk => (List.mem_cons.mp hk).elim (fun eq => eq ▸ hc) (mem k)⟩
    · simpa [prepend,decrease,he] using h.1 e
  · intro e f adj k he hf
    rcases (prepend_mem ..).mp he with ⟨rfl,em⟩ | ek <;> rcases (prepend_mem ..).mp hf with ⟨eq,fm⟩ | fk
    · exact hm e em f fm adj
    · exact False.elim (fresh f fk)
    · exact False.elim (fresh e (eq ▸ ek))
    · exact h.2 e f adj k ek fk

theorem valid_sets (G : Graph m) (L : Input m C) (g : Edge m → ℕ) (v : Edge m → List C)
    (h : valid G L g v) :
    (∀ e, (v e).toFinset.card = g e ∧ (v e).toFinset ⊆ (L.get e).toFinset) ∧
      ∀ e f, e ≠ f → adjacent G e f → Disjoint (v e).toFinset (v f).toFinset := by
  constructor
  · intro e
    obtain ⟨nd,len,mem⟩ := h.1 e
    exact ⟨(List.toFinset_card_of_nodup nd).trans len,fun k hk =>
      List.mem_toFinset.mpr (mem k (List.mem_toFinset.mp hk))⟩
  · intro e f hne adj
    exact Finset.disjoint_left.mpr fun k he hf =>
      hne (h.2 e f adj k (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf))

end MathPapers.Combinatorics.BKWDemand
