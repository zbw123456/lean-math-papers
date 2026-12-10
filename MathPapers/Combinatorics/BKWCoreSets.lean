import MathPapers.Combinatorics.BKWForestRank
import MathPapers.Combinatorics.BKWSevenPaint

/-! The 2-core of the underlying simple graph, computed without deleting parallel row identities. -/
namespace MathPapers.Combinatorics.BKWCoreSets

open Finset BKWCut BKWVertexGraph BKWSevenPaint BKWForestRank
variable {n m : ℕ}

def rows (G : Multi n m) (S : Nodes n) : Finset (Fin m) :=
  univ.filter fun e => G.first.get e ∈ S ∧ G.second.get e ∈ S

def active (G : Multi n m) (S : Nodes n) : Active n m := S.disjSum (rows G S)

@[simp]
theorem vertex_active (G : Multi n m) (S : Nodes n) (x) : Sum.inl x ∈ active G S ↔ x ∈ S := by
  simp [active]

@[simp]
theorem edge_active (G : Multi n m) (S : Nodes n) (e) :
    Sum.inr e ∈ active G S ↔ G.first.get e ∈ S ∧ G.second.get e ∈ S := by simp [active,rows]

theorem active_mono (G : Multi n m) {T S : Nodes n} (h : T ⊆ S) : active G T ⊆ active G S := by
  rintro (v|e) <;> simp only [vertex_active,edge_active]
  · exact fun hv => h hv
  · exact fun ⟨a,b⟩ => ⟨h a,h b⟩

@[simp]
theorem active_all (G : Multi n m) : active G univ = univ := by ext (v|e) <;> simp

def coreOn (G : Multi n m) : ℕ → Nodes n → Nodes n
  | 0,S => S
  | k+1,S => match leaf? G S with
    | none => S
    | some a => coreOn G k (S.erase a)

def core (G : Multi n m) : Nodes n := coreOn G n univ

def minTwo (G : Multi n m) (S : Nodes n) := ∀ v ∈ S, 2 ≤ (nbr G S v).card

theorem coreOn_subset (G : Multi n m) (k) (S : Nodes n) : coreOn G k S ⊆ S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [coreOn]
    split
    · rfl
    · exact (ih _).trans (erase_subset ..)

theorem coreOn_minTwo (G : Multi n m) (k) (S : Nodes n) (fuel : S.card ≤ k) : minTwo G (coreOn G k S) := by
  induction k generalizing S with
  | zero =>
    have h : S = ∅ := card_eq_zero.mp (by omega)
    simp [coreOn,h,minTwo]
  | succ k ih =>
    cases h : leaf? G S with
    | none =>
      simp only [coreOn,h]
      intro v hv
      by_contra! small
      exact List.find?_eq_none.mp h v (List.mem_finRange v) (decide_eq_true ⟨hv,by omega⟩)
    | some a =>
      have count := card_erase_add_one (picked h).1
      simpa only [coreOn,h] using ih (S.erase a) (by omega)

theorem stable_subset (G : Multi n m) (k) {S T : Nodes n} (sub : T ⊆ S) (stable : minTwo G T) :
    T ⊆ coreOn G k S := by
  induction k generalizing S with
  | zero => exact sub
  | succ k ih =>
    cases h : leaf? G S with
    | none => simpa only [coreOn,h] using sub
    | some a =>
      have absent : a ∉ T := by
        intro ha
        have bound : (nbr G T a).card ≤ (nbr G S a).card := card_le_card (filter_subset_filter _ sub)
        have := (picked h).2
        have := stable a ha
        omega
      simpa only [coreOn,h] using ih (S := S.erase a) (fun x hx => mem_erase.mpr ⟨fun eq => absent (eq ▸ hx),sub hx⟩)

theorem core_greatest (G : Multi n m) : minTwo G (core G) ∧ ∀ T, minTwo G T → T ⊆ core G :=
  ⟨coreOn_minTwo G n univ (by simp),fun _ h => stable_subset G n (subset_univ _) h⟩

theorem core_forest (G : Multi n m) (forest : BKWForestLeaves.IsForest G) : core G = ∅ := by
  by_contra nonempty
  obtain ⟨v,hv,small⟩ := BKWForestLeaves.exists_leaf G forest _ (nonempty_iff_ne_empty.mpr nonempty)
  have := (core_greatest G).1 v hv
  omega

end MathPapers.Combinatorics.BKWCoreSets
