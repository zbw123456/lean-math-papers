import MathPapers.Combinatorics.BKWSevenState

/-! Delete a light row, uncolouring its low endpoint first in the total case.
The held-edge invariant keeps the original adjacent-vertex constraints. -/
namespace MathPapers.Combinatorics.BKWSevenPeel
open BKWCut BKWSevenPaint BKWSevenState
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def mode (S : Active n m) (eps : ℕ) := ∀ x : Fin n, Sum.inl x ∈ S → eps=1

def eligible (eps : ℕ) : Item n m → Prop
  | .inl _ => eps=1
  | .inr _ => True

def safe (G : Multi n m) (L : Item n m → List C) (S : Active n m) (t : Item n m) :=
  t ∈ S ∧ (neighbors G S t).card < (L t).toFinset.card ∧ held G (S.erase t)

instance (G : Multi n m) (L : Item n m → List C) (S : Active n m) (t) : Decidable (safe G L S t) := by
  unfold safe; infer_instance

def items (n m : ℕ) : List (Item n m) := (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

theorem member (t : Item n m) : t ∈ items n m := by cases t <;> simp [items]

def first (G : Multi n m) (L : Item n m → List C) (S : Active n m) :=
  (items n m).find? fun t => decide (safe G L S t)

theorem found {G : Multi n m} {L : Item n m → List C} {S t} (h : first G L S = some t) : safe G L S t :=
  of_decide_eq_true (List.find?_some (p := fun z => decide (safe G L S z)) h)

theorem absent {G : Multi n m} {L : Item n m → List C} {S} (h : first G L S = none) (t) : ¬ safe G L S t := by
  intro y
  exact List.find?_eq_none.mp h t (member t) (decide_eq_true y)

theorem light {G : Multi n m} {L : Item n m → List C} {S : Active n m} {eps D k : ℕ}
    (pres : held G S) (md : mode S eps) (budget : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card)
    {e x y} (he : Sum.inr e ∈ S)
    (ends : (x=G.first.get e ∧ y=G.second.get e) ∨ (x=G.second.get e ∧ y=G.first.get e))
    (low : 2*degree G (edges S) x+eps ≤ D+k)
    (pair : degree G (edges S) x + degree G (edges S) y ≤ D+k) : ∃ t, safe G L S t := by
  by_cases hx : Sum.inl x ∈ S
  · have one := md x hx
    have := vertex_neighbors G S pres hx
    exact ⟨.inl x,hx,by have := budget (.inl x) one; omega,held_vertex G S pres x⟩
  · have inc : incident G x e := ends.imp And.left And.left
    have cap : (verticesOn S (G.first.get e) (G.second.get e)).card ≤ eps := by
      by_cases pos : 0 < eps
      · exact (other_one S inc hx).trans pos
      · have empty : verticesOn S (G.first.get e) (G.second.get e) = ∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro z hz
          have a := (Finset.mem_inter.mp hz).1
          have b := (Finset.mem_inter.mp hz).2
          simp only [Finset.mem_insert,Finset.mem_singleton] at a
          rcases a with rfl|rfl <;> have := md _ b <;> omega
        simp [empty]
    have adj := edge_neighbors G S he
    have eq : degree G (edges S) x + degree G (edges S) y =
        degree G (edges S) (G.first.get e)+degree G (edges S) (G.second.get e) := by
      rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    exact ⟨.inr e,he,by have := budget (.inr e) trivial; omega,held_edge G S pres inc hx⟩

theorem low_vertex {G : Multi n m} {L : Item n m → List C} {S : Active n m} {eps D k : ℕ}
    (pres : held G S) (md : mode S eps) (budget : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card)
    (maxD : BKWShannon.maxDegree G ≤ D) {x} (pos : 0 < degree G (edges S) x)
    (small : degree G (edges S) x ≤ k) (lo : 2*degree G (edges S) x+eps ≤ D+k) : ∃ t, safe G L S t := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp pos
  obtain ⟨row,inc⟩ := (mem_rows ..).mp he
  rcases inc with rfl|rfl
  · apply light pres md budget row (Or.inl ⟨rfl,rfl⟩) lo
    exact (Nat.add_le_add small ((degree_le G _ _).trans maxD)).trans_eq (Nat.add_comm ..)
  · apply light pres md budget row (Or.inr ⟨rfl,rfl⟩) lo
    exact (Nat.add_le_add small ((degree_le G _ _).trans maxD)).trans_eq (Nat.add_comm ..)

theorem isolated {G : Multi n m} {L : Item n m → List C} {S : Active n m} (pres : held G S)
    (pos : ∀ t ∈ S, 0 < (L t).toFinset.card) (empty : edges S = ∅) (ne : S.Nonempty) : ∃ t, safe G L S t := by
  obtain ⟨t,mem⟩ := ne
  cases t with
  | inl v =>
    have h := vertex_neighbors G S pres mem
    simp [empty,degree,incidentRows] at h
    exact ⟨.inl v,mem,by rw [h]; exact pos _ mem,held_vertex G S pres _⟩
  | inr e =>
    have : e ∈ edges S := by simpa [edges] using mem
    simp [empty] at this

theorem degenerate_step {G : Multi n m} {L : Item n m → List C} {S : Active n m} {eps D k : ℕ}
    (pres : held G S) (md : mode S eps) (maxD : BKWShannon.maxDegree G ≤ D) (two : 2 ≤ D)
    (budget : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card) (deg : degenerate G k)
    (small : k+eps ≤ D ∨ D+eps ≤ k) (ne : S.Nonempty) : ∃ t, safe G L S t := by
  by_cases em : (edges S).Nonempty
  · obtain ⟨x,p,lo⟩ := deg _ em
    apply low_vertex pres md budget maxD p lo
    have := (degree_le G (edges S) x).trans maxD
    omega
  · apply isolated pres _ (Finset.not_nonempty_iff_eq_empty.mp em) ne
    intro t ht
    have elig : eligible eps t := by
      cases t with
      | inl x => exact md x ht
      | inr _ => trivial
    have := budget t elig
    omega

def greedy (G : Multi n m) (L : Item n m → List C) : ℕ → Active n m → Table n m C
  | 0,_ => table fun _ => none
  | j+1,S => match first G L S with
    | none => table fun _ => none
    | some t => fill G L (S.erase t) t (greedy G L j (S.erase t))

theorem greedy_correct (G : Multi n m) (L : Item n m → List C) {eps D k} (maxD : BKWShannon.maxDegree G ≤ D)
    (two : 2 ≤ D) (budget : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card) (deg : degenerate G k)
    (small : k+eps ≤ D ∨ D+eps ≤ k) (j : ℕ) (S : Active n m) (md : mode S eps) (pres : held G S)
    (fuel : S.card ≤ j) : valid G L S (greedy G L j S) := by
  induction j generalizing S with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [this,valid]
  | succ j ih =>
    cases h : first G L S with
    | none =>
      have em : S = ∅ := by
        by_contra he
        obtain ⟨t,ht⟩ := degenerate_step pres md maxD two budget deg small (Finset.nonempty_iff_ne_empty.mpr he)
        exact absent h _ ht
      simp [em,valid]
    | some t =>
      obtain ⟨mem,slack,keep⟩ := found h
      have sub := ih (S.erase t) (fun x hx => md x (Finset.mem_of_mem_erase hx)) keep (by have := Finset.card_erase_add_one mem; omega)
      have bound := (Finset.card_le_card (Finset.filter_subset_filter (conflict G t) (Finset.erase_subset t S))).trans_lt slack
      have ext := extend G L (S.erase t) t _ sub (Finset.not_mem_erase t S) bound
      rw [Finset.insert_erase mem] at ext
      simpa only [greedy,h] using ext

end MathPapers.Combinatorics.BKWSevenPeel
