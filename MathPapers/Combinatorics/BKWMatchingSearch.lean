import MathPapers.Combinatorics.BKWMatchingInterface
import MathPapers.Combinatorics.BKWTuttePorts

/-! Delete a row exactly when a perfect matching still exists. The surviving
rows are an actual matching; each input row costs one feasibility query. -/
namespace MathPapers.Combinatorics.BKWMatchingSearch
open BKWMatchingInterface
variable {n : ℕ}

def prune (d : Decision) : List (Pair n) → List (Pair n) → List (Pair n)
  | [], keep => keep
  | e::es, keep =>
    let drop := keep.filter (· != e)
    prune d es (if d n drop then drop else keep)

theorem prune_correct (d : Decision) (ok : correct d) (todo keep : List (Pair n)) (pos : feasible keep) :
    feasible (prune d todo keep) ∧ (∀ e ∈ prune d todo keep, e ∈ keep) ∧
    ∀ P : Finset (Pair n), matching P → (∀ e ∈ P, e ∈ prune d todo keep) →
      ∀ e ∈ todo, e ∈ prune d todo keep → e ∈ P := by
  induction todo generalizing keep with
  | nil => exact ⟨pos,fun _ h => h,by simp⟩
  | cons e es ih =>
    let drop := keep.filter (· != e)
    by_cases q : d n drop = true
    · have h := ih drop ((ok n drop).mp q)
      simp only [prune,show keep.filter (· != e) = drop from rfl,if_pos q]
      refine ⟨h.1,fun f hf => (List.mem_filter.mp (h.2.1 f hf)).1,?_⟩
      intro P pr sub f hf mem
      rcases List.mem_cons.mp hf with rfl | tail
      · have contrary := (List.mem_filter.mp (h.2.1 _ mem)).2
        change (f != f) = true at contrary
        simp at contrary
      · exact h.2.2 P pr sub f tail mem
    · have h := ih keep pos
      simp only [prune,show keep.filter (· != e) = drop from rfl,if_neg q]
      refine ⟨h.1,h.2.1,?_⟩
      intro P pr sub f hf mem
      rcases List.mem_cons.mp hf with rfl | tail
      · apply Classical.byContradiction
        intro absent
        apply q ((ok n drop).mpr ⟨P,pr,?_⟩)
        intro g hg
        have ne : g ≠ f := fun eq => absent (eq ▸ hg)
        exact List.mem_filter.mpr ⟨h.2.1 _ (sub _ hg),by simpa using ne⟩
      · exact h.2.2 P pr sub f tail mem

theorem solve_correct (d : Decision) (ok : correct d) (rows : List (Pair n)) (pos : feasible rows) :
    matching (prune d rows rows).toFinset ∧ ∀ e ∈ prune d rows rows, e ∈ rows := by
  obtain ⟨⟨P,pr,sp⟩,sub,minimal⟩ := prune_correct d ok rows rows pos
  have eq : (prune d rows rows).toFinset = P := by
    ext e
    simp only [List.mem_toFinset]
    exact ⟨fun h => minimal P pr sp e (sub e h) h,sp e⟩
  exact ⟨eq ▸ pr,sub⟩

def partner (rows : List (Pair n)) (v : Fin n) :=
  match rows.find? (fun p => decide (p.val.1 = v ∨ p.val.2 = v)) with
  | none => v
  | some e => if e.val.1 = v then e.val.2 else e.val.1

theorem partner_end (rows : List (Pair n)) (pr : matching rows.toFinset) {e : Pair n} (em : e ∈ rows) :
    partner rows e.val.1 = e.val.2 ∧ partner rows e.val.2 = e.val.1 := by
  have find (v : Fin n) (hv : covers e v) :
      rows.find? (fun p => decide (p.val.1 = v ∨ p.val.2 = v)) = some e := by
    have mem : e ∈ rows.toFinset := List.mem_toFinset.mpr em
    cases eq : rows.find? (fun p => decide (p.val.1 = v ∨ p.val.2 = v)) with
    | none =>
      have no := List.find?_eq_none.mp eq e em
      exact (no (decide_eq_true (show e.val.1 = v ∨ e.val.2 = v from hv))).elim
    | some f =>
      have fm := List.mem_of_find?_eq_some eq
      have fyes := List.find?_some eq
      have inc : f.val.1 = v ∨ f.val.2 = v := of_decide_eq_true fyes
      exact congrArg some ((pr v).unique ⟨List.mem_toFinset.mpr fm,inc⟩ ⟨mem,hv⟩)
  simp only [partner,find _ (Or.inl rfl),find _ (Or.inr rfl),if_true,if_neg (ne_of_lt e.property),and_self]

theorem partner_correct (rows : List (Pair n)) (pr : matching rows.toFinset) (v) :
    (∃ e ∈ rows, (v = e.val.1 ∧ partner rows v = e.val.2) ∨ (v = e.val.2 ∧ partner rows v = e.val.1)) ∧
      partner rows (partner rows v) = v := by
  obtain ⟨e,⟨em,inc⟩,_⟩ := pr v
  have mem := List.mem_toFinset.mp em
  obtain ⟨a,b⟩ := partner_end rows pr mem
  rcases inc with rfl | rfl
  · exact ⟨⟨e,mem,Or.inl ⟨rfl,a⟩⟩,by rw [a,b]⟩
  · exact ⟨⟨e,mem,Or.inr ⟨rfl,b⟩⟩,by rw [b,a]⟩

end MathPapers.Combinatorics.BKWMatchingSearch
