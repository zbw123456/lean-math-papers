import MathPapers.Combinatorics.BKWSixEvenColor

/-! Compact induced multigraphs and extension of their colour tables back
to the original indices for composition along cuts. -/
namespace MathPapers.Combinatorics.BKWInducedTotal
open BKWCut BKWRegularize BKWSixRemainder
variable {n m k : ℕ}

def vertices (s : Fin n → Bool) := (List.finRange n).filter s

theorem member (s : Fin n → Bool) (x) : x ∈ vertices s ↔ s x = true := by simp [vertices]

def original (s : Fin n → Bool) (x : Fin (vertices s).length) := (vertices s).get x

def code (s : Fin n → Bool) (x) (hx : s x = true) : Fin (vertices s).length :=
  ⟨(vertices s).idxOf x,List.idxOf_lt_length ((member s x).mpr hx)⟩

theorem original_code (s : Fin n → Bool) (x) (hx : s x = true) : original s (code s x hx) = x := List.idxOf_get _

def delete (G : Multi n m) (s : Fin n → Bool) :=
  Vector.ofFn fun e => !(s (G.first.get e) && s (G.second.get e))

theorem inside (G : Multi n m) (s : Fin n → Bool) (e) : (delete G s).get e = false ↔
    s (G.first.get e) = true ∧ s (G.second.get e) = true := by simp [delete,row_get]

def induced (G : Multi n m) (s : Fin n → Bool) : Multi (vertices s).length (ids (delete G s)).length :=
  let F := delete G s
  let ends := fun i => (inside G s (row F i)).mp (is_remaining F i)
  ⟨Vector.ofFn (fun e => code s (G.first.get (row F e)) (ends e).1),
   Vector.ofFn (fun e => code s (G.second.get (row F e)) (ends e).2),by
    intro e eq
    have same := congrArg (original s) eq
    simp only [row_get,original_code] at same
    exact G.distinct _ same⟩

theorem ends (G : Multi n m) (s : Fin n → Bool) (e) :
    original s ((induced G s).first.get e) = G.first.get (row (delete G s) e) ∧
    original s ((induced G s).second.get e) = G.second.get (row (delete G s) e) := by
  simp [induced,row_get,original_code]

theorem degree_le (G : Multi n m) (s : Fin n → Bool) (x) :
    (star (induced G s) x).card ≤ (star G (original s x)).card := by
  apply Finset.card_le_card_of_injOn (row (delete G s)) _ (row_inj _).injOn
  intro i hi
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases (Finset.mem_filter.mp hi).2 with a | b
  · exact Or.inl ((congrArg (original s) a).trans (ends G s i).1)
  · exact Or.inr ((congrArg (original s) b).trans (ends G s i).2)

theorem fewer (s : Fin n → Bool) {x} (hx : s x = false) : (vertices s).length < n := by
  have eq : (vertices s).toFinset = Finset.univ.filter fun z => s z = true := by ext; simp [member]
  have lt : (vertices s).toFinset ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _,fun h => by have mem : x ∈ (vertices s).toFinset := h ▸ Finset.mem_univ x; simp [eq,hx] at mem⟩
  simpa only [Finset.card_univ,Fintype.card_fin,List.toFinset_card_of_nodup (show (vertices s).Nodup from (List.nodup_finRange n).filter _)] using Finset.card_lt_card lt

abbrev Colors (n m k : ℕ) := Vector (Fin k) n × Vector (Fin k) m

def locally (G : Multi n m) (s : Fin n → Bool) (w : Colors n m k) :=
  (∀ e, (delete G s).get e = false → w.1.get (G.first.get e) ≠ w.1.get (G.second.get e)) ∧
  (∀ e f, (delete G s).get e = false → (delete G s).get f = false →
    touch G e f → w.2.get e = w.2.get f → e = f) ∧
  (∀ e, (delete G s).get e = false → w.2.get e ≠ w.1.get (G.first.get e) ∧ w.2.get e ≠ w.1.get (G.second.get e))

def liftRows (G : Multi n m) (s : Fin n → Bool) (base : Fin k)
    (w : Colors (vertices s).length (ids (delete G s)).length k) : Colors n m k :=
  (Vector.ofFn (fun x => if h : s x = true then w.1.get (code s x h) else base),
   Vector.ofFn (fun e => if h : (delete G s).get e = false then w.2.get (index _ e h) else base))

theorem lift_correct (G : Multi n m) (s : Fin n → Bool) (base : Fin k) {w} (pr : ordinary (induced G s) w) :
    locally G s (liftRows G s base w) := by
  let F := delete G s
  let z := liftRows G s base w
  have get (e) (h : F.get e = false) : z.2.get e = w.2.get (index F e h) := by simp [z,liftRows,F,row_get,h]
  have vf (e) (h : F.get e = false) : z.1.get (G.first.get e) = w.1.get ((induced G s).first.get (index F e h)) := by
    have a := ((inside G s e).mp h).1
    simp [z,liftRows,induced,row_get,F,a,row_index]
  have vs (e) (h : F.get e = false) : z.1.get (G.second.get e) = w.1.get ((induced G s).second.get (index F e h)) := by
    have a := ((inside G s e).mp h).2
    simp [z,liftRows,induced,row_get,F,a,row_index]
  have coord (a b : Fin (vertices s).length) (eq : original s a = original s b) : a = b :=
    ((List.nodup_finRange n).filter s).get_inj_iff.mp eq
  have ad {e f} (he : F.get e = false) (hf : F.get f = false) (linked : touch G e f) :
      touch (induced G s) (index F e he) (index F f hf) := by
    have a := ends G s (index F e he)
    have b := ends G s (index F f hf)
    simp only [F,row_index] at a b
    unfold touch incident at *
    rcases linked with (h | h) | (h | h)
    · exact Or.inl (Or.inl (coord _ _ (a.1.trans (h.trans b.1.symm))))
    · exact Or.inl (Or.inr (coord _ _ (a.1.trans (h.trans b.2.symm))))
    · exact Or.inr (Or.inl (coord _ _ (a.2.trans (h.trans b.1.symm))))
    · exact Or.inr (Or.inr (coord _ _ (a.2.trans (h.trans b.2.symm))))
  refine ⟨fun e h => ?_,fun e f he hf adj same => ?_,fun e h => ?_⟩
  · change z.1.get _ ≠ z.1.get _; rw [vf e h,vs e h]; exact pr.1 _
  · change z.2.get e = z.2.get f at same
    rw [get e he,get f hf] at same
    simpa only [row_index] using congrArg (row F) (pr.2.1 _ _ (ad he hf adj) same)
  · change z.2.get _ ≠ z.1.get _ ∧ z.2.get _ ≠ z.1.get _
    rw [get e h,vf e h,vs e h]; exact pr.2.2 _

end MathPapers.Combinatorics.BKWInducedTotal
