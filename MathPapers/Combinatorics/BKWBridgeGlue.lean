import MathPapers.Combinatorics.BKWInducedTotal
import Mathlib.Logic.Equiv.Basic

/-! Synchronising ordinary palettes across a cut of size zero or one. -/
namespace MathPapers.Combinatorics.BKWBridgeGlue
open BKWCut BKWRegularize BKWSixRemainder BKWInducedTotal
variable {n m k : ℕ}

def shore (s : Fin n → Bool) (b : Bool) (v : Fin n) := decide (s v = b)

def sameSide (G : Multi n m) (s : Fin n → Bool) (e) := s (G.first.get e) = s (G.second.get e)

instance (G : Multi n m) (s : Fin n → Bool) (e) : Decidable (sameSide G s e) := inferInstanceAs (Decidable (_ = _))

theorem local_mem (G : Multi n m) (s : Fin n → Bool) {e z} (same : sameSide G s e) (inc : incident G z e) :
    (delete G (shore s (s z))).get e = false := by
  apply (inside ..).mpr
  unfold sameSide at same
  rcases inc with rfl | rfl <;> simp [shore,same]

theorem free_at (G : Multi n m) (w : Colors n m k) (v) (room : (star G v).card+1 < k) :
    ∃ c, c ≠ w.1.get v ∧ ∀ e, incident G v e → c ≠ w.2.get e := by
  let used := insert (w.1.get v) ((star G v).image w.2.get)
  have size := (Finset.card_insert_le (w.1.get v) _).trans (Nat.add_le_add_right (Finset.card_image_le (s := star G v) (f := w.2.get)) 1)
  have lt : used.card < (Finset.univ : Finset (Fin k)).card := by simpa only [Finset.card_univ,Fintype.card_fin] using size.trans_lt room
  obtain ⟨c,hc⟩ := Finset.sdiff_nonempty_of_card_lt_card lt
  have ht := (Finset.mem_sdiff.mp hc).2
  exact ⟨c,fun a => ht (a ▸ Finset.mem_insert_self ..),fun e inc eq => ht (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc⟩,eq.symm⟩))⟩

theorem sync {c d u v : Fin k} (three : 3 ≤ k) (_a : c ≠ u) (b : d ≠ v) :
    ∃ π : Equiv.Perm (Fin k), π d = c ∧ π v ≠ u := by
  let first := Equiv.swap d c
  have dc : first d = c := Equiv.swap_apply_left ..
  have vc : first v ≠ c := fun eq => b (first.injective (dc.trans eq.symm))
  let used : Finset (Fin k) := {u,c}
  have lt : used.card < (Finset.univ : Finset (Fin k)).card := by
    have le : used.card ≤ 2 := Finset.card_le_two; simp; omega
  obtain ⟨z,hz⟩ := Finset.sdiff_nonempty_of_card_lt_card lt
  have away : z ≠ u ∧ z ≠ c := by simpa [used] using (Finset.mem_sdiff.mp hz).2
  let second := Equiv.swap (first v) z
  exact ⟨first.trans second,(show second (first d) = c by rw [dc]; exact Equiv.swap_apply_of_ne_of_ne vc.symm away.2.symm),
    fun eq => away.1 ((Equiv.swap_apply_left (first v) z).symm.trans eq)⟩

def rename (w : Colors n m k) (π : Equiv.Perm (Fin k)) : Colors n m k :=
  (Vector.ofFn (π ∘ w.1.get),Vector.ofFn (π ∘ w.2.get))

theorem rename_correct (G : Multi n m) (s : Fin n → Bool) {w : Colors n m k} (ok : locally G s w) (π : Equiv.Perm (Fin k)) :
    locally G s (rename w π) := by
  simpa only [locally,rename,row_get,Function.comp_apply,ne_eq,π.injective.eq_iff] using ok

def paste (G : Multi n m) (s : Fin n → Bool) (w : Bool → Colors n m k) (c : Fin k) : Colors n m k :=
  (Vector.ofFn (fun x => (w (s x)).1.get x),Vector.ofFn (fun e => if sameSide G s e then (w (s (G.first.get e))).2.get e else c))

theorem paste_correct (G : Multi n m) (s : Fin n → Bool) (w : Bool → Colors n m k)
    (ok : ∀ b, locally G (shore s b) (w b)) (a : Bool → Fin n) (c : Fin k)
    (free : ∀ b, c ≠ (w b).1.get (a b) ∧ ∀ e, incident G (a b) e → c ≠ (w b).2.get e)
    (different : (w false).1.get (a false) ≠ (w true).1.get (a true))
    (cross : ∀ e, ¬sameSide G s e → ∀ x, incident G x e → x = a (s x))
    (unique : ∀ e f, ¬sameSide G s e → ¬sameSide G s f → e = f) : ordinary G (paste G s w c) := by
  let v := (paste G s w c).1
  let p := (paste G s w c).2
  have vert (x) : v.get x = (w (s x)).1.get x := row_get ..
  have internal {e z} (h : sameSide G s e) (i : incident G z e) : p.get e = (w (s z)).2.get e := by
    have left : s (G.first.get e) = s z := i.elim (fun a => congrArg s a.symm) (fun a => h.trans (congrArg s a.symm))
    simp [p,paste,row_get,h,left]
  have across {e} (h : ¬sameSide G s e) : p.get e = c := by simp [p,paste,row_get,h]
  have atV {e z} (i : incident G z e) : p.get e ≠ v.get z := by
    rw [vert]
    by_cases h : sameSide G s e
    · rw [internal h i]
      have hp := (ok (s z)).2.2 e (local_mem G s h i)
      rcases i with rfl | rfl
      · exact hp.1
      · exact hp.2
    · rw [across h]
      exact fun eq => (free (s z)).1 (eq.trans (congrArg (w (s z)).1.get (cross e h z i)))
  have boundary {e f z} (ci : incident G z e) (fi : incident G z f) (ce : ¬sameSide G s e) (sf : sameSide G s f) :
      p.get e ≠ p.get f := by
    rw [across ce,internal sf fi]
    exact (free (s z)).2 f (cross e ce z ci ▸ fi)
  refine ⟨fun e => ?_,fun e f adj eq => ?_,fun e => ⟨atV (Or.inl rfl),atV (Or.inr rfl)⟩⟩
  · let x := G.first.get e
    let y := G.second.get e
    change v.get x ≠ v.get y
    rw [vert,vert]
    by_cases h : sameSide G s e
    · have hp := (ok (s x)).1 e (local_mem G s h (Or.inl rfl))
      change s x = s y at h
      simpa only [← h] using hp
    · have ex := cross e h x (Or.inl rfl)
      have ey := cross e h y (Or.inr rfl)
      change s x ≠ s y at h
      have diff (b d : Bool) (bd : b ≠ d) : (w b).1.get (a b) ≠ (w d).1.get (a d) := by
        cases b <;> cases d <;> first | exact different | exact different.symm | exact (bd rfl).elim
      exact fun eq => diff _ _ h ((congrArg (w (s x)).1.get ex).symm.trans (eq.trans (congrArg (w (s y)).1.get ey)))
  · obtain ⟨z,ze,zf⟩ : ∃ z, incident G z e ∧ incident G z f := adj.elim (fun h => ⟨_,Or.inl rfl,h⟩) (fun h => ⟨_,Or.inr rfl,h⟩)
    change p.get e = p.get f at eq
    by_cases he : sameSide G s e <;> by_cases hf : sameSide G s f
    · rw [internal he ze,internal hf zf] at eq
      exact (ok (s z)).2.1 e f (local_mem G s he ze) (local_mem G s hf zf) adj eq
    · exact False.elim (boundary zf ze hf he eq.symm)
    · exact False.elim (boundary ze zf he hf eq)
    · exact unique e f he hf

theorem glue (G : Multi n m) (s : Fin n → Bool) (w : Bool → Colors n m k)
    (ok : ∀ b, locally G (shore s b) (w b)) (three : 3 ≤ k) (room : ∀ x, (star G x).card+1 < k)
    (a : Bool → Fin n) (cross : ∀ e, ¬sameSide G s e → ∀ x, incident G x e → x = a (s x))
    (unique : ∀ e f, ¬sameSide G s e → ¬sameSide G s f → e = f) : ∃ z : Colors n m k, ordinary G z := by
  obtain ⟨c,cu,ce⟩ := free_at G (w false) (a false) (room _)
  obtain ⟨d,dv,de⟩ := free_at G (w true) (a true) (room _)
  obtain ⟨π,dc,vu⟩ := sync three cu dv
  let W : Bool → Colors n m k := fun b => if b then rename (w true) π else w false
  have good (b) : locally G (shore s b) (W b) := by cases b; exact ok false; exact rename_correct G _ (ok true) π
  refine ⟨_,paste_correct G s W good a c ?_ ?_ cross unique⟩
  · intro b; cases b
    · exact ⟨cu,ce⟩
    · simp only [W,if_true,rename,row_get,Function.comp_apply,← dc,ne_eq,π.injective.eq_iff]
      exact ⟨dv,de⟩
  · simpa only [W,if_true,if_false,rename,row_get,Function.comp_apply] using vu.symm

end MathPapers.Combinatorics.BKWBridgeGlue
