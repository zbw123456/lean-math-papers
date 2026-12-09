import MathPapers.Combinatorics.BKWSevenState

/-! Colour the alternating edge rows by BKW Theorem 3 and paste them back.
Inactive rows receive private endpoints and keep their original lists. -/
namespace MathPapers.Combinatorics.BKWSevenBatch
open BKWCut BKWVariableLists BKWSevenPaint BKWSevenState BKWBipartitePart BKWReference
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def tags (B : Finset (Fin m)) : Active n m := B.image Sum.inr

theorem mem_tags (B : Finset (Fin m)) (e : Fin m) : (Sum.inr e : Item n m) ∈ tags B ↔ e ∈ B := by simp [tags]

def mark (B : Finset (Fin m)) := Vector.ofFn fun e => decide (e ∈ B)

theorem marked (B : Finset (Fin m)) (e) : (mark B).get e = true ↔ e ∈ B := by simp [mark,Vector.get]

def reduced (G : Multi n m) (L : Item n m → List C) (S : Active n m) (B : Finset (Fin m)) (w : Table n m C) : Input m C :=
  Vector.ofFn fun e => if e ∈ B then free G L (S \ tags B) w (.inr e) else L (.inr e)

theorem get_reduced (G : Multi n m) (L : Item n m → List C) (S : Active n m) (B : Finset (Fin m)) (w : Table n m C) (e) :
    (reduced G L S B w).get e = if e ∈ B then free G L (S \ tags B) w (.inr e) else L (.inr e) := by
  simp [reduced,Vector.get]

def batch (G : Multi n m) (L : Item n m → List C) (S : Active n m) (B : Finset (Fin m))
    (s : Vector Bool n) (w : Table n m C) : Table n m C :=
  match BKWTheoremThree.solve (bipartite G (mark B) s) (reduced G L S B w) with
  | none => w
  | some c => (w.1,Vector.ofFn fun e => if e ∈ B then some (c.get e) else w.2.get e)

def enough (G : Multi n m) (L : Item n m → List C) (S : Active n m) (B : Finset (Fin m)) :=
  ∀ e ∈ B, max (degree G B (G.first.get e)) (degree G B (G.second.get e)) +
    (neighbors G (S \ tags B) (.inr e)).card ≤ (L (.inr e)).toFinset.card

theorem part_eq (G : Multi n m) (B : Finset (Fin m)) (x) : part G (mark B) true x = incidentRows G B x := by
  ext; simp [part,mark,Vector.get,star,incidentRows,and_comm]

theorem batch_correct (G : Multi n m) (L : Item n m → List C) (S : Active n m) (B : Finset (Fin m))
    (s : Vector Bool n) (w : Table n m C) (ok : valid G L (S \ tags B) w)
    (sep : separated G (mark B) s) (room : enough G L S B) (nonempty : ∀ e, 0 < (L (.inr e)).toFinset.card) :
    valid G L S (batch G L S B s w) := by
  let G' := bipartite G (mark B) s
  let K := reduced G L S B w
  have demand (e : Fin m) : max (fibre G'.left Finset.univ e).card (fibre G'.right Finset.univ e).card ≤ (K.get e).toFinset.card := by
    change _ ≤ ((reduced G L S B w).get e).toFinset.card
    rw [get_reduced]
    by_cases eb : e ∈ B
    · rw [if_pos eb]
      have fl (b) := Finset.card_le_card (fibre_part G (mark B) s b e ((marked ..).mpr eb))
      have le (b) : (fibre (side G (mark B) s b) Finset.univ e).card ≤
          max (degree G B (G.first.get e)) (degree G B (G.second.get e)) := by
        have h := fl b
        rw [part_eq] at h
        unfold port at h
        split at h
        · exact h.trans (le_max_left ..)
        · exact h.trans (le_max_right ..)
      have a := free_card G L (S \ tags B) w (.inr e)
      have b := room e eb
      exact (max_le (le false) (le true)).trans (by omega)
    · rw [if_neg eb]
      have flag : (mark B).get e = false := by simp [mark,Vector.get,eb]
      exact (max_le (fibre_private G (mark B) s false e flag) (fibre_private G (mark B) s true e flag)).trans (nonempty e)
  obtain ⟨c,out,cc,pr⟩ := BKWTheoremThree.theorem_3 G' K demand
  let z : Table n m C := (w.1,Vector.ofFn fun e => if e ∈ B then some (c.get e) else w.2.get e)
  change valid G L S (match BKWTheoremThree.solve G' K with | none => w | some c => _)
  rw [out]
  change valid G L S z
  have old {x : Item n m} (hn : x ∉ tags B) : entry z x = entry w x := by
    cases x with
    | inl v => rfl
    | inr e => simp [entry,z,Vector.get,mt (mem_tags B e).mpr hn]
  have newval {e} (eb : e ∈ B) : entry z (.inr e) = some (c.get e) := by simp [entry,z,Vector.get,eb]
  have good {e} (eb : e ∈ B) : c.get e ∈ L (.inr e) ∧ c.get e ∉ seen G (S \ tags B) w (.inr e) := by
    have mem := cc e
    simpa [K,get_reduced,eb,free] using mem
  have mixed {e y} (eb : e ∈ B) (hy : y ∈ S \ tags B) (rel : conflict G (.inr e) y) : entry z (.inr e) ≠ entry z y := by
    rw [newval eb,old (Finset.mem_sdiff.mp hy).2]
    intro eq
    exact (good eb).2 (Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,rel⟩,by simp [←eq]⟩)
  constructor
  · intro x xs
    by_cases xb : x ∈ tags B
    · obtain ⟨e,eb,rfl⟩ := Finset.mem_image.mp xb
      exact ⟨_,(good eb).1,newval eb⟩
    · rw [old xb]; exact ok.1 _ (Finset.mem_sdiff.mpr ⟨xs,xb⟩)
  · intro x xs y ys rel
    by_cases xb : x ∈ tags B
    · obtain ⟨e,eb,rfl⟩ := Finset.mem_image.mp xb
      by_cases yb : y ∈ tags B
      · obtain ⟨f,fb,rfl⟩ := Finset.mem_image.mp yb
        rw [newval eb,newval fb]
        exact fun eq => rel.1 (pr e (Finset.mem_univ _) f (Finset.mem_univ _)
          (bip_adj G (mark B) s sep ((marked ..).mpr eb) ((marked ..).mpr fb) rel.2) (Option.some.inj eq))
      · exact mixed eb (Finset.mem_sdiff.mpr ⟨ys,yb⟩) rel
    · have h := Finset.mem_sdiff.mpr ⟨xs,xb⟩
      by_cases yb : y ∈ tags B
      · obtain ⟨f,fb,rfl⟩ := Finset.mem_image.mp yb
        exact (mixed fb h (flip_conflict G rel)).symm
      · rw [old xb,old yb]; exact ok.2 x h y (Finset.mem_sdiff.mpr ⟨ys,yb⟩) rel

end MathPapers.Combinatorics.BKWSevenBatch
