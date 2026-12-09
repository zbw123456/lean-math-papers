import MathPapers.Combinatorics.BKWTotalTime

/-! A partially present total graph. Parallel edges have individual row indices.
Singleton extension and bipartite batch extension use the same list invariant. -/
namespace MathPapers.Combinatorics.BKWSevenPaint
open BKWCut BKWVariableLists BKWVertexGraph
variable {n m : ℕ} {C : Type*} [DecidableEq C]

abbrev Item (n m : ℕ) := Fin n ⊕ Fin m
abbrev Active (n m : ℕ) := Finset (Item n m)
abbrev Table (n m : ℕ) (C : Type*) := Vector (Option C) n × Vector (Option C) m

def entry (w : Table n m C) : Item n m → Option C := Sum.elim w.1.get w.2.get

def table (f : Item n m → Option C) : Table n m C :=
  (Vector.ofFn (fun x => f (.inl x)),Vector.ofFn (fun e => f (.inr e)))

omit [DecidableEq C] in
theorem lookup (f : Item n m → Option C) (t) : entry (table f) t = f t := by
  cases t <;> simp [entry,table,Vector.get]

def lists (V : Input n C) (E : Input m C) : Item n m → List C := Sum.elim V.get E.get

def conflict (G : Multi n m) : Item n m → Item n m → Prop
  | .inl x,.inl y => linked G x y
  | .inl x,.inr e | .inr e,.inl x => incident G x e
  | .inr e,.inr f => e ≠ f ∧ touch G e f

instance (G : Multi n m) (x y : Item n m) : Decidable (conflict G x y) := by
  cases x <;> cases y <;> unfold conflict <;> infer_instance

theorem flip_conflict (G : Multi n m) {x y : Item n m} (h : conflict G x y) : conflict G y x := by
  cases x <;> cases y
  · exact swap G h
  · exact h
  · exact h
  · exact ⟨h.1.symm,touch_symm G h.2⟩

theorem no_self (G : Multi n m) (x : Item n m) : ¬ conflict G x x := by
  cases x with
  | inl v =>
    rintro ⟨e,⟨a,b⟩|⟨a,b⟩⟩ <;> exact G.distinct e (a.trans b.symm)
  | inr e => exact fun h => h.1 rfl

def valid (G : Multi n m) (L : Item n m → List C) (S : Active n m) (w : Table n m C) :=
  (∀ x ∈ S, ∃ c ∈ L x, entry w x = some c) ∧
  ∀ x ∈ S, ∀ y ∈ S, conflict G x y → entry w x ≠ entry w y

def neighbors (G : Multi n m) (S : Active n m) (x : Item n m) := S.filter (conflict G x)

def seen (G : Multi n m) (S : Active n m) (w : Table n m C) (x) :=
  (neighbors G S x).biUnion fun y => (entry w y).toFinset

theorem seen_le (G : Multi n m) (S : Active n m) (w : Table n m C) (x) :
    (seen G S w x).card ≤ (neighbors G S x).card := by
  apply Finset.card_biUnion_le.trans
  calc _ ≤ ∑ _y ∈ neighbors G S x, 1 := Finset.sum_le_sum fun y _ => by cases entry w y <;> simp
       _ = _ := by simp

def free (G : Multi n m) (L : Item n m → List C) (S : Active n m) (w : Table n m C) (x) :=
  (L x).filter fun c => decide (c ∉ seen G S w x)

theorem free_set (G : Multi n m) (L : Item n m → List C) (S : Active n m) (w : Table n m C) (x) :
    (free G L S w x).toFinset = (L x).toFinset \ seen G S w x := by
  ext; simp [free]

theorem free_card (G : Multi n m) (L : Item n m → List C) (S : Active n m) (w : Table n m C) (x) :
    (L x).toFinset.card ≤ (free G L S w x).toFinset.card + (neighbors G S x).card :=
  (free_set G L S w x ▸ Finset.card_le_card_sdiff_add_card (s := (L x).toFinset) (t := seen G S w x)).trans
    (Nat.add_le_add_left (seen_le G S w x) _)

def fill (G : Multi n m) (L : Item n m → List C) (S : Active n m) (x : Item n m) (w : Table n m C) :=
  table fun y => if y=x then (free G L S w x).head? else entry w y

theorem extend (G : Multi n m) (L : Item n m → List C) (S : Active n m) (x : Item n m) (w : Table n m C)
    (ok : valid G L S w) (fresh : x ∉ S) (slack : (neighbors G S x).card < (L x).toFinset.card) :
    valid G L (insert x S) (fill G L S x w) := by
  have pos := free_card G L S w x
  cases h : free G L S w x with
  | nil => simp [h] at pos; omega
  | cons c cs =>
    have mem : c ∈ free G L S w x := by simp [h]
    obtain ⟨hc,hn⟩ := List.mem_filter.mp mem
    have old {y} (hy : y ∈ S) : entry (fill G L S x w) y = entry w y := by
      simp [fill,lookup,show y ≠ x from fun eq => fresh (eq ▸ hy)]
    have newval : entry (fill G L S x w) x = some c := by simp [fill,lookup,h]
    have mixed {y} (hy : y ∈ S) (rel : conflict G x y) : entry (fill G L S x w) x ≠ entry (fill G L S x w) y := by
      rw [newval,old hy]
      intro eq
      exact (of_decide_eq_true hn) (Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,rel⟩,by simp [←eq]⟩)
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact ⟨c,hc,newval⟩
      · rw [old hy]; exact ok.1 _ hy
    · intro y hy z hz rel
      by_cases ye : y=x
      · subst y
        by_cases ze : z=x
        · subst z; exact (no_self G _ rel).elim
        · exact mixed ((Finset.mem_insert.mp hz).resolve_left ze) rel
      · have ys := (Finset.mem_insert.mp hy).resolve_left ye
        by_cases ze : z=x
        · subst z; exact (mixed ys (flip_conflict G rel)).symm
        · have zs := (Finset.mem_insert.mp hz).resolve_left ze
          rw [old ys,old zs]; exact ok.2 _ ys _ zs rel

end MathPapers.Combinatorics.BKWSevenPaint
