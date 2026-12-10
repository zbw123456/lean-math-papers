import MathPapers.Combinatorics.BKWSevenPaint
import Mathlib.Data.Fintype.Sum

/-! Greedy order on total-colouring objects induced by a forest vertex order.
The parallel edges from parent to child run before the child, in row order. -/
namespace MathPapers.Combinatorics.BKWForestOrder

open Finset BKWCut BKWVertexGraph BKWSevenPaint
variable {n m : ℕ} (G : Multi n m) (rank : Fin n → ℕ)

def level : Item n m → ℕ
  | .inl x => rank x
  | .inr e => max (rank (G.first.get e)) (rank (G.second.get e))

def offset : Item n m → ℕ
  | .inl _ => m
  | .inr e => e.val

def key (i : Item n m) := level G rank i * (m+1) + offset i

def earlier (i : Item n m) := univ.filter (fun j => key G rank j < key G rank i)

theorem offset_le (i : Item n m) : offset i ≤ m := by
  cases i with
  | inl x => rfl
  | inr e => exact e.isLt.le

theorem level_lt_key_lt {i j : Item n m} (lt : level G rank i < level G rank j) :
    key G rank i < key G rank j := by
  have off := offset_le i
  have mul := Nat.mul_le_mul_right (m+1) lt
  change (level G rank i + 1)*(m+1) ≤ _ at mul
  rw [Nat.add_mul,one_mul] at mul
  unfold key
  omega

theorem level_le {i j : Item n m} (le : key G rank i ≤ key G rank j) :
    level G rank i ≤ level G rank j := by
  by_contra! h
  exact (not_lt_of_ge le) (level_lt_key_lt G rank h)

theorem key_injective (inj : Function.Injective rank) : Function.Injective (key G rank) := by
  intro i j eq
  have lev := le_antisymm (level_le G rank eq.le) (level_le G rank eq.ge)
  have off : offset i = offset j := by unfold key at eq; rw [lev] at eq; exact Nat.add_left_cancel eq
  cases i with
  | inl x =>
    cases j with
    | inl y => exact congrArg Sum.inl (inj lev)
    | inr f => exact False.elim (f.isLt.ne off.symm)
  | inr e =>
    cases j with
    | inl y => exact False.elim (e.isLt.ne off)
    | inr f => exact congrArg Sum.inr (Fin.ext off)

theorem key_lt (bound : ∀ x, rank x ≤ n) (i : Item n m) : key G rank i < (n+1)*(m+1) := by
  have le : level G rank i ≤ n := by
    cases i with
    | inl x => exact bound x
    | inr e => exact max_le (bound _) (bound _)
  have mul := Nat.mul_le_mul_right (m+1) le
  have off := offset_le i
  rw [Nat.add_mul,one_mul]
  unfold key
  omega

def parentEnd (e : Fin m) :=
  if rank (G.first.get e) < rank (G.second.get e) then G.first.get e else G.second.get e

def childEnd (e : Fin m) :=
  if rank (G.first.get e) < rank (G.second.get e) then G.second.get e else G.first.get e

theorem order_ends (e : Fin m) :
    (parentEnd G rank e = G.first.get e ∧ childEnd G rank e = G.second.get e) ∨
    (parentEnd G rank e = G.second.get e ∧ childEnd G rank e = G.first.get e) := by
  unfold parentEnd childEnd
  split <;> simp

theorem edge_level (e : Fin m) : level G rank (.inr e) = rank (childEnd G rank e) := by
  change max (rank (G.first.get e)) (rank (G.second.get e)) = _
  unfold childEnd
  split
  · rename_i h; exact max_eq_right h.le
  · rename_i h; exact max_eq_left (le_of_not_gt h)

theorem parent_lt (inj : Function.Injective rank) (e : Fin m) :
    rank (parentEnd G rank e) < rank (childEnd G rank e) := by
  have ne := inj.ne (G.distinct e)
  unfold parentEnd childEnd
  split <;> omega

theorem linked_ends (e : Fin m) : linked G (parentEnd G rank e) (childEnd G rank e) := by
  rcases order_ends G rank e with ⟨p,c⟩ | ⟨p,c⟩ <;> rw [p,c]
  · exact ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨e,Or.inr ⟨rfl,rfl⟩⟩

theorem incident_iff (v : Fin n) (e : Fin m) :
    incident G v e ↔ v = parentEnd G rank e ∨ v = childEnd G rank e := by
  rcases order_ends G rank e with ⟨p,c⟩ | ⟨p,c⟩ <;> rw [p,c]
  · rfl
  · exact or_comm

theorem touch_iff (e f : Fin m) : touch G e f ↔
    incident G (parentEnd G rank e) f ∨ incident G (childEnd G rank e) f := by
  rcases order_ends G rank e with ⟨p,c⟩ | ⟨p,c⟩ <;> rw [p,c]
  · rfl
  · exact or_comm

def olderVertices (v : Fin n) := (nbr G univ v).filter (fun w => rank w < rank v)

def olderEdges (v : Fin n) := (star G v).filter (fun e => childEnd G rank e = v)

def budget : Item n m → ℕ
  | .inl v => if (olderVertices G rank v).Nonempty then (olderEdges G rank v).card+2 else 1
  | .inr e => (star G (parentEnd G rank e)).card+1

def UniqueOlder := ∀ x y z, linked G x y → linked G x z → rank y < rank x → rank z < rank x → y = z

theorem mem_older {v w : Fin n} :
    w ∈ olderVertices G rank v ↔ linked G v w ∧ rank w < rank v := by
  simp [olderVertices,nbr]

theorem parallel_at (inj : Function.Injective rank) (unique : UniqueOlder G rank)
    (v p : Fin n) (hp : p ∈ olderVertices G rank v) :
    olderEdges G rank v = (star G v).filter (fun e => incident G p e) := by
  ext e
  have pv := (mem_older G rank).mp hp
  simp only [olderEdges,mem_filter,and_congr_right_iff]
  intro hv
  obtain ⟨_,inc⟩ := mem_filter.mp hv
  have pv' := parent_lt G rank inj e
  have adj := linked_ends G rank e
  constructor
  · intro ce
    have ep : parentEnd G rank e = p := by
      apply unique v _ p
      · exact ce ▸ swap G adj
      · exact pv.1
      · exact ce ▸ pv'
      · exact pv.2
    exact (incident_iff G rank p e).mpr (Or.inl ep.symm)
  · intro hp'
    rcases (incident_iff G rank v e).mp inc with vp | vc
    · rcases (incident_iff G rank p e).mp hp' with pp | pc
      · rw [pp,vp] at pv; omega
      · rw [pc,vp] at pv; omega
    · exact vc.symm

theorem root_budget (v : Fin n) (root : ¬(olderVertices G rank v).Nonempty) :
    budget G rank (.inl v) = 1 := by simp [budget,root]

theorem child_budget (inj : Function.Injective rank) (unique : UniqueOlder G rank)
    (v p : Fin n) (hp : p ∈ olderVertices G rank v) :
    budget G rank (.inl v) = ((star G v).filter (fun e => incident G p e)).card+2 := by
  have non : (olderVertices G rank v).Nonempty := ⟨p,hp⟩
  simp only [budget,if_pos non,parallel_at G rank inj unique v p hp]

theorem vertex_budget_le (v : Fin n) : budget G rank (.inl v) ≤ (star G v).card+2 := by
  change (if (olderVertices G rank v).Nonempty then (olderEdges G rank v).card+2 else 1) ≤ _
  split
  · exact Nat.add_le_add_right (card_filter_le (star G v) (fun e => childEnd G rank e = v)) 2
  · omega

theorem parent_of_earlier_edge (inj : Function.Injective rank) (unique : UniqueOlder G rank)
    {e f : Fin m} (lt : key G rank (.inr f) < key G rank (.inr e)) (meet : touch G e f) :
    incident G (parentEnd G rank e) f := by
  have levels := level_le G rank lt.le
  simp only [edge_level] at levels
  rcases (touch_iff G rank e f).mp meet with same | atChild
  · exact same
  rcases (incident_iff G rank _ f).mp atChild with cp | cc
  · have := parent_lt G rank inj f
    rw [← cp] at this
    omega
  · have equal : parentEnd G rank e = parentEnd G rank f := by
      apply unique (childEnd G rank e)
      · exact swap G (linked_ends G rank e)
      · rw [cc]; exact swap G (linked_ends G rank f)
      · exact parent_lt G rank inj e
      · rw [cc]; exact parent_lt G rank inj f
    exact (incident_iff G rank _ f).mpr (Or.inl equal)

theorem edge_predecessors (inj : Function.Injective rank) (unique : UniqueOlder G rank) (e : Fin m) :
    (neighbors G (earlier G rank (.inr e)) (.inr e)).card ≤ (star G (parentEnd G rank e)).card := by
  let S := (star G (parentEnd G rank e)).erase e
  let p : Item n m := .inl (parentEnd G rank e)
  have sub : neighbors G (earlier G rank (.inr e)) (.inr e) ⊆ insert p (S.image Sum.inr) := by
    intro j hj
    obtain ⟨before,rel⟩ := mem_filter.mp hj
    have lt := (mem_filter.mp before).2
    cases j with
    | inl v =>
      rcases (incident_iff G rank v e).mp rel with rfl | rfl
      · exact mem_insert_self _ _
      · have : key G rank (.inr e) ≤ key G rank (.inl (childEnd G rank e)) := by
          change level G rank (.inr e)*(m+1)+e.val ≤ rank (childEnd G rank e)*(m+1)+m
          rw [edge_level]
          exact Nat.add_le_add_left e.isLt.le _
        exact False.elim ((not_lt_of_ge this) lt)
    | inr f =>
      obtain ⟨ne,meet⟩ := rel
      exact mem_insert_of_mem (mem_image.mpr ⟨f,mem_erase.mpr ⟨ne.symm,
        mem_filter.mpr ⟨mem_univ _,parent_of_earlier_edge G rank inj unique lt meet⟩⟩,rfl⟩)
  have he : e ∈ star G (parentEnd G rank e) :=
    mem_filter.mpr ⟨mem_univ _,(incident_iff G rank _ e).mpr (Or.inl rfl)⟩
  have eq := card_erase_add_one he
  calc
    _ ≤ (insert p (S.image Sum.inr)).card := card_le_card sub
    _ ≤ (S.image Sum.inr).card+1 := card_insert_le _ _
    _ ≤ S.card+1 := Nat.add_le_add_right card_image_le 1
    _ = _ := eq

theorem vertex_predecessors (inj : Function.Injective rank) (unique : UniqueOlder G rank) (v : Fin n) :
    (neighbors G (earlier G rank (.inl v)) (.inl v)).card < budget G rank (.inl v) := by
  let A := olderVertices G rank v
  let B := olderEdges G rank v
  have sub : neighbors G (earlier G rank (.inl v)) (.inl v) ⊆
      (A.image Sum.inl) ∪ (B.image Sum.inr) := by
    intro j hj
    obtain ⟨early,rel⟩ := mem_filter.mp hj
    have lt := (mem_filter.mp early).2
    cases j with
    | inl w =>
      have le : rank w ≤ rank v := level_le G rank lt.le
      have ne : w ≠ v := by intro h; subst w; exact lt_irrefl _ lt
      exact mem_union_left _ (mem_image.mpr ⟨w,(mem_older G rank).mpr ⟨rel,lt_of_le_of_ne le (inj.ne ne)⟩,rfl⟩)
    | inr e =>
      have le := level_le G rank lt.le
      rw [edge_level] at le
      change rank (childEnd G rank e) ≤ rank v at le
      have child : childEnd G rank e = v := by
        rcases (incident_iff G rank v e).mp rel with hp | hc
        · have := parent_lt G rank inj e
          rw [hp] at le
          omega
        · exact hc.symm
      exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rel⟩,child⟩,rfl⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have ca : (A.image (Sum.inl : Fin n → Item n m)).card ≤ A.card := card_image_le
  have cb : (B.image (Sum.inr : Fin m → Item n m)).card ≤ B.card := card_image_le
  have one : A.card ≤ 1 := card_le_one.mpr (fun x hx y hy => by
    have u := (mem_older G rank).mp hx
    have w := (mem_older G rank).mp hy
    exact unique v x y u.1 w.1 u.2 w.2)
  change _ < if A.Nonempty then B.card+2 else 1
  split
  · omega
  · rename_i empty
    have az := not_nonempty_iff_eq_empty.mp empty
    have bz : B = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨e,he⟩
      have ce := (mem_filter.mp he).2
      apply empty
      refine ⟨parentEnd G rank e,(mem_older G rank).mpr ?_⟩
      exact ⟨ce ▸ swap G (linked_ends G rank e),ce ▸ parent_lt G rank inj e⟩
    rw [az,bz] at bound
    exact Nat.lt_succ_of_le (by simpa using bound)

theorem slack (inj : Function.Injective rank) (unique : UniqueOlder G rank)
    {C : Type*} [DecidableEq C] (L : Item n m → List C)
    (room : ∀ i, budget G rank i ≤ (L i).toFinset.card) (i : Item n m) :
    (neighbors G (earlier G rank i) i).card < (L i).toFinset.card := by
  apply lt_of_lt_of_le _ (room i)
  cases i with
  | inl v => exact vertex_predecessors G rank inj unique v
  | inr e => exact Nat.lt_succ_of_le (edge_predecessors G rank inj unique e)

-- Two oppositely recorded parallel edges form the first branch of a path.
example :
    let G : Multi 3 3 := ⟨#v[0,1,1],#v[1,0,2],by decide⟩
    let r := fun v : Fin 3 => v.val
    budget G r (.inl 0) = 1 ∧ budget G r (.inl 1) = 4 ∧ budget G r (.inl 2) = 3 ∧
    budget G r (.inr 2) = 4 ∧ (neighbors G (earlier G r (.inr 2)) (.inr 2)).card = 3 ∧
    (neighbors G (earlier G r (.inl 1)) (.inl 1)).card = 3 := by decide

end MathPapers.Combinatorics.BKWForestOrder
