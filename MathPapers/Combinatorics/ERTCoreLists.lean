import MathPapers.Combinatorics.ERTTheta
import MathPapers.Combinatorics.BKWCoreSets
import MathPapers.Combinatorics.BKWRectangleRestriction

/-! Erdős–Rubin–Taylor's leaf restriction and extension for two-list
vertex coloring, including parallel edges in the underlying endpoint table. -/
namespace MathPapers.Combinatorics.ERTCoreLists

open Finset BKWCut BKWVertexGraph BKWCoreSets BKWForestRank
variable {n m : ℕ}

def twoOn (G : Multi n m) (S : Nodes n) := ∀ L : Fin n → Finset ℕ,
    (∀ x ∈ S, 2 ≤ (L x).card) → ∃ c : Fin n → ℕ,
      (∀ x ∈ S, c x ∈ L x) ∧ ∀ x ∈ S, ∀ y ∈ S, linked G x y → c x ≠ c y

theorem restrict_lists (G : Multi n m) {S T : Nodes n} (sub : T ⊆ S) (ok : twoOn G S) : twoOn G T := by
  intro L h
  let L' (x : Fin n) := if x ∈ T then L x else range 2
  obtain ⟨c,mem,proper⟩ := ok L' (by intro x _; by_cases hx : x ∈ T <;> simp [L',hx,h x] )
  exact ⟨c,fun x hx => by simpa [L',hx] using mem x (sub hx),
    fun x hx y hy => proper x (sub hx) y (sub hy)⟩

theorem replace_leaf (G : Multi n m) {S : Nodes n} (a : Fin n) (leaf : (nbr G S a).card ≤ 1)
    (ok : twoOn G (S.erase a)) : twoOn G S := by
  classical
  by_cases ha : a ∈ S
  · intro L two
    obtain ⟨c,mem,proper⟩ := ok L fun x hx => two x (mem_of_mem_erase hx)
    let used := (nbr G S a).image c
    have room : used.card < (L a).card := (card_image_le.trans leaf).trans_lt (two a ha)
    obtain ⟨z,hz,fresh⟩ := exists_mem_not_mem_of_card_lt_card room
    let d (x : Fin n) := if x=a then z else c x
    have good (x) (hx : x ∈ S) (edge : linked G a x) : z ≠ c x := fun eq =>
      fresh (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,edge⟩,eq.symm⟩)
    refine ⟨d,?_,?_⟩
    · intro x hx
      by_cases e : x=a
      · simpa [d,e] using hz
      · simpa [d,e] using mem x (mem_erase.mpr ⟨e,hx⟩)
    · intro x hx y hy edge
      by_cases ex : x=a <;> by_cases ey : y=a
      · exact (no_self G a (by simpa only [ex,ey] using edge)).elim
      · simpa [d,ex,ey] using good y hy (ex ▸ edge)
      · simpa [d,ex,ey] using (good x hx (swap G (ey ▸ edge))).symm
      · simpa [d,ex,ey] using proper x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) edge
  · rwa [erase_eq_of_not_mem ha] at ok

theorem peel_iff (G : Multi n m) (k) (S : Nodes n) : twoOn G (coreOn G k S) ↔ twoOn G S := by
  constructor
  · induction k generalizing S with
    | zero => exact id
    | succ k ih =>
      intro ok
      cases h : leaf? G S with
      | none => simpa [coreOn,h] using ok
      | some a => exact replace_leaf G a (picked h).2 (ih _ (by simpa [coreOn,h] using ok))
  · exact restrict_lists G (coreOn_subset ..)

theorem core_iff (G : Multi n m) : twoOn G (core G) ↔ twoOn G univ := peel_iff G n univ

/-- Different components can be embedded in different theta graphs. -/
theorem theta_components (G : Multi n m) (S : Nodes n) {I : Type*} (len : I → ℕ)
    (even : ∀ i, (len i+1)%2=0) (f : S ↪ Σ i, ERTTheta.Point (len i))
    (edges : ∀ x y : S, linked G x y → ∃ i u v,
      f x = ⟨i,u⟩ ∧ f y = ⟨i,v⟩ ∧ (ERTTheta.theta (len i)).Adj u v) : twoOn G S := by
  classical
  intro L two
  let lists := BKWRectangleRestriction.fill f (fun x : S => L x) 2
  have large (p) : 2 ≤ (lists p).card :=
    BKWRectangleRestriction.fill_large_at _ _ _ _ _ le_rfl (fun x _ => two _ x.property)
  choose c mem proper using fun i => ERTTheta.theta_two_choosable (len i) (even i)
    (fun u => lists ⟨i,u⟩) (fun u => large ⟨i,u⟩)
  let get (p : Σ i, ERTTheta.Point (len i)) := c p.1 p.2
  let color (x : Fin n) := if h : x ∈ S then get (f ⟨x,h⟩) else 0
  refine ⟨color,?_,?_⟩
  · intro x hx
    let p := f ⟨x,hx⟩
    have h := mem p.1 p.2
    change get p ∈ lists p at h
    simpa [color,hx,lists,p,BKWRectangleRestriction.fill_at] using h
  · intro x hx y hy edge
    obtain ⟨i,u,v,ex,ey,adj⟩ := edges ⟨x,hx⟩ ⟨y,hy⟩ edge
    simp only [color,dif_pos hx,dif_pos hy]
    rw [ex,ey]
    exact proper i u v adj

end MathPapers.Combinatorics.ERTCoreLists
