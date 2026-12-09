import MathPapers.Combinatorics.BKWVertexGraph

/-! The block form of list Brooks implies its maximum-degree form.  In a
connected graph, a piece with at most one attachment can be shrunk at a cut
vertex until it is a block.  In a regular graph a proper such block cannot
itself be regular, since only its attachment loses neighbours. -/
namespace MathPapers.Combinatorics.BKWEndBlock

open BKWCut BKWVertexGraph Finset
variable {n m : ℕ}

def closedExcept (G : Multi n m) (D S : Nodes n) (r : Fin n) :=
  ∀ x ∈ S, x ≠ r → ∀ y ∈ D, linked G x y → y ∈ S

theorem terminal_piece (G : Multi n m) (D : Nodes n) (k : ℕ) {S : Nodes n} {r : Fin n}
    (rs : r ∈ S) (interior : (S.erase r).Nonempty) (sub : S ⊆ D)
    (con : connected G S) (closed : closedExcept G D S r) (size : S.card ≤ k) :
    ∃ B a, B ⊆ D ∧ robust G B ∧ a ∈ B ∧ (B.erase a).Nonempty ∧ closedExcept G D B a := by
  classical
  induction k generalizing S r with
  | zero => have := card_pos.mpr ⟨r,rs⟩; omega
  | succ k ih =>
    by_cases good : robust G S
    · exact ⟨S,r,sub,good,rs,interior,closed⟩
    obtain ⟨v,vs,cut⟩ : ∃ v ∈ S, ¬ connected G (S.erase v) := by
      by_contra! h
      exact good ⟨con,h⟩
    let T := S.erase v
    have proper (z) : component G T z ≠ T := fun eq => cut (show connected G T from eq ▸ component_connected G T z)
    obtain ⟨z,zt,avoid⟩ : ∃ z ∈ T, r ∉ component G T z := by
      by_cases eq : r = v
      · subst r
        obtain ⟨z,zt⟩ := interior
        exact ⟨z,zt,fun h => (mem_erase.mp ((component_spec G T zt).2.1 h)).1 rfl⟩
      · have rt : r ∈ T := mem_erase.mpr ⟨eq,rs⟩
        have miss : ¬ T ⊆ component G T r :=
          fun h => proper r (Subset.antisymm (component_spec G T rt).2.1 h)
        obtain ⟨z,zt,outside⟩ := not_subset.mp miss
        exact ⟨z,zt,fun h => outside ((component_eq_of_mem G zt h).symm ▸ (component_spec G T zt).1)⟩
    let K := component G T z
    obtain ⟨zk,kt,kclosed⟩ := component_spec G T zt
    have ks : K ⊆ S := kt.trans (erase_subset ..)
    have vk : v ∉ K := fun h => (mem_erase.mp (kt h)).1 rfl
    obtain ⟨x,xk,y,ys,yk,xy⟩ := con K ks ⟨z,zk⟩ (fun eq => vk (eq ▸ vs))
    have yv : y = v := Classical.byContradiction fun hy =>
      yk (kclosed x xk y (mem_erase.mpr ⟨hy,ys⟩) xy)
    subst y
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨kt,proper z⟩)
    have smaller : (insert v K).card ≤ k := by
      rw [card_insert_of_not_mem vk]
      change K.card < (S.erase v).card at lt
      rw [card_erase_of_mem vs] at lt
      omega
    apply ih (S := insert v K) (r := v) (mem_insert_self ..) _ ((insert_subset (sub vs) (ks.trans sub)))
      (connected_insert G (component_connected G T z) xk xy) _ smaller
    · exact ⟨z,mem_erase.mpr ⟨(mem_erase.mp zt).1,mem_insert_of_mem zk⟩⟩
    · intro u hu uv w wd uw
      have uk := (mem_insert.mp hu).resolve_left uv
      have ws := closed u (ks uk) (fun eq => avoid (eq ▸ uk)) w wd uw
      by_cases wv : w = v
      · exact mem_insert.mpr (Or.inl wv)
      · exact mem_insert_of_mem (kclosed u uk w (mem_erase.mpr ⟨wv,ws⟩) uw)

theorem terminal_block (G : Multi n m) {D B : Nodes n} {a : Fin n}
    (sub : B ⊆ D) (rob : robust G B) (ab : a ∈ B) (inside : (B.erase a).Nonempty)
    (closed : closedExcept G D B a) : block G D B := by
  refine ⟨sub,rob,?_⟩
  intro T bt td tr
  apply Subset.antisymm _ bt
  by_contra! missing
  obtain ⟨w,wt,wb⟩ := not_subset.mp missing
  have wa : w ≠ a := fun eq => wb (eq ▸ ab)
  have different : B.erase a ≠ T.erase a :=
    fun eq => wb (mem_of_mem_erase (eq.symm ▸ mem_erase.mpr ⟨wa,wt⟩))
  obtain ⟨x,hx,y,hy,out,adj⟩ := tr.2 a (bt ab) (B.erase a) (erase_subset_erase a bt) inside different
  exact out (mem_erase.mpr ⟨(mem_erase.mp hy).1,closed x (mem_of_mem_erase hx)
    (mem_erase.mp hx).1 y (td (mem_of_mem_erase hy)) adj⟩)

theorem clique_neighbors (G : Multi n m) {B : Nodes n} (cl : clique G B) {x} (hx : x ∈ B) :
    nbr G B x = B.erase x := by
  ext y
  simp only [nbr,mem_filter,mem_erase]
  exact ⟨fun ⟨hy,h⟩ => ⟨fun eq => no_self G x (eq ▸ h),hy⟩,
    fun ⟨ne,hy⟩ => ⟨hy,cl x hx y hy ne.symm⟩⟩

theorem proper_terminal_irregular (G : Multi n m) {D B : Nodes n} {a : Fin n} {d : ℕ}
    (con : connected G D) (reg : ∀ x ∈ D, (nbr G D x).card = d)
    (sub : B ⊆ D) (ne : B ≠ D) (ab : a ∈ B) (inside : (B.erase a).Nonempty)
    (closed : closedExcept G D B a) :
    ∃ x ∈ B, (nbr G B a).card < (nbr G B x).card := by
  obtain ⟨u,ub,w,wd,wb,uw⟩ := con B sub ⟨a,ab⟩ ne
  have ua : u = a := by
    by_contra h
    exact wb (closed u ub h w wd uw)
  subst u
  obtain ⟨x,hx⟩ := inside
  obtain ⟨xa,xb⟩ := mem_erase.mp hx
  have full : nbr G B x = nbr G D x := by
    ext y
    exact ⟨fun h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨closed x xb xa y (mem_filter.mp h).1 (mem_filter.mp h).2,(mem_filter.mp h).2⟩⟩
  have less : nbr G B a ⊂ nbr G D a := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset_filter _ sub,?_⟩
    intro eq
    have inD : w ∈ nbr G D a := mem_filter.mpr ⟨wd,uw⟩
    rw [← eq] at inD
    exact wb (mem_filter.mp inD).1
  refine ⟨x,xb,?_⟩
  rw [full,reg x (sub xb),← reg a (sub ab)]
  exact card_lt_card less

theorem regular_good_block (G : Multi n m) {D : Nodes n} {d : ℕ} (con : connected G D)
    (reg : ∀ x ∈ D, (nbr G D x).card = d) (nc : ¬ clique G D) (no : ¬ oddCycle G D) :
    ∃ B, block G D B ∧ ¬ clique G B ∧ ¬ oddCycle G B := by
  classical
  obtain ⟨a,ha,x,hx,ax,_⟩ : ∃ a ∈ D, ∃ x ∈ D, a ≠ x ∧ ¬ linked G a x := by
    by_contra! h
    exact nc h
  obtain ⟨B,r,sub,rob,rb,inside,closed⟩ := terminal_piece G D D.card ha
    ⟨x,mem_erase.mpr ⟨ax.symm,hx⟩⟩ (Subset.refl _) con (fun _ _ _ _ hy _ => hy) le_rfl
  refine ⟨B,terminal_block G sub rob rb inside closed,?_⟩
  by_cases eq : B = D
  · subst B; exact ⟨nc,no⟩
  obtain ⟨y,yb,lt⟩ := proper_terminal_irregular G con reg sub eq rb inside closed
  constructor
  · intro cl
    rw [clique_neighbors G cl rb,clique_neighbors G cl yb,card_erase_of_mem rb,card_erase_of_mem yb] at lt
    exact (lt_irrefl _ lt)
  · intro odd
    rw [odd.1 r rb,odd.1 y yb] at lt
    exact (lt_irrefl _ lt)

end MathPapers.Combinatorics.BKWEndBlock
