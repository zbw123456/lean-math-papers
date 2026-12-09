import MathPapers.Combinatorics.BKWShannon

/-! Finite induced components of the underlying simple graph.
Connectivity is expressed by the edge-boundary criterion, including the empty set. -/
namespace MathPapers.Combinatorics.BKWVertexGraph

open BKWCut
variable {n m : ℕ}
abbrev Nodes (n : ℕ) := Finset (Fin n)

def linked (G : Multi n m) (x y : Fin n) : Prop :=
  ∃ e, (G.first.get e = x ∧ G.second.get e = y) ∨ (G.first.get e = y ∧ G.second.get e = x)

instance (G : Multi n m) (x y) : Decidable (linked G x y) := Fintype.decidableExistsFintype

theorem swap (G : Multi n m) {x y} (h : linked G x y) : linked G y x := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,h.symm⟩

theorem no_self (G : Multi n m) (x) : ¬ linked G x x := by
  rintro ⟨e,h | h⟩ <;> exact G.distinct e (h.1.trans h.2.symm)

def nbr (G : Multi n m) (S : Nodes n) (x) := S.filter (linked G x)

def connected (G : Multi n m) (S : Nodes n) :=
  ∀ T : Nodes n, T ⊆ S → T.Nonempty → T ≠ S → ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ linked G x y

def robust (G : Multi n m) (S : Nodes n) := connected G S ∧ ∀ x ∈ S, connected G (S.erase x)

def clique (G : Multi n m) (S : Nodes n) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → linked G x y

def twoColor (G : Multi n m) (S : Nodes n) (b : Fin n → Bool) :=
  ∀ x ∈ S, ∀ y ∈ S, linked G x y → b x ≠ b y

/-- On a connected block, a connected 2-regular simple graph is a cycle.
It is odd exactly when its vertices cannot be 2-coloured. -/
def oddCycle (G : Multi n m) (S : Nodes n) :=
  (∀ x ∈ S, (nbr G S x).card = 2) ∧ ¬ ∃ b, twoColor G S b

def block (G : Multi n m) (D B : Nodes n) :=
  B ⊆ D ∧ robust G B ∧ ∀ U, B ⊆ U → U ⊆ D → robust G U → U = B

def adjacentTo (G : Multi n m) (T : Nodes n) (y : Fin n) : Prop := ∃ x ∈ T, linked G x y

instance (G : Multi n m) (T y) : Decidable (adjacentTo G T y) := Fintype.decidableExistsFintype

def expand (G : Multi n m) (S T : Nodes n) := T ∪ S.filter (adjacentTo G T)

def flood (G : Multi n m) (S : Nodes n) : ℕ → Nodes n → Nodes n
  | 0,T => T
  | k+1,T => flood G S k (expand G S T)

def component (G : Multi n m) (S : Nodes n) (x : Fin n) := flood G S n {x}

theorem flood_interval (G : Multi n m) (S T : Nodes n) (k) (sub : T ⊆ S) :
    T ⊆ flood G S k T ∧ flood G S k T ⊆ S := by
  induction k generalizing T with
  | zero => exact ⟨fun _ h => h,sub⟩
  | succ k ih =>
    have inc : T ⊆ expand G S T := Finset.subset_union_left
    have le : expand G S T ⊆ S := Finset.union_subset sub (Finset.filter_subset _ _)
    obtain ⟨a,b⟩ := ih _ le
    exact ⟨inc.trans a,b⟩

theorem flood_closed (G : Multi n m) (S T : Nodes n) (k) (sub : T ⊆ S) (fuel : S.card ≤ T.card+k) :
    ∀ x ∈ flood G S k T, ∀ y ∈ S, linked G x y → y ∈ flood G S k T := by
  induction k generalizing T with
  | zero =>
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    subst S
    exact fun _ _ _ hy _ => hy
  | succ k ih =>
    let U := expand G S T
    have inc : T ⊆ U := Finset.subset_union_left
    have le : U ⊆ S := Finset.union_subset sub (Finset.filter_subset _ _)
    by_cases eq : T = U
    · have stable : ∀ j, flood G S j T = T := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => simpa only [flood,← show T = expand G S T from eq] using ih
      rw [stable]
      intro x hx y hy adj
      exact eq.symm ▸ (show y ∈ U from Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy,x,hx,adj⟩))
    · have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,eq⟩)
      exact ih U le (by omega)

theorem component_spec (G : Multi n m) (S : Nodes n) {x} (hx : x ∈ S) :
    x ∈ component G S x ∧ component G S x ⊆ S ∧
    ∀ a ∈ component G S x, ∀ b ∈ S, linked G a b → b ∈ component G S x := by
  have sub : ({x} : Nodes n) ⊆ S := Finset.singleton_subset_iff.mpr hx
  have i := flood_interval G S {x} n sub
  have bound : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  exact ⟨i.1 (by simp),i.2,flood_closed G S {x} n sub (by omega)⟩

theorem connected_subset (G : Multi n m) {S T K : Nodes n} (con : connected G T) (sub : T ⊆ S)
    (meet : ∃ x ∈ T, x ∈ K) (closed : ∀ a ∈ K, ∀ b ∈ S, linked G a b → b ∈ K) : T ⊆ K := by
  let I := T ∩ K
  by_contra! h
  obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp h
  obtain ⟨x,xt,xk⟩ := meet
  have ne : I ≠ T := fun eq => hn (Finset.mem_inter.mp (eq.symm ▸ hy : y ∈ I)).2
  obtain ⟨a,ai,b,bt,bi,ab⟩ := con I Finset.inter_subset_left ⟨x,Finset.mem_inter.mpr ⟨xt,xk⟩⟩ ne
  exact bi (Finset.mem_inter.mpr ⟨bt,closed a (Finset.mem_inter.mp ai).2 b (sub bt) ab⟩)

theorem connected_insert (G : Multi n m) {T : Nodes n} (con : connected G T) {y x}
    (hx : x ∈ T) (xy : linked G x y) : connected G (insert y T) := by
  intro K sub nonempty ne
  by_contra! closed
  have incl (a) (ha : a ∈ K) (b) (hb : b ∈ insert y T) (ab : linked G a b) : b ∈ K := by
    by_contra h; exact closed a ha b hb h ab
  have meet : ∃ a ∈ T, a ∈ K := by
    obtain ⟨a,ha⟩ := nonempty
    rcases Finset.mem_insert.mp (sub ha) with rfl | at'
    · exact ⟨x,hx,incl _ ha x (Finset.mem_insert_of_mem hx) (swap G xy)⟩
    · exact ⟨a,at',ha⟩
  have h := connected_subset G con (Finset.subset_insert y T) meet incl
  exact ne (Finset.Subset.antisymm sub (Finset.insert_subset (incl x (h hx) _ (Finset.mem_insert_self ..) xy) h))

theorem component_connected (G : Multi n m) (S : Nodes n) (x) : connected G (component G S x) := by
  have expandCon (T : Nodes n) (h : connected G T) : connected G (expand G S T) := by
    let A := S.filter (adjacentTo G T)
    have aux (U : Nodes n) (hu : U ⊆ A) : connected G (U ∪ T) := by
      induction U using Finset.induction_on with
      | empty => simpa using h
      | @insert a U ha ih =>
        obtain ⟨z,hz,adj⟩ := (Finset.mem_filter.mp (hu (Finset.mem_insert_self ..))).2
        rw [Finset.insert_union]
        exact connected_insert G (ih ((Finset.subset_insert _ _).trans hu)) (Finset.mem_union_right _ hz) adj
    simpa [expand,A,Finset.union_comm] using aux A (fun _ z => z)
  have aux (T : Nodes n) (k) (h : connected G T) : connected G (flood G S k T) := by
    induction k generalizing T with
    | zero => exact h
    | succ k ih => exact ih _ (expandCon T h)
  apply aux
  intro T sub nonempty ne
  obtain ⟨a,ha⟩ := nonempty
  have eq : a = x := Finset.mem_singleton.mp (sub ha)
  exact False.elim (ne (Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (eq ▸ ha))))

theorem component_eq_of_mem (G : Multi n m) {S : Nodes n} {a b} (ha : a ∈ S) (hb : b ∈ component G S a) :
    component G S b = component G S a := by
  obtain ⟨aa,asub,acl⟩ := component_spec G S ha
  obtain ⟨bb,bsub,bcl⟩ := component_spec G S (asub hb)
  exact Finset.Subset.antisymm (connected_subset G (component_connected G S b) bsub ⟨b,bb,hb⟩ acl)
    (connected_subset G (component_connected G S a) asub ⟨b,hb,bb⟩ bcl)

end MathPapers.Combinatorics.BKWVertexGraph
