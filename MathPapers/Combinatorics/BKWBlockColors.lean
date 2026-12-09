import MathPapers.Combinatorics.BKWVertexPaint
import MathPapers.Combinatorics.BKWBlockPair

/-! Local colouring moves on a block: an asymmetric list, two nonadjacent neighbours,
or an alternating two-colouring. The search ranges only over vertices and input labels. -/
namespace MathPapers.Combinatorics.BKWBlockColors

open BKWCut BKWVertexGraph BKWBlockPair BKWVertexPaint BKWVariableLists
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def spread (G : Multi n m) (S : Nodes n) : ℕ → Nodes n → Nodes n → Nodes n × Nodes n
  | 0,E,O => (E,O)
  | k+1,E,O => spread G S k (E ∪ S.filter (adjacentTo G O)) (O ∪ S.filter (adjacentTo G E))

theorem spread_cover (G : Multi n m) (S : Nodes n) (k) (E O : Nodes n) :
    (spread G S k E O).1 ∪ (spread G S k E O).2 = flood G S k (E ∪ O) := by
  induction k generalizing E O with
  | zero => rfl
  | succ k ih =>
    simp only [spread,ih,flood]
    congr 1
    ext x; simp [expand,adjacentTo]; aesop

theorem spread_sides (G : Multi n m) (S : Nodes n) (b : Fin n → Bool) (hp : twoColor G S b) (t : Bool)
    (k) (E O : Nodes n) (ev : ∀ x ∈ E, x ∈ S ∧ b x = t) (od : ∀ x ∈ O, x ∈ S ∧ b x ≠ t) :
    (∀ x ∈ (spread G S k E O).1, x ∈ S ∧ b x = t) ∧ (∀ x ∈ (spread G S k E O).2, x ∈ S ∧ b x ≠ t) := by
  induction k generalizing E O with
  | zero => exact ⟨ev,od⟩
  | succ k ih =>
    apply ih
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact ev x h
      · obtain ⟨xs,y,yo,adj⟩ := Finset.mem_filter.mp h
        obtain ⟨ys,ne⟩ := od y yo
        have nx := hp y ys x xs adj
        exact ⟨xs,(by decide : ∀ a b t : Bool, a ≠ t → a ≠ b → b = t) _ _ _ ne nx⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact od x h
      · obtain ⟨xs,y,ye,adj⟩ := Finset.mem_filter.mp h
        obtain ⟨ys,eq⟩ := ev y ye
        exact ⟨xs,eq ▸ (hp y ys x xs adj).symm⟩

def alternate (G : Multi n m) (S : Nodes n) (r : Fin n) (c d : C) : Paint n C :=
  let E := (spread G S n {r} ∅).1
  Vector.ofFn fun x => some (if x ∈ E then c else d)

omit [DecidableEq C] in
theorem alternate_valid (G : Multi n m) {S : Nodes n} (con : connected G S) (L : Input n C) {r}
    (hr : r ∈ S) {c d : C} (diff : c ≠ d) (mem : ∀ x ∈ S, c ∈ L.get x ∧ d ∈ L.get x)
    (bp : ∃ b, twoColor G S b) : valid G S L (alternate G S r c d) := by
  obtain ⟨b,hb⟩ := bp
  let pair := spread G S n {r} ∅
  have sides := spread_sides G S b hb (b r) n {r} ∅ (by simpa using hr) (by simp)
  have covers : S ⊆ pair.1 ∪ pair.2 := by
    have eq : pair.1 ∪ pair.2 = component G S r := by simpa [pair,component] using spread_cover G S n {r} ∅
    rw [eq]
    obtain ⟨rr,_,cl⟩ := component_spec G S hr
    exact connected_subset G con (fun _ h => h) ⟨r,hr,rr⟩ cl
  have get (x) : (alternate G S r c d).get x = some (if x ∈ pair.1 then c else d) := by simp [alternate,pair,Vector.get]
  have side (x) (xs : x ∈ S) : x ∈ pair.1 ↔ b x = b r := by
    refine ⟨fun h => (sides.1 x h).2,?_⟩
    intro eq
    exact (Finset.mem_union.mp (covers xs)).resolve_right fun ho => (sides.2 x ho).2 eq
  constructor
  · intro x xs
    rw [get]; split <;> simp [mem x xs]
  · intro x xs y ys adj
    simp only [get,side x xs,side y ys]
    have aux (i j k : Bool) (ne : i ≠ j) :
        some (if i = k then c else d) ≠ some (if j = k then c else d) := by
      cases i <;> cases j <;> cases k <;> first | exact False.elim (ne rfl) | simp [diff,Ne.symm diff]
    exact aux _ _ _ (hb x xs y ys adj)

def seed (G : Multi n m) (S : Nodes n) (L : Input n C) (a b : Fin n) (c : C) :=
  let A : Nodes n := {a,b}
  let p : Paint n C := Vector.replicate n (some c)
  let K := residual G A L p
  merge A p (drain G K n (S \ A))

theorem seed_valid (G : Multi n m) {S : Nodes n} (L : Input n C) {a b : Fin n} {c : C}
    (ha : a ∈ S) (hb : b ∈ S) (na : ¬ linked G a b) (ac : c ∈ L.get a) (bc : c ∈ L.get b)
    (h : sufficient G S L) (con : connected G (S \ {a,b}))
    (extra : ∃ z ∈ S \ {a,b}, (nbr G (S \ {a,b}) z).card <
      (pal (residual G {a,b} L (Vector.replicate n (some c))) z).card) : valid G S L (seed G S L a b c) := by
  let A : Nodes n := {a,b}
  let p : Paint n C := Vector.replicate n (some c)
  have sub : A ⊆ S := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have ok : valid G A L p := by
    constructor
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · simpa [p,Vector.get] using ac
      · obtain rfl := Finset.mem_singleton.mp hx
        simpa [p,Vector.get] using bc
    · intro x hx y hy adj
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact False.elim (no_self G _ adj) | exact False.elim (na adj) | exact False.elim (na (swap G adj))
  have red := slack_reducible G con _ (residual_budget G S A L p sub h) extra
  have tail := drain_correct G _ n (S \ A) ((S \ A).card_le_univ.trans_eq (Fintype.card_fin n)) red
  have joined := merge_valid G A (S \ A) L p _ ok tail
  rwa [Finset.union_sdiff_of_subset sub] at joined

theorem constant_used (G : Multi n m) (A : Nodes n) (x : Fin n) (c : C) :
    used G A (Vector.replicate n (some c)) x ⊆ {c} := by
  intro k hk
  obtain ⟨y,_,h⟩ := Finset.mem_biUnion.mp hk
  simpa [Vector.get] using h

theorem mismatch (G : Multi n m) {S : Nodes n} (rob : robust G S) (L : Input n C) (h : sufficient G S L)
    {x y : Fin n} (xs : x ∈ S) (ys : y ∈ S) (xy : linked G x y) {c : C}
    (xc : c ∈ L.get x) (yc : c ∉ L.get y) : valid G S L (seed G S L x x c) := by
  have neq : y ≠ x := fun eq => no_self G _ (eq ▸ xy)
  have eq : S \ ({x,x} : Nodes n) = S.erase x := by ext; simp [and_comm]
  apply seed_valid G L xs xs (no_self G x) xc xc h (eq ▸ rob.2 x xs)
  refine ⟨y,eq ▸ Finset.mem_erase.mpr ⟨neq,ys⟩,?_⟩
  rw [pal_residual]
  have same : pal L y \ used G {x,x} (Vector.replicate n (some c)) y = pal L y :=
    Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_left.mpr fun k hk hu => by
      have kc := Finset.mem_singleton.mp (constant_used G _ _ c hu)
      exact yc (kc ▸ List.mem_toFinset.mp hk))
  rw [same,eq]
  have sub : nbr G (S.erase x) y ⊂ nbr G S y := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset_filter _ (Finset.erase_subset _ _),?_⟩
    intro equal
    have mem : x ∈ nbr G (S.erase x) y := equal ▸ Finset.mem_filter.mpr ⟨xs,swap G xy⟩
    exact Finset.not_mem_erase _ _ (Finset.mem_filter.mp mem).1
  exact (Finset.card_lt_card sub).trans_le (h y ys)

theorem double_seed (G : Multi n m) {S : Nodes n} (L : Input n C) (h : sufficient G S L) {a b}
    (w : wedge G S a b) (con : connected G (rest S a b)) {c : C} (ca : c ∈ L.get a) (cb : c ∈ L.get b) :
    valid G S L (seed G S L a b c) := by
  have eq : S \ ({a,b} : Nodes n) = rest S a b := by ext; simp [rest]; tauto
  apply seed_valid G L w.1 w.2.1 w.2.2.2.1 ca cb h (eq ▸ con)
  obtain ⟨z,zs,za,zb⟩ := w.2.2.2.2
  refine ⟨z,by simp [zs,show z ≠ a from fun eq => no_self G _ (eq ▸ za),
    show z ≠ b from fun eq => no_self G _ (eq ▸ zb)],?_⟩
  have sub : ({a,b} : Nodes n) ⊆ S := Finset.insert_subset w.1 (Finset.singleton_subset_iff.mpr w.2.1)
  have deg := nbr_split G S {a,b} sub z
  have both : nbr G {a,b} z = {a,b} := by ext v; by_cases va : v = a <;> by_cases vb : v = b <;> simp [nbr,va,vb,za,zb]
  rw [both,Finset.card_pair w.2.2.1] at deg
  have le := h z zs
  have loss := Finset.card_le_card (constant_used G {a,b} z c)
  simp only [Finset.card_singleton] at loss
  have after := Finset.card_le_card_sdiff_add_card (s := pal L z)
    (t := used G {a,b} (Vector.replicate n (some c)) z)
  rw [pal_residual]
  omega

end MathPapers.Combinatorics.BKWBlockColors
