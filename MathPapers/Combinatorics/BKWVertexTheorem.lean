import MathPapers.Combinatorics.BKWBlockColors

/-! BKW Theorem 5 for finite graphs. All searches use a fixed number of vertex
and colour indices. The caller supplies only the ordinary graph and the raw lists. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWVertexTheorem

open BKWCut BKWVertexGraph BKWBlockPair BKWBlockSearch BKWBlockColors BKWVertexPaint BKWVariableLists
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def trial (test : W → Bool) (f : A → W) (fallback : W) : List A → W
  | [] => fallback
  | a :: xs => let w := f a; if test w then w else trial test f fallback xs

theorem trial_ok (test : W → Bool) (f : A → W) (fallback : W) (xs : List A)
    (h : test fallback = true ∨ ∃ a ∈ xs, test (f a) = true) : test (trial test f fallback xs) = true := by
  induction xs with
  | nil => simpa [trial] using h
  | cons a xs ih =>
    simp only [trial]
    split
    · assumption
    · apply ih
      rcases h with h | ⟨b,hb,hb'⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hb with rfl | h
        · contradiction
        · exact Or.inr ⟨b,h,hb'⟩

def vertexPairs (n : ℕ) := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)

theorem vertexPairs_mem (a b : Fin n) : (a,b) ∈ vertexPairs n := by simp [vertexPairs]

def seeds (L : Input n C) := (vertexPairs n).flatMap fun (a,b) => (L.get a).map fun c => (a,b,c)

omit [DecidableEq C] in
theorem seeds_mem (L : Input n C) (a b : Fin n) (c : C) (h : c ∈ L.get a) : (a,b,c) ∈ seeds L := by
  apply List.mem_flatMap.mpr
  exact ⟨(a,b),vertexPairs_mem ..,List.mem_map.mpr ⟨c,h,rfl⟩⟩

def colorPairs (xs : List C) := xs.flatMap fun c => xs.map fun d => (c,d)

def corePaint (G : Multi n m) (S : Nodes n) (r : Fin n) (L : Input n C) :=
  let check := fun p => decide (valid G S L p)
  let g := drain G L n S
  if check g then g else
    trial check (fun (a,b,c) => seed G S L a b c)
      (trial check (fun (c,d) => alternate G S r c d) g (colorPairs (L.get r))) (seeds L)

theorem core_correct (G : Multi n m) {S : Nodes n} (rob : robust G S) (nc : ¬clique G S)
    (noOdd : ¬oddCycle G S) {r} (rs : r ∈ S) (L : Input n C) (h : BKWVertexPaint.sufficient G S L) :
    valid G S L (corePaint G S r L) := by
  let check := fun p => decide (valid G S L p)
  let g := drain G L n S
  let alt := trial check (fun (c,d) => alternate G S r c d) g (colorPairs (L.get r))
  simp only [corePaint]
  split
  · exact of_decide_eq_true ‹_›
  · change valid G S L (trial check _ alt (seeds L))
    apply of_decide_eq_true
    apply trial_ok check
    by_cases slack : ∃ v ∈ S, (nbr G S v).card < (pal L v).card
    · exact Or.inl (trial_ok check _ g _ (Or.inl (decide_eq_true (drain_correct G L n S
        (S.card_le_univ.trans_eq (Fintype.card_fin n)) (slack_reducible G rob.1 L h slack)))))
    by_cases asym : ∃ x ∈ S, ∃ y ∈ S, linked G x y ∧ ∃ c ∈ L.get x, c ∉ L.get y
    · obtain ⟨x,xs,y,ys,xy,c,cx,cy⟩ := asym
      exact Or.inr ⟨(x,x,c),seeds_mem L x x c cx,decide_eq_true (mismatch G rob L h xs ys xy cx cy)⟩
    have same {x y} (xs : x ∈ S) (ys : y ∈ S) (xy : linked G x y) : pal L x ⊆ pal L y := by
      intro c hc
      exact List.mem_toFinset.mpr (Classical.byContradiction fun miss =>
        asym ⟨x,xs,y,ys,xy,c,List.mem_toFinset.mp hc,miss⟩)
    let K := S.filter fun x => pal L x = pal L r
    have constant (x) (xs : x ∈ S) : pal L x = pal L r := by
      have all : S ⊆ K := by
        apply connected_subset G (K := K) rob.1 (fun _ z => z) ⟨r,rs,Finset.mem_filter.mpr ⟨rs,rfl⟩⟩
        intro a ak b bs adj
        obtain ⟨as,eq⟩ := Finset.mem_filter.mp ak
        exact Finset.mem_filter.mpr ⟨bs,(Finset.Subset.antisymm (same bs as (swap G adj)) (same as bs adj)).trans eq⟩
      exact (Finset.mem_filter.mp (all xs)).2
    have degree (x) (xs : x ∈ S) : (nbr G S x).card = (pal L r).card := by
      rw [← constant x xs]
      exact Nat.le_antisymm (h x xs) (Nat.le_of_not_gt (fun lt => slack ⟨x,xs,lt⟩))
    obtain ⟨a,b,w⟩ := wedge_exists G rob.1 nc
    obtain ⟨z,zs,za,zb⟩ := w.2.2.2.2
    have two : 2 ≤ (pal L r).card := by
      have sub : ({a,b} : Nodes n) ⊆ nbr G S z := Finset.insert_subset (Finset.mem_filter.mpr ⟨w.1,za⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨w.2.1,zb⟩))
      simpa only [Finset.card_pair w.2.2.1,degree z zs] using Finset.card_le_card sub
    have in_row {c} (hr : c ∈ pal L r) (x) (xs : x ∈ S) : c ∈ L.get x :=
      List.mem_toFinset.mp (show c ∈ pal L x by rwa [constant x xs])
    by_cases high : 3 ≤ (pal L r).card
    · obtain ⟨u,v,path,conn⟩ := nonseparating_pair G rob nc (fun x xs => (degree x xs) ▸ high)
      obtain ⟨c,cr⟩ := Finset.card_pos.mp (by omega : 0 < (pal L r).card)
      have cu := in_row cr u path.1
      exact Or.inr ⟨(u,v,c),seeds_mem L u v c cu,decide_eq_true
        (double_seed G L h path conn cu (in_row cr v path.2.1))⟩
    · have bp : ∃ b, twoColor G S b := Classical.byContradiction fun no =>
        noOdd ⟨fun x xs => (degree x xs).trans (by omega),no⟩
      obtain ⟨c,cr,d,dr,ne⟩ := Finset.one_lt_card.mp two
      apply Or.inl
      apply trial_ok check
      refine Or.inr ⟨(c,d),List.mem_flatMap.mpr ⟨c,in_row cr r rs,List.mem_map.mpr ⟨d,in_row dr r rs,rfl⟩⟩,?_⟩
      exact decide_eq_true (alternate_valid G rob.1 L rs ne (fun x xs => ⟨in_row cr x xs,in_row dr x xs⟩) bp)

def qualifies (G : Multi n m) (D : Nodes n) (L : Input n C) :=
  (∃ x ∈ D, (nbr G D x).card < (pal L x).card) ∨ ∃ B, block G D B ∧ ¬clique G B ∧ ¬oddCycle G B

def extendBlock (G : Multi n m) (D : Nodes n) (L : Input n C) (a b : Fin n) :=
  let B := isolate G a b n D
  let A := D \ B
  let p := drain G L n A
  merge A p (corePaint G B a (residual G A L p))

def piece (G : Multi n m) (D : Nodes n) (L : Input n C) :=
  let p := drain G L n D
  if valid G D L p then p else
    trial (fun q => decide (valid G D L q)) (fun (a,b) => extendBlock G D L a b) p (vertexPairs n)

theorem piece_correct (G : Multi n m) (D : Nodes n) (con : connected G D) (L : Input n C)
    (h : BKWVertexPaint.sufficient G D L) (condition : qualifies G D L) : valid G D L (piece G D L) := by
  simp only [piece]
  split
  · assumption
  · apply of_decide_eq_true
    apply trial_ok (fun q => decide (valid G D L q))
    have cap (S : Nodes n) := S.card_le_univ.trans_eq (Fintype.card_fin n)
    rcases condition with slack | ⟨B,hb,nc,noOdd⟩
    · exact Or.inl (decide_eq_true (drain_correct G L n D (cap D) (slack_reducible G con L h slack)))
    obtain ⟨a,b,w⟩ := wedge_exists G hb.2.1.1 nc
    have eq := isolate_block G hb w.2.2.1 w.1 w.2.1 n D hb.1 (fun _ z => z) con (cap D)
    refine Or.inr ⟨(a,b),vertexPairs_mem ..,decide_eq_true ?_⟩
    simp only [extendBlock,eq]
    let A := D \ B
    let p := drain G L n A
    have out := drain_correct G L n A (cap A) (exterior_reducible G con L h ⟨a,w.1,hb.1 w.1⟩)
    have rest : D \ A = B := by ext x; simp [A]; exact fun hx => hb.1 hx
    have bud := residual_budget G D A L p Finset.sdiff_subset h
    rw [rest] at bud
    have core := core_correct G hb.2.1 nc noOdd w.1 _ bud
    have ans := merge_valid G A B L p _ out core
    have union : A ∪ B = D := Finset.sdiff_union_of_subset hb.1
    rwa [union] at ans

def table (G : Multi n m) (L : Input n C) : Paint n C :=
  Vector.ofFn fun x => (piece G (component G Finset.univ x) L).get x

def componentCondition (G : Multi n m) (L : Input n C) :=
  ∀ r, qualifies G (component G Finset.univ r) L

theorem vertex_correct (G : Multi n m) (L : Input n C) (h : BKWVertexPaint.sufficient G Finset.univ L)
    (hyp : componentCondition G L) : valid G Finset.univ L (table G L) := by
  let D := fun x => component G Finset.univ x
  have ok (x) : valid G (D x) L (piece G (D x) L) := piece_correct G _ (component_connected G _ _) L
    (fun z hz => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (h z (Finset.mem_univ _))) (hyp x)
  have get (x) : (table G L).get x = (piece G (D x) L).get x := by simp [table,D,Vector.get]
  constructor
  · intro x _
    rw [get]; exact (ok x).1 x (component_spec G _ (Finset.mem_univ x)).1
  · intro x _ y _ adj
    obtain ⟨xx,_,cl⟩ := component_spec G _ (Finset.mem_univ x)
    have xy := cl x xx y (Finset.mem_univ y) adj
    have same : D y = D x := component_eq_of_mem G (Finset.mem_univ x) xy
    rw [get,get,same]
    exact (ok x).2 x xx y xy adj

theorem theorem_5 (G : Multi n m) (con : connected G Finset.univ) (L : Input n C)
    (h : BKWVertexPaint.sufficient G Finset.univ L) (hyp : qualifies G Finset.univ L) :
    valid G Finset.univ L (table G L) := by
  apply vertex_correct G L h
  intro r
  obtain ⟨rr,sub,cl⟩ := component_spec G _ (Finset.mem_univ r)
  have eq := Finset.Subset.antisymm sub (connected_subset G con (fun _ z => z) ⟨r,Finset.mem_univ _,rr⟩ cl)
  rwa [eq]

end MathPapers.Combinatorics.BKWVertexTheorem
