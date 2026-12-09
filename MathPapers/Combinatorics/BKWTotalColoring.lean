import MathPapers.Combinatorics.BKWVertexTheorem
import MathPapers.Combinatorics.BKWShannon

/-! BKW Corollaries 5.1 and 5.2, printed p. 191. Vertices of the underlying
simple graph are coloured first. Parallel edges keep separate identities. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWTotalColoring

open BKWCut BKWVertexGraph BKWVertexPaint BKWVertexTheorem BKWVariableLists
open BKWReference BKWBipartitePart BKWBlockColors BKWShannon BKWDecomposition
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def vertexLegal (G : Multi n m) (V : Input n C) (v : Vector C n) :=
  (∀ x, v.get x ∈ V.get x) ∧ ∀ x y, linked G x y → v.get x ≠ v.get y

def totalLegal (G : Multi n m) (V : Input n C) (E : Input m C) (w : Vector C n × Vector C m) :=
  vertexLegal G V w.1 ∧ coloring G E w.2 ∧
  ∀ e, w.2.get e ≠ w.1.get (G.first.get e) ∧ w.2.get e ≠ w.1.get (G.second.get e)

omit [DecidableEq C] in
theorem decode_valid (G : Multi n m) (V : Input n C) (p : Paint n C) (ok : valid G Finset.univ V p) :
    ∃ v, decode p = some v ∧ vertexLegal G V v := by
  have present (x) : (p.get x).isSome := by
    obtain ⟨c,_,hc⟩ := List.mem_map.mp (ok.1 x (Finset.mem_univ _))
    simp [← hc]
  let v := Vector.ofFn fun x => (p.get x).get (present x)
  have get (x) : some (v.get x) = p.get x := by simp [v,Vector.get]
  have eq : p = v.map some := by
    apply Vector.ext
    intro i hi
    simpa only [Vector.get,Vector.getElem_map] using (get ⟨i,hi⟩).symm
  refine ⟨v,eq ▸ decode_some v,?_,?_⟩
  · intro x
    have := ok.1 x (Finset.mem_univ _)
    simpa [← get x] using this
  · intro x y adj same
    exact ok.2 x (Finset.mem_univ _) y (Finset.mem_univ _) adj
      ((get x).symm.trans ((congrArg some same).trans (get y)))

def trim (G : Multi n m) (E : Input m C) (v : Vector C n) : Input m C :=
  Vector.ofFn fun e => (E.get e).filter fun c => decide (c ≠ v.get (G.first.get e) ∧ c ≠ v.get (G.second.get e))

theorem trim_mem (G : Multi n m) (E : Input m C) (v : Vector C n) (e c) :
    c ∈ (trim G E v).get e ↔ c ∈ E.get e ∧ c ≠ v.get (G.first.get e) ∧ c ≠ v.get (G.second.get e) := by
  simp [trim,Vector.get]

theorem trim_card (G : Multi n m) (E : Input m C) (v : Vector C n) (e) :
    (E.get e).toFinset.card ≤ ((trim G E v).get e).toFinset.card + 2 := by
  let ends := ({v.get (G.first.get e), v.get (G.second.get e)} : Finset C)
  have eq : ((trim G E v).get e).toFinset = (E.get e).toFinset \ ends := by
    ext c
    simp [ends,trim_mem]
  rw [eq]
  exact (Finset.card_le_card_sdiff_add_card (s := (E.get e).toFinset) (t := ends)).trans
    (Nat.add_le_add_left (Finset.card_le_two) _)

theorem trim_entries (G : Multi n m) (E : Input m C) (v : Vector C n) :
    entryCount (trim G E v) ≤ entryCount E := by
  apply entry_mono
  intro e
  simp [trim,Vector.get, List.length_filter_le]

theorem assemble (G : Multi n m) (V : Input n C) (E : Input m C) (v : Vector C n) (w : Vector C m)
    (hv : vertexLegal G V v) (hw : coloring G (trim G E v) w) : totalLegal G V E (v,w) :=
  ⟨hv,⟨fun e => ((trim_mem ..).mp (hw.1 e)).1,hw.2⟩,fun e => ((trim_mem ..).mp (hw.1 e)).2⟩

def partition (G : Multi n m) : Vector Bool n :=
  Vector.ofFn fun x =>
    let D := component G Finset.univ x
    let r := firstOr D x
    decide (x ∈ (spread G D n {r} ∅).1)

theorem partition_correct (G : Multi n m) (bp : ∃ b, twoColor G Finset.univ b) :
    separated G (Vector.replicate m true) (partition G) := by
  intro e _
  let x := G.first.get e
  let y := G.second.get e
  let D := component G Finset.univ x
  have edge : linked G x y := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨xx,_,cl⟩ := component_spec G _ (Finset.mem_univ x)
  have yy := cl x xx y (Finset.mem_univ _) edge
  have same : component G Finset.univ y = D := component_eq_of_mem G (Finset.mem_univ x) yy
  have non : D.Nonempty := ⟨x,xx⟩
  let r := firstOr D x
  have root : firstOr D y = r := by simp [r,firstOr,non]
  have ok := alternate_valid G (component_connected G Finset.univ x) (Vector.replicate n [true,false])
    (firstOr_mem non x) (by decide : true ≠ false) (by simp [Vector.get])
    (by obtain ⟨b,h⟩ := bp; exact ⟨b,fun a _ z _ => h a (Finset.mem_univ _) z (Finset.mem_univ _)⟩)
  have diff := ok.2 x xx y yy edge
  change (partition G).get x ≠ (partition G).get y
  have get (z) : (partition G).get z = decide (z ∈ (spread G (component G Finset.univ z) n
      {firstOr (component G Finset.univ z) z} ∅).1) := by simp [partition,Vector.get]
  rw [get,get,same]
  change decide (x ∈ (spread G D n {r} ∅).1) ≠ decide (y ∈ (spread G D n {firstOr D y} ∅).1)
  rw [root]
  simpa [alternate,Vector.get,D,r] using diff

def endpointMax (G : Multi n m) (e : Fin m) :=
  max (star G (G.first.get e)).card (star G (G.second.get e)).card

theorem bip_demand (G : Multi n m) (s : Vector Bool n) (e : Fin m) (b : Bool) :
    (fibre (side G (Vector.replicate m true) s b) Finset.univ e).card ≤ endpointMax G e := by
  apply (Finset.card_le_card (fibre_part G _ s b e (by simp [Vector.get]))).trans
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
  unfold port endpointMax
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

def solve (bip : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) :=
  (decode (table G V)).bind fun v =>
    let K := trim G E v
    let edges := if bip then BKWTheoremThree.solve (bipartite G (Vector.replicate m true) (partition G)) K
      else BKWShannon.solve G K
    edges.map fun w => (v,w)

theorem corollary_5_1 (G : Multi n m) (V : Input n C) (E : Input m C)
    (bp : ∃ b, twoColor G Finset.univ b) (hv : BKWVertexPaint.sufficient G Finset.univ V)
    (hc : componentCondition G V) (he : ∀ e, endpointMax G e + 2 ≤ (E.get e).toFinset.card) :
    ∃ w, solve true G V E = some w ∧ totalLegal G V E w := by
  obtain ⟨v,eq,ok⟩ := decode_valid G V _ (vertex_correct G V hv hc)
  let F := Vector.replicate m true
  let s := partition G
  let B := bipartite G F s
  obtain ⟨w,ew,mem,pr⟩ := BKWTheoremThree.theorem_3 B (trim G E v) (by
    intro e
    apply (max_le (bip_demand G s e false) (bip_demand G s e true)).trans
    have := trim_card G E v e
    have := he e
    omega)
  refine ⟨(v,w),by simpa only [solve,eq,Option.bind_some,if_true] using congrArg (Option.map (Prod.mk v)) ew,?_⟩
  apply assemble G V E v w ok
  exact ⟨mem,fun e f adj => pr e (Finset.mem_univ _) f (Finset.mem_univ _)
    (bip_adj G F s (partition_correct G bp) (by simp [F,Vector.get]) (by simp [F,Vector.get]) adj)⟩

theorem corollary_5_2 (G : Multi n m) (V : Input n C) (E : Input m C)
    (hv : BKWVertexPaint.sufficient G Finset.univ V) (hc : componentCondition G V)
    (he : ∀ e, edgeBound G e + 2 ≤ (E.get e).toFinset.card) :
    ∃ w, solve false G V E = some w ∧ totalLegal G V E w := by
  obtain ⟨v,eq,ok⟩ := decode_valid G V _ (vertex_correct G V hv hc)
  obtain ⟨w,ew,pr⟩ := theorem_4 G (trim G E v) (by intro e; have := trim_card G E v e; have := he e; omega)
  exact ⟨(v,w),by simp [solve,eq,ew],assemble G V E v w ok pr⟩

theorem neighbor_degree (G : Multi n m) (S : Nodes n) (x) : (nbr G S x).card ≤ (star G x).card := by
  let other := fun e => if G.first.get e = x then G.second.get e else G.first.get e
  apply (Finset.card_le_card (t := (star G x).image other) ?_).trans Finset.card_image_le
  intro y hy
  obtain ⟨e,h | h⟩ := (Finset.mem_filter.mp hy).2
  · exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h.1.symm⟩,by simp [other,h.1,h.2]⟩
  · have ne := G.distinct e
    rw [h.2] at ne
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h.2.symm⟩,by simpa only [other,if_neg ne] using h.1⟩

theorem uniform_vertices (G : Multi n m) (V : Input n C) (h : ∀ x, maxDegree G < (pal V x).card) :
    BKWVertexPaint.sufficient G Finset.univ V ∧ componentCondition G V := by
  have lt (S) (x) := (neighbor_degree G S x).trans_lt ((Finset.le_sup (f := fun z => (star G z).card)
    (Finset.mem_univ x)).trans_lt (h x))
  exact ⟨fun x _ => (lt _ x).le,fun x => Or.inl ⟨x,(component_spec G _ (Finset.mem_univ x)).1,lt _ x⟩⟩

theorem bipartite_uniform (G : Multi n m) (V : Input n C) (E : Input m C) (bp : ∃ b, twoColor G Finset.univ b)
    (hv : ∀ x, maxDegree G + 2 ≤ (pal V x).card) (he : ∀ e, maxDegree G + 2 ≤ (E.get e).toFinset.card) :
    ∃ w, solve true G V E = some w ∧ totalLegal G V E w := by
  obtain ⟨v,c⟩ := uniform_vertices G V (fun x => by have := hv x; omega)
  apply corollary_5_1 G V E bp v c
  intro e
  exact (Nat.add_le_add_right (max_le (Finset.le_sup (f := fun z => (star G z).card) (Finset.mem_univ _))
    (Finset.le_sup (f := fun z => (star G z).card) (Finset.mem_univ _))) 2).trans (he e)

theorem shannon_uniform (G : Multi n m) (V : Input n C) (E : Input m C)
    (hv : ∀ x, 3 * maxDegree G / 2 + 2 ≤ (pal V x).card) (he : ∀ e, 3 * maxDegree G / 2 + 2 ≤ (E.get e).toFinset.card) :
    ∃ w, solve false G V E = some w ∧ totalLegal G V E w := by
  obtain ⟨v,c⟩ := uniform_vertices G V (fun x => by have := hv x; omega)
  apply corollary_5_2 G V E v c
  intro e
  have d (z) : (star G z).card ≤ maxDegree G := Finset.le_sup (f := fun z => (star G z).card) (Finset.mem_univ z)
  have := d (G.first.get e)
  have := d (G.second.get e)
  apply le_trans _ (he e)
  simp only [edgeBound]
  omega

end MathPapers.Combinatorics.BKWTotalColoring
