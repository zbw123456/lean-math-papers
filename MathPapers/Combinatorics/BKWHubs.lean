import MathPapers.Combinatorics.BKWHubsVertices

/-! Extend arbitrary prescribed vertex colours on one shore. -/
namespace MathPapers.Combinatorics.BKWHubs
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWSectionSeven
open BKWTotalColoring BKWDecomposition BKWSectionSevenQuestions
open BKWHubsBalance BKWHubsLight BKWHubsVertices
open MZNCompleteBipartite (edgeStage residual residual_count residual_mem extend_edges)
variable {n m : ℕ} {C : Type*} [DecidableEq C]
set_option Elab.async false
set_option maxHeartbeats 650000

def reserved (G : Multi n m) (H : Nodes n) (c : Fin n → C) (e : Fin m) :=
  if G.first.get e ∈ H then some (c (G.first.get e)) else
  if G.second.get e ∈ H then some (c (G.second.get e)) else none

def protect (G : Multi n m) (H : Nodes n) (c : Fin n → C) (E : Input m C) : Input m C :=
  Vector.ofFn fun e => (E.get e).filter fun a => decide (some a≠reserved G H c e)

def need (G : Multi n m) (H : Nodes n) (c : Fin n → C) (E : Input m C) (e : Fin m) :=
  endpointMax G e + if reserved G H c e ∈ (E.get e).map some then 1 else 0

def solve (G : Multi n m) (H : Nodes n) (c : Fin n → C) (V : Input n C) (E : Input m C) := do
  let w ← edgeStage G (protect G H c E)
  let v ← decode (BKWHubsVertices.paint G H c (residual G V w))
  return (v,w)

omit [DecidableEq C] in
theorem reserved_eq (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (H : Nodes n) (centres : mono s b H) (c : Fin n → C) (e : Fin m)
    (x : Fin n) (hx : x∈H) (h : incident G x e) : reserved G H c e=some (c x) := by
  rcases h with rfl|rfl
  · simp [reserved,hx]
  · have ne := bp (G.first.get e) (mem_univ _) (G.second.get e) (mem_univ _) ⟨e,.inl ⟨rfl,rfl⟩⟩
    have out : G.first.get e ∉ H := fun h => ne ((centres _ h).trans (centres _ hx).symm)
    simp [reserved,hx,out]

theorem mem (G : Multi n m) (H : Nodes n) (c : Fin n → C) (E : Input m C) (e a) :
    a∈(protect G H c E).get e ↔ a∈E.get e ∧ some a≠reserved G H c e := by
  simp [protect,BKWRegularize.row_get]

theorem budget (G : Multi n m) (H : Nodes n) (c : Fin n → C) (E : Input m C) (e)
    (room : need G H c E e≤(E.get e).toFinset.card) :
    endpointMax G e≤((protect G H c E).get e).toFinset.card := by
  unfold need at room
  split at room
  · rename_i h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
    have key : ((protect G H c E).get e).toFinset=(E.get e).toFinset.erase v := by
      ext a
      simp only [List.mem_toFinset,mem,mem_erase,← eq,ne_eq,Option.some.injEq,and_comm]
    rw [key,card_erase_of_mem (List.mem_toFinset.mpr hv)]
    omega
  · rename_i h
    have key : ((protect G H c E).get e).toFinset=(E.get e).toFinset := by
      ext a
      rw [List.mem_toFinset,List.mem_toFinset,mem]
      exact ⟨And.left,fun ha => ⟨ha,fun same => h (List.mem_map.mpr ⟨a,ha,same⟩)⟩⟩
    rw [key]
    exact room

theorem solve_correct (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (H : Nodes n) (centres : mono s b H) (bound : shape G H) (ok : clear G H)
    (c : Fin n → C) (V : Input n C) (E : Input m C)
    (hc : ∀ z∈H, c z∈V.get z) (hv : ∀ x, x∉H → maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ e, need G H c E e≤(E.get e).toFinset.card) :
    ∃ t, solve G H c V E=some t ∧ totalLegal G V E t ∧ ∀ z∈H, t.1.get z=c z := by
  obtain ⟨w,out,hw,proper⟩ := BKWShorePrecolor.local_edges G (protect G H c E)
    ⟨s,bp⟩ (fun e => budget G H c E e (he e))
  have edge : coloring G E w := ⟨fun e => ((mem G H c E e _).mp (hw e)).1,proper⟩
  have kept (z) (hz : z∈H) : c z ∈ (residual G V w).get z := by
    refine (residual_mem ..).mpr ⟨hc z hz,?_⟩
    intro used
    obtain ⟨e,inc,same⟩ := mem_image.mp used
    apply ((mem G H c E e _).mp (hw e)).2
    rw [same,reserved_eq G s bp b H centres c e z hz (mem_filter.mp inc).2]
  have good := paint_ok G s bp b H centres bound ok c _ kept
    (fun x hx => (hv x hx).trans (residual_count G V w x))
  obtain ⟨v,pick,hv'⟩ := decode_valid G _ _ good
  refine ⟨(v,w),by simp [solve,out,pick],extend_edges G V E v w edge hv',?_⟩
  obtain ⟨u,dec,get⟩ := BKWTheoremSeven.decode_full (a:=BKWHubsVertices.paint G H c (residual G V w))
    (fun x => by
      obtain ⟨a,_,h⟩ := List.mem_map.mp (good.1 x (mem_univ _))
      exact ⟨a,h.symm⟩)
  have eq := Option.some.inj (pick.symm.trans dec)
  subst u
  intro z hz
  have pickz := get z
  rw [BKWHubsVertices.paint,BKWVertexPaint.merge_get,if_pos hz] at pickz
  simpa [BKWRegularize.row_get] using pickz.symm

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (H : Nodes n) (centres : mono s b H) (bound : shape G H) (ok : clear G H) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  have pos (x) : ∃ c, c∈V.get x := by
    obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0<maxDegree G+2) (hv x))
    exact ⟨c,List.mem_toFinset.mp hc⟩
  choose c hc using pos
  have cap (e) : need G H c E e≤(E.get e).toFinset.card := by
    have deg : endpointMax G e≤maxDegree G := max_le (degree_le_max G _) (degree_le_max G _)
    unfold need
    split <;> have := he e <;> omega
  obtain ⟨t,_,legal,_⟩ := solve_correct G s bp b H centres bound ok c V E
    (fun z _ => hc z) (fun x _ => hv x) cap
  exact ⟨t,legal⟩

theorem light_hubs (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (b : Bool) (H : Nodes n) (centres : mono s b H) (bound : shape G H) (low : light G H) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  mixed G s bp b H centres bound (light_clear G H low)

end MathPapers.Combinatorics.BKWHubs
