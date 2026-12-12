import MathPapers.Combinatorics.BKWBouquetVertices
import MathPapers.Combinatorics.BKWTheoremSeven

/-! A prescribed central vertex. Only the incident lists that contain
its colour need to lose a colour before Theorem 3 is applied. -/
namespace MathPapers.Combinatorics.BKWBouquet
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWSectionSeven
open BKWTotalColoring BKWDecomposition BKWBouquetVertices BKWSectionSevenQuestions
open MZNCompleteBipartite (edgeStage residual residual_count residual_mem extend_edges)
variable {n m : ℕ} {C : Type*} [DecidableEq C]
set_option Elab.async false
set_option maxHeartbeats 650000

def protect (G : Multi n m) (z : Fin n) (c : C) (E : Input m C) : Input m C :=
  Vector.ofFn fun e => (E.get e).filter fun a => decide (incident G z e → a≠c)

def need (G : Multi n m) (z : Fin n) (c : C) (E : Input m C) (e : Fin m) :=
  endpointMax G e + if incident G z e ∧ c∈E.get e then 1 else 0

def shape (G : Multi n m) (z : Fin n) := ∀ x, x≠z →
  (nbr G univ x).card≤2 ∨ (star G x).card+(nbr G univ x).card≤maxDegree G+1

def solve (G : Multi n m) (z : Fin n) (c : C) (V : Input n C) (E : Input m C) := do
  let w ← edgeStage G (protect G z c E)
  let v ← decode (paint G z c (residual G V w))
  return (v,w)

theorem mem (G : Multi n m) (z : Fin n) (c : C) (E : Input m C) (e a) :
    a∈(protect G z c E).get e ↔ a∈E.get e ∧ (incident G z e → a≠c) := by
  by_cases h : incident G z e <;> simp [h,protect,BKWRegularize.row_get]

theorem budget (G : Multi n m) (z : Fin n) (c : C) (E : Input m C) (e)
    (room : need G z c E e≤(E.get e).toFinset.card) :
    endpointMax G e≤((protect G z c E).get e).toFinset.card := by
  unfold need at room
  split at room
  · rename_i h
    have eq : ((protect G z c E).get e).toFinset=(E.get e).toFinset.erase c := by
      ext a
      simp only [List.mem_toFinset,mem,mem_erase,h.1,true_implies,and_comm]
    rw [eq,card_erase_of_mem (List.mem_toFinset.mpr h.2)]
    omega
  · rename_i h
    have eq : ((protect G z c E).get e).toFinset=(E.get e).toFinset := by
      ext a
      rw [List.mem_toFinset,List.mem_toFinset,mem]
      exact ⟨And.left,fun ha => ⟨ha,fun inc same => h ⟨inc,same ▸ ha⟩⟩⟩
    rw [eq]
    exact room

theorem enough (G : Multi n m) (z : Fin n) (bound : shape G z) (V : Input n C)
    (hv : ∀ x, x≠z → maxDegree G+2≤(V.get x).toFinset.card)
    (w : Vector C m) : sufficientAway G z (residual G V w) := by
  intro x ne
  have a := (hv x ne).trans (residual_count G V w x)
  have b := degree_le_max G x
  unfold BKWVertexPaint.pal
  rcases bound x ne with small|low <;> exact ⟨by omega,fun _ => ⟨by omega,by omega⟩⟩

theorem solve_correct (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (z : Fin n) (nz : exceptional G z) (bound : shape G z) (c : C) (V : Input n C) (E : Input m C)
    (hc : c∈V.get z) (hv : ∀ x, x≠z → maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ e, need G z c E e≤(E.get e).toFinset.card) :
    ∃ t, solve G z c V E=some t ∧ totalLegal G V E t ∧ t.1.get z=c := by
  obtain ⟨w,out,hw,proper⟩ := BKWShorePrecolor.local_edges G (protect G z c E)
    ⟨s,bp⟩ (fun e => budget G z c E e (he e))
  have ok : coloring G E w := ⟨fun e => ((mem G z c E e _).mp (hw e)).1,proper⟩
  have kept : c ∈ (residual G V w).get z := by
    refine (residual_mem ..).mpr ⟨hc,?_⟩
    intro used
    obtain ⟨e,inc,same⟩ := mem_image.mp used
    exact ((mem G z c E e _).mp (hw e)).2 (mem_filter.mp inc).2 same
  have good := paint_ok G s bp z nz c _ kept (enough G z bound V hv w)
  obtain ⟨v,pick,hv'⟩ := decode_valid G _ _ good
  refine ⟨(v,w),by simp [solve,out,pick],extend_edges G V E v w ok hv',?_⟩
  obtain ⟨u,dec,get⟩ := BKWTheoremSeven.decode_full (a:=paint G z c (residual G V w))
    (fun x => by
      obtain ⟨a,_,h⟩ := List.mem_map.mp (good.1 x (mem_univ _))
      exact ⟨a,h.symm⟩)
  have eq := Option.some.inj (pick.symm.trans dec)
  subst u
  have pickz := get z
  rw [BKWBouquetVertices.paint,BKWVertexPaint.merge_get,if_pos (mem_singleton_self z)] at pickz
  simpa [Vector.get] using pickz.symm

theorem mixed (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (z : Fin n) (bound : shape G z) : mixedChoosable G (maxDegree G+2) (maxDegree G+1) := by
  intro V E hv he
  by_cases nz : exceptional G z
  · obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0<maxDegree G+2) (hv z))
    have cap (e) : need G z c E e≤(E.get e).toFinset.card := by
      have deg : endpointMax G e≤maxDegree G := max_le (degree_le_max G _) (degree_le_max G _)
      unfold need
      split <;> have := he e <;> omega
    obtain ⟨t,_,ok,_⟩ := solve_correct G s bp z nz bound c V E (List.mem_toFinset.mp hc) (fun x _ => hv x) cap
    exact ⟨t,ok⟩
  · have eq := not_not.mp nz
    have room (x) : (star G x).card+(nbr G univ x).card≤maxDegree G+2 := by
      by_cases h : x=z
      · subst x
        rw [eq.1,eq.2]
      have := degree_le_max G x
      rcases bound x h with a|a <;> omega
    exact BKWSupportLists.mixed_budget G ⟨s,bp⟩ room V E hv (fun e => (Nat.le_succ _).trans (he e))

theorem bouquet (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (z : Fin n) (low : ∀ x, x≠z → (nbr G univ x).card≤2) :
    mixedChoosable G (maxDegree G+2) (maxDegree G+1) :=
  mixed G s bp z (fun x ne => .inl (low x ne))

end MathPapers.Combinatorics.BKWBouquet
