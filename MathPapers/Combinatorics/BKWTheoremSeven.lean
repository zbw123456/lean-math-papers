import MathPapers.Combinatorics.BKWSevenAlgorithm
import MathPapers.Combinatorics.BKWSevenFour

/-! BKW Theorem 7, with the original upper degree parameter (which may exceed
the actual maximum). Both entry points accept raw lists with repetitions. -/
namespace MathPapers.Combinatorics.BKWTheoremSeven
open Finset BKWCut BKWVariableLists BKWSevenPaint BKWSevenState BKWSevenPeel BKWSevenDensity BKWSevenThreshold
open BKWDecomposition BKWTotalColoring
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def start (n m eps : ℕ) : Active n m := if eps=0 then (univ : Finset (Fin m)).image Sum.inr else univ

theorem initial_mode (eps : ℕ) (bit : eps ≤ 1) : mode (start n m eps) eps := by
  intro x hx; by_contra no
  have eq : eps=0 := by omega
  simp [start,eq] at hx

theorem initial_held (G : Multi n m) (eps : ℕ) : held G (start n m eps) := by
  intro e _ _; simp [start]; split <;> simp

theorem initial_fuel (eps : ℕ) : (start n m eps).card ≤ n+m := by simpa [Item,Fintype.card_sum] using (start n m eps).card_le_univ

def tableAlgorithm (sparse : Bool) (G : Multi n m) (L : Item n m → List C) (D k eps : ℕ) :=
  let S := start n m eps
  if sparse then BKWSevenAlgorithm.run G L (D+k) eps (n+m) S
  else if eps=1 ∧ D=k then
    if D=2 then BKWSevenFour.run G L (n+m) S else BKWSevenRegular.fallback G L S eps
  else greedy G L (n+m) S

def edgeAlgorithm (sparse : Bool) (G : Multi n m) (E : Input m C) (D k : ℕ) :=
  decode (tableAlgorithm sparse G (lists (Vector.replicate n []) E) D k 0).2

def totalAlgorithm (sparse : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) (D k : ℕ) := do
  let w := tableAlgorithm sparse G (lists V E) D k 1
  let v ← decode w.1
  let e ← decode w.2
  pure (v,e)

omit [DecidableEq C] in
theorem decode_full {a : Vector (Option C) n} (h : ∀ i, ∃ c, a.get i = some c) :
    ∃ c, decode a=some c ∧ ∀ i, a.get i=some (c.get i) := by
  classical
  let c := Vector.ofFn fun i => (h i).choose
  have eq (i) : a.get i=some (c.get i) := by simpa [c,BKWRegularize.row_get] using (h i).choose_spec
  have same : a=c.map some := by apply Vector.ext; intro i hi; simpa [Vector.get] using eq ⟨i,hi⟩
  exact ⟨c,same ▸ decode_some c,eq⟩

omit [DecidableEq C] in
theorem edge_result (G : Multi n m) (V : Input n C) (E : Input m C) (w : Table n m C) (eps)
    (ok : valid G (lists V E) (start n m eps) w) :
    ∃ c, decode w.2=some c ∧ coloring G E c := by
  have mem (e : Fin m) : Sum.inr e ∈ start n m eps := by unfold start; split <;> simp
  obtain ⟨c,out,same⟩ := decode_full (a := w.2) (fun e => by obtain ⟨x,_,h⟩ := ok.1 _ (mem e); exact ⟨_,h⟩)
  refine ⟨c,out,fun e => ?_,fun e f adj eq => ?_⟩
  · obtain ⟨x,hx,h⟩ := ok.1 _ (mem e)
    have same' : x=c.get e := Option.some.inj (h.symm.trans (same e))
    exact same' ▸ hx
  · by_contra ne
    exact (ok.2 _ (mem e) _ (mem f) ⟨ne,adj⟩) (by change w.2.get e=w.2.get f; rw [same,same,eq])

omit [DecidableEq C] in
theorem total_result (G : Multi n m) (V : Input n C) (E : Input m C) (w : Table n m C)
    (ok : valid G (lists V E) (start n m 1) w) :
    ∃ v c, decode w.1=some v ∧ decode w.2=some c ∧ totalLegal G V E (v,c) := by
  have all (t : Item n m) : t ∈ start n m 1 := by simp [start]
  obtain ⟨c,co,edgeOK⟩ := edge_result G V E w 1 ok
  obtain ⟨v,vo,vs⟩ := decode_full (a := w.1) (fun i => by obtain ⟨x,_,h⟩ := ok.1 _ (all (.inl i)); exact ⟨_,h⟩)
  obtain ⟨c',co',cs⟩ := decode_full (a := w.2) (fun i => by obtain ⟨x,_,h⟩ := ok.1 _ (all (.inr i)); exact ⟨_,h⟩)
  have eq := Option.some.inj (co'.symm.trans co); subst c'
  refine ⟨v,c,vo,co,⟨⟨fun i => ?_,fun i j adj eq => ?_⟩,edgeOK,fun e => ?_⟩⟩
  · obtain ⟨x,hx,h⟩ := ok.1 _ (all (.inl i))
    have same : x=v.get i := Option.some.inj (h.symm.trans (vs i))
    exact same ▸ hx
  · exact (ok.2 _ (all (.inl i)) _ (all (.inl j)) adj) (by change w.1.get i=w.1.get j; rw [vs,vs,eq])
  · have inc (x) (i : incident G x e) : c.get e ≠ v.get x := fun eq =>
      (ok.2 _ (all (.inr e)) _ (all (.inl x)) i) (by change w.2.get e=w.1.get x; rw [vs,cs,eq])
    exact ⟨inc _ (Or.inl rfl),inc _ (Or.inr rfl)⟩

theorem degeneracy_table (G : Multi n m) (L : Item n m → List C) {D k eps : ℕ}
    (cap : BKWShannon.maxDegree G ≤ D) (two : 2 ≤ D) (bit : eps ≤ 1)
    (supply : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card) (deg : degenerate G k) :
    valid G L (start n m eps) (tableAlgorithm false G L D k eps) := by
  have pres := initial_held G eps
  have md := initial_mode (n := n) (m := m) eps bit
  simp only [tableAlgorithm,Bool.false_eq_true,if_false]
  split
  · obtain ⟨rfl,rfl⟩ := ‹eps=1 ∧ D=k›
    split
    · rename_i eq; subst D
      exact BKWSevenFour.four_lists G L cap (fun t => supply t (by cases t <;> trivial)) _ _ (initial_fuel _)
    · apply BKWSevenRegular.fallback_correct G L _ bit md pres (fun x => (degree_le G _ x).trans cap)
      intro t ht; have := supply t ht; omega
  · apply greedy_correct G L cap two supply deg _ _ _ md pres (initial_fuel _)
    omega

theorem density_table (G : Multi n m) (L : Item n m → List C) {D k p eps : ℕ}
    (cap : BKWShannon.maxDegree G ≤ D) (pk : 0<k) (hp : 2≤p) (big : k+p ≤ D)
    (bit : eps ≤ 1) (extra : eps=1 → totalAllowed D k p)
    (supply : ∀ t, eligible eps t → D+k-1+eps ≤ (L t).toFinset.card) (mad : madLE G (numerator k p) (q p)) :
    valid G L (start n m eps) (tableAlgorithm true G L D k eps) :=
  BKWSevenAlgorithm.run_correct G L supply pk hp bit extra big cap mad _ _ (initial_mode eps bit) (initial_held G eps) (initial_fuel eps)

theorem edge_of_table (sparse : Bool) (G : Multi n m) (E : Input m C) (D k)
    (ok : valid G (lists (Vector.replicate n []) E) (start n m 0)
      (tableAlgorithm sparse G (lists (Vector.replicate n []) E) D k 0)) :
    ∃ w, edgeAlgorithm sparse G E D k=some w ∧ coloring G E w := edge_result G _ E _ 0 ok

theorem total_of_table (sparse : Bool) (G : Multi n m) (V : Input n C) (E : Input m C) (D k)
    (ok : valid G (lists V E) (start n m 1) (tableAlgorithm sparse G (lists V E) D k 1)) :
    ∃ w, totalAlgorithm sparse G V E D k=some w ∧ totalLegal G V E w := by
  obtain ⟨v,c,vo,co,pr⟩ := total_result G V E _ ok
  exact ⟨(v,c),by simp [totalAlgorithm,vo,co],pr⟩

theorem theorem_7a_edges (G : Multi n m) (E : Input m C) {D k} (cap : BKWShannon.maxDegree G ≤ D)
    (two : 2 ≤ D) (deg : degenerate G k) (supply : ∀ e, D+k-1 ≤ (E.get e).toFinset.card) :
    ∃ w, edgeAlgorithm false G E D k=some w ∧ coloring G E w := by
  apply edge_of_table; apply degeneracy_table G _ cap two (by decide) _ deg
  intro t h; cases t with | inl x => cases h | inr e => exact supply e

theorem theorem_7a_total (G : Multi n m) (V : Input n C) (E : Input m C) {D k} (cap : BKWShannon.maxDegree G ≤ D)
    (two : 2 ≤ D) (deg : degenerate G k) (hv : ∀ x, D+k ≤ (V.get x).toFinset.card)
    (he : ∀ e, D+k ≤ (E.get e).toFinset.card) : ∃ w, totalAlgorithm false G V E D k=some w ∧ totalLegal G V E w := by
  apply total_of_table; apply degeneracy_table G _ cap two (by decide) _ deg
  have eq : D+k-1+1=D+k := by omega
  intro t _; rw [eq]; cases t with | inl x => exact hv x | inr e => exact he e

theorem theorem_7b_edges (G : Multi n m) (E : Input m C) {D k p} (cap : BKWShannon.maxDegree G ≤ D)
    (pk : 0<k) (hp : 2≤p) (big : k+p ≤ D) (mad : madLE G (numerator k p) (q p))
    (size : ∀ e, D+k-1 ≤ (E.get e).toFinset.card) :
    ∃ w, edgeAlgorithm true G E D k=some w ∧ coloring G E w := by
  apply edge_of_table; apply density_table G _ cap pk hp big (by decide) (by intro h; cases h) _ mad
  intro t h; cases t with | inl x => cases h | inr e => exact size e

theorem theorem_7b_total (G : Multi n m) (V : Input n C) (E : Input m C) {D k p} (cap : BKWShannon.maxDegree G ≤ D)
    (pk : 0<k) (hp : 2≤p) (big : k+p ≤ D) (extra : totalAllowed D k p) (mad : madLE G (numerator k p) (q p))
    (hv : ∀ x, D+k ≤ (V.get x).toFinset.card) (he : ∀ e, D+k ≤ (E.get e).toFinset.card) :
    ∃ w, totalAlgorithm true G V E D k=some w ∧ totalLegal G V E w := by
  apply total_of_table; apply density_table G _ cap pk hp big (by decide) (fun _ => extra) _ mad
  have eq : D+k-1+1=D+k := by omega
  intro t _; rw [eq]; cases t with | inl x => exact hv x | inr e => exact he e

end MathPapers.Combinatorics.BKWTheoremSeven
