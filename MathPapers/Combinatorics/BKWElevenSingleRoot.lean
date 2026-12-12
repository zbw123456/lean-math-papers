import MathPapers.Combinatorics.BKWElevenEasyReduction

/-! Reserve the central row colour outside a tight five-colour edge list. -/
namespace MathPapers.Combinatorics.BKWElevenSingleRoot
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWElevenCubicFinish
set_option maxHeartbeats 1300000
set_option Elab.async false

abbrev Obj := Item 11 20
variable (G : Multi 11 20) (root skip : Obj)

def trim (L : Obj → List ℕ) (c : ℕ) (x : Obj) := if x=root then [c] else L x

theorem choose (L : Obj → List ℕ) (h : 6≤(L root).toFinset.card) :
    ∃ c ∈ L root, c ∉ L skip ∨ 6≤(L skip).toFinset.card := by
  by_cases high : 6≤(L skip).toFinset.card
  · obtain ⟨c,m⟩ := card_pos.mp (show 0<(L root).toFinset.card by omega)
    exact ⟨c,List.mem_toFinset.mp m,Or.inr high⟩
  have notsub : ¬ (L root).toFinset ⊆ (L skip).toFinset := fun sub => high (h.trans (card_le_card sub))
  obtain ⟨c,yes,no⟩ := not_subset.mp notsub
  exact ⟨c,List.mem_toFinset.mp yes,Or.inl (fun eq => no (List.mem_toFinset.mpr eq))⟩

theorem singleton (x : Obj) (irr : ¬conflict G x x) (L : Obj → List ℕ) (c : ℕ)
    (mem : c∈L x) : valid G L {x} (table (fun _ => some c)) := by
  constructor
  · intro y hy
    rw [mem_singleton] at hy
    subst y
    exact ⟨_,mem,lookup ..⟩
  · intro y hy z hz
    rw [mem_singleton] at hy hz
    subst y z
    exact fun h => (irr h).elim


def seed (root : Obj) (a b d : Fin 20) : Active 11 20 :=
  insert (.inr d) (insert (.inr b) (insert (.inr a) {root}))

def ready (H : Multi 11 20) (S : Active 11 20) (e : Fin 20) :=
  Sum.inr e ∉ S ∧ (neighbors H S (.inr e)).card < 5

instance (H : Multi 11 20) (S : Active 11 20) (e : Fin 20) : Decidable (ready H S e) := by
  unfold ready
  infer_instance

theorem start (L : Obj → List ℕ) (c : ℕ) (a b d : Fin 20)
    (room : ∀ e, 5≤(L (.inr e)).toFinset.card)
    (irr : ¬ conflict G root root) (vert : ∀ e : Fin 20, Sum.inr e≠root)
    (ok1 : ready G {root} a) (ok2 : ready G (insert (.inr a) {root}) b)
    (ok3 : ready G (insert (.inr b) (insert (.inr a) {root})) d) :
    ∃ w, valid G (trim root L c) (seed root a b d) w := by
  have he (e) : 5≤(trim root L c (.inr e)).toFinset.card := by
    rw [trim,if_neg (vert e)]
    exact room e
  have one := singleton G root irr (trim root L c) c (by simp [trim])
  have two := BKWSevenPaint.extend G _ _ _ _ one ok1.1 (ok1.2.trans_le (he a))
  have three := BKWSevenPaint.extend G _ _ _ _ two ok2.1 (ok2.2.trans_le (he b))
  exact ⟨_,BKWSevenPaint.extend G _ _ _ _ three ok3.1 (ok3.2.trans_le (he d))⟩

theorem last (L : Obj → List ℕ) (c : ℕ) (m : c∈L root)
    (guard : c∉L skip ∨ 6≤(L skip).toFinset.card) (room : 5≤(L skip).toFinset.card)
    (S : Active 11 20) (w : Table 11 20 ℕ) (ok : valid G (trim root L c) S w)
    (irr : ¬conflict G skip skip) (fresh : skip∉S) (touches : root∈neighbors G S skip)
    (bound : (neighbors G S skip).card≤5) : ∃ t, valid G L (S∪{skip}) t := by
  have old : valid G L S w := by
    refine ⟨?_,ok.2⟩
    intro x hx
    obtain ⟨a,ma,e⟩ := ok.1 x hx
    refine ⟨a,?_,e⟩
    by_cases h : x=root
    · subst x
      simp [trim] at ma
      exact ma.symm ▸ m
    · simpa [trim,h] using ma
  have seen_c : c∈seen G S w skip := by
    obtain ⟨a,ma,e⟩ := ok.1 root (mem_filter.mp touches).1
    simp [trim] at ma
    exact mem_biUnion.mpr ⟨root,touches,by simp [e,ma]⟩
  have notsub : ¬ (L skip).toFinset ⊆ seen G S w skip := by
    intro sub
    have cap := (seen_le G S w skip).trans bound
    rcases guard with no|big
    · have eq := eq_of_subset_of_card_le sub (cap.trans room)
      rw [← eq] at seen_c
      exact no (List.mem_toFinset.mp seen_c)
    · have := card_le_card sub
      omega
  obtain ⟨a,ha,na⟩ := not_subset.mp notsub
  have good := singleton G skip irr (free G L S w) a
    (List.mem_filter.mpr ⟨List.mem_toFinset.mp ha,decide_eq_true na⟩)
  exact merge G L S {skip} w _ (by simpa using fresh) old good

end MathPapers.Combinatorics.BKWElevenSingleRoot
