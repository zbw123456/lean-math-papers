import MathPapers.Combinatorics.BKWElevenEasyFold

/-! Reserve the central row colour outside a tight five-colour edge list. -/
namespace MathPapers.Combinatorics.BKWElevenEasyAnchor
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWElevenCubicFinish
open BKWElevenFourTables (rep2)
set_option maxHeartbeats 1300000
set_option Elab.async false

abbrev Obj := Item 11 20

def root : Obj := .inl 0

def skip : Obj := .inr 0

def starter : Active 11 20 := insert (.inr 3) (insert (Sum.inr 2 : Obj) ({root} : Active 11 20))

def trim (L : Obj → List ℕ) (c : ℕ) (x : Obj) := if x=root then [c] else L x

theorem choose (L : Obj → List ℕ) (h : 6≤(L root).toFinset.card) :
    ∃ c ∈ L root, c ∉ L skip ∨ 6≤(L skip).toFinset.card := by
  by_cases high : 6≤(L skip).toFinset.card
  · obtain ⟨c,m⟩ := card_pos.mp (show 0<(L root).toFinset.card by omega)
    exact ⟨c,List.mem_toFinset.mp m,Or.inr high⟩
  have notsub : ¬ (L root).toFinset ⊆ (L skip).toFinset := fun sub => high (h.trans (card_le_card sub))
  obtain ⟨c,yes,no⟩ := not_subset.mp notsub
  exact ⟨c,List.mem_toFinset.mp yes,Or.inl (fun eq => no (List.mem_toFinset.mpr eq))⟩

theorem singleton (x : Obj) (irr : ¬conflict rep2 x x) (L : Obj → List ℕ) (c : ℕ)
    (mem : c∈L x) : valid rep2 L {x} (table (fun _ => some c)) := by
  constructor
  · intro y hy
    rw [mem_singleton] at hy
    subst y
    exact ⟨_,mem,lookup ..⟩
  · intro y hy z hz
    rw [mem_singleton] at hy hz
    subst y z
    exact fun h => (irr h).elim

theorem start (L : Obj → List ℕ) (c : ℕ) (room : ∀ e, 5≤(L (.inr e)).toFinset.card) :
    ∃ w, valid rep2 (trim L c) starter w := by
  have one := singleton root (by decide) (trim L c) c (by simp [trim])
  have two := BKWSevenPaint.extend rep2 (trim L c) {root} (.inr 2) _ one (by decide)
    ((by decide : (neighbors rep2 {root} (.inr 2)).card<5).trans_le (by simpa [trim,root] using room 2))
  exact ⟨_,BKWSevenPaint.extend rep2 (trim L c) (insert (Sum.inr 2 : Obj) ({root} : Active 11 20)) (.inr 3) _ two (by decide)
    ((by decide : (neighbors rep2 (insert (Sum.inr 2 : Obj) ({root} : Active 11 20)) (.inr 3)).card<5).trans_le
      (by simpa [trim,root] using room 3))⟩

theorem last (L : Obj → List ℕ) (c : ℕ) (m : c∈L root)
    (guard : c∉L skip ∨ 6≤(L skip).toFinset.card) (room : 5≤(L skip).toFinset.card)
    (S : Active 11 20) (w : Table 11 20 ℕ) (ok : valid rep2 (trim L c) S w)
    (fresh : skip∉S) (touches : root∈neighbors rep2 S skip)
    (bound : (neighbors rep2 S skip).card≤5) : ∃ t, valid rep2 L (S∪{skip}) t := by
  have old : valid rep2 L S w := by
    refine ⟨?_,ok.2⟩
    intro x hx
    obtain ⟨a,ma,e⟩ := ok.1 x hx
    refine ⟨a,?_,e⟩
    by_cases h : x=root
    · subst x
      simp [trim] at ma
      exact ma.symm ▸ m
    · simpa [trim,h] using ma
  have seen_c : c∈seen rep2 S w skip := by
    obtain ⟨a,ma,e⟩ := ok.1 root (mem_filter.mp touches).1
    simp [trim] at ma
    exact mem_biUnion.mpr ⟨root,touches,by simp [e,ma]⟩
  have notsub : ¬ (L skip).toFinset ⊆ seen rep2 S w skip := by
    intro sub
    have cap := (seen_le rep2 S w skip).trans bound
    rcases guard with no|big
    · have eq := eq_of_subset_of_card_le sub (cap.trans room)
      rw [← eq] at seen_c
      exact no (List.mem_toFinset.mp seen_c)
    · have := card_le_card sub
      omega
  obtain ⟨a,ha,na⟩ := not_subset.mp notsub
  have good := singleton skip (by decide) (free rep2 L S w) a
    (List.mem_filter.mpr ⟨List.mem_toFinset.mp ha,decide_eq_true na⟩)
  exact merge rep2 L S {skip} w _ (by simpa using fresh) old good

end MathPapers.Combinatorics.BKWElevenEasyAnchor
