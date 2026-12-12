import MathPapers.Combinatorics.BKWTwoBankFixed

/-! The zero class of a uniform edge colouring assigns a different
neighbour to each vertex of maximum positive degree on a fixed shore. -/
namespace MathPapers.Combinatorics.BKWTwoBankMatching
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWShannon
open BKWDecomposition BKWSevenChoice BKWSectionSeven
open MZNCompleteBipartite (edgeStage)
variable {n m : ℕ}
set_option Elab.async false
set_option maxHeartbeats 650000

def picked (G : Multi n m) (w : Vector ℕ m) (x : Fin n) :=
  (star G x).filter (fun e => w.get e=0)

def mate (G : Multi n m) (w : Vector ℕ m) (x : Fin n) :=
  if h : (picked G w x).Nonempty then
    let e := (picked G w x).min' h
    if G.first.get e=x then G.second.get e else G.first.get e
  else x

def covers (G : Multi n m) (a : Fin n → Fin n) :=
  ∀ y, (star G y).card=maxDegree G → 0<maxDegree G →
    ∃ x∈nbr G univ y, a x=y

theorem all_colours (G : Multi n m) (w : Vector ℕ m)
    (ok : coloring G (palette m (maxDegree G)) w) (y) (eq : (star G y).card=maxDegree G) :
    (star G y).image w.get=range (maxDegree G) := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    simpa [palette,Vector.get] using ok.1 e
  · rw [card_range,card_image_of_injOn (star_injection _ ok _),eq]

theorem selected (G : Multi n m) (w : Vector ℕ m)
    (ok : coloring G (palette m (maxDegree G)) w) (e x) (inc : incident G x e) (h : w.get e=0) :
    mate G w x = if G.first.get e=x then G.second.get e else G.first.get e := by
  have em : e∈star G x := mem_filter.mpr ⟨mem_univ _,inc⟩
  have p : (picked G w x).Nonempty := ⟨e,mem_filter.mpr ⟨em,h⟩⟩
  have a := mem_filter.mp (min'_mem (picked G w x) p)
  have same := star_injection G ok x a.1 em (a.2.trans h.symm)
  simp [mate,p,same]

theorem coverage (G : Multi n m) (w : Vector ℕ m)
    (ok : coloring G (palette m (maxDegree G)) w) : covers G (mate G w) := by
  intro y eq pos
  have z : 0∈(star G y).image w.get := by rw [all_colours G w ok y eq]; exact mem_range.mpr pos
  obtain ⟨e,he,h⟩ := mem_image.mp z
  rcases (mem_filter.mp he).2 with rfl|rfl
  · refine ⟨G.second.get e,mem_filter.mpr ⟨mem_univ _,⟨e,.inl ⟨rfl,rfl⟩⟩⟩,?_⟩
    rw [selected G w ok e _ (.inr rfl) h,if_neg (G.distinct e)]
  · refine ⟨G.first.get e,mem_filter.mpr ⟨mem_univ _,⟨e,.inr ⟨rfl,rfl⟩⟩⟩,?_⟩
    rw [selected G w ok e _ (.inl rfl) h,if_pos rfl]

theorem matching (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s) :
    ∃ w, edgeStage G (palette m (maxDegree G))=some w ∧ covers G (mate G w) := by
  obtain ⟨w,out,ok⟩ := BKWShorePrecolor.local_edges G (palette m (maxDegree G)) ⟨s,bp⟩
    (fun e => by rw [palette_get,card_range]; exact max_le (degree_le_max G _) (degree_le_max G _))
  exact ⟨w,out,coverage G w ok⟩

end MathPapers.Combinatorics.BKWTwoBankMatching
