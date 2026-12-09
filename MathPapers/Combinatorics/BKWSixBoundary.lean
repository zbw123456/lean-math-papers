import MathPapers.Combinatorics.BKWSixEvenColor
import MathPapers.Combinatorics.BKWTotalTime

/-! Small palettes, sharp parallel-edge examples, and the complete graph
exception in BKW's proof. All colour indices are ordinary shared colours. -/
namespace MathPapers.Combinatorics.BKWSixBoundary
open BKWCut BKWSixRemainder BKWRegularize BKWTotalColoring BKWVertexGraph BKWVertexPaint BKWVariableLists
variable {n m k : ℕ}

def palette (n k : ℕ) : Input n (Fin k) := Vector.replicate n (List.finRange k)

theorem palette_card (i : Fin n) : ((palette n k).get i).toFinset.card = k := by
  have eq : (List.finRange k).toFinset = Finset.univ := by ext; simp
  simp [palette,Vector.get,eq]

theorem ordinary_of_total (G : Multi n m) {V : Input n (Fin k)} {E : Input m (Fin k)} {w}
    (pr : totalLegal G V E w) : ordinary G w :=
  ⟨fun e => pr.1.2 _ _ ⟨e,Or.inl ⟨rfl,rfl⟩⟩,pr.2.1.2,pr.2.2⟩

def bipColor (G : Multi n m) (D : ℕ) :=
  BKWTotalColoring.solve true G (palette n (budget D)) (palette m (budget D))

theorem bip_correct (G : Multi n m) (D : ℕ) (h : 2 ≤ D) (bound : ∀ x, (star G x).card ≤ D)
    (bip : ∃ b, twoColor G Finset.univ b) : ∃ w, bipColor G D = some w ∧ ordinary G w := by
  have md : BKWShannon.maxDegree G ≤ D := Finset.sup_le (fun x _ => bound x)
  have so : BKWShannon.maxDegree G+2 ≤ budget D := by unfold budget; omega
  obtain ⟨w,eq,pr⟩ := bipartite_uniform G (palette n (budget D)) (palette m (budget D)) bip
    (fun x => (palette_card (k := budget D) x).symm ▸ so) (fun e => (palette_card (k := budget D) e).symm ▸ so)
  exact ⟨w,eq,ordinary_of_total G pr⟩

def parallel (m : ℕ) : Multi 2 m := ⟨Vector.replicate m 0,Vector.replicate m 1,by simp [Vector.get]⟩

theorem parallel_lower {m k : ℕ} (hm : 0 < m) {w : Vector (Fin k) 2 × Vector (Fin k) m}
    (ok : ordinary (parallel m) w) : m+2 ≤ k := by
  have ends (i : Fin m) : w.2.get i ≠ w.1.get 0 ∧ w.2.get i ≠ w.1.get 1 := by
    simpa [parallel,Vector.get] using ok.2.2 i
  have diff : w.1.get 0 ≠ w.1.get 1 := by simpa [parallel,Vector.get] using ok.1 ⟨0,hm⟩
  have inj : Function.Injective w.2.get := by
    intro i j; apply ok.2.1 i j; simp [touch,incident,parallel,Vector.get]
  let used := Finset.univ.image w.2.get
  have absent (v : Fin 2) (h : v = 0 ∨ v = 1) : w.1.get v ∉ used := by
    rintro hit; obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hit
    rcases h with rfl | rfl
    · exact (ends i).1 eq
    · exact (ends i).2 eq
  have le := (insert (w.1.get 0) (insert (w.1.get 1) used)).card_le_univ
  have card : used.card = m := by simp [used,Finset.card_image_of_injective _ inj]
  simp [Finset.card_insert_of_not_mem,absent 0 (Or.inl rfl),absent 1 (Or.inr rfl),diff,card] at le
  omega

def kFour : Multi 4 6 := ⟨#v[0,0,0,1,1,2],#v[1,2,3,2,3,3],by decide⟩

def kFourColors : Vector (Fin 5) 4 × Vector (Fin 5) 6 := (#v[0,2,4,1],#v[1,2,3,3,4,0])

theorem kFour_correct : ordinary kFour kFourColors := by unfold ordinary; decide

end MathPapers.Combinatorics.BKWSixBoundary
