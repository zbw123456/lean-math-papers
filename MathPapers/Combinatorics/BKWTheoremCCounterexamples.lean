import MathPapers.Combinatorics.BKWCompleteBipartite
import MathPapers.Combinatorics.BKWCounterPalettes
import MathPapers.Combinatorics.BKWSectionSevenQuestions

/-! The two obstructions in the paragraph after BKW Theorem C, p. 202. -/
namespace MathPapers.Combinatorics.BKWTheoremCCounterexamples

open Finset BKWCut BKWVariableLists BKWTotalColoring BKWSevenChoice BKWCompleteBipartite
open BKWCounterPalettes BKWSectionSevenQuestions BKWShannon BKWVertexGraph
variable {d n m : ℕ}

theorem avoids_incident {G : Multi n m} {V : Input n ℕ} {E : Input m ℕ} {w}
    (ok : totalLegal G V E w) {x e} (he : e ∈ star G x) : w.2.get e ≠ w.1.get x := by
  rcases (mem_filter.mp he).2 with rfl | rfl
  · exact (ok.2.2 e).1
  · exact (ok.2.2 e).2

theorem star_saturates {V : Input (d+d) ℕ} {w} (ok : totalLegal (graph d d) V (palette (d*d) d) w)
    (x : Fin (d+d)) : (star (graph d d) x).image w.2.get = range d := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨e,_,rfl⟩ := mem_image.mp hz
    simpa [palette,Vector.get] using ok.2.1.1 e
  · rw [card_range,card_image_of_injOn (star_injection _ ok.2.1 x),degree]

theorem outside_base {V : Input (d+d) ℕ} {w} (ok : totalLegal (graph d d) V (palette (d*d) d) w)
    (x : Fin (d+d)) : w.1.get x ∉ range d := by
  intro hx
  rw [← star_saturates ok x] at hx
  obtain ⟨e,he,hc⟩ := mem_image.mp hx
  exact avoids_incident ok he hc

theorem mixed_impossible (c : ℕ) :
    ¬ ∃ w, totalLegal (graph (side c) (side c)) (vertices c) (palette (side c * side c) (side c)) w := by
  classical
  rintro ⟨w,ok⟩
  let d := side c
  have pick (i : Fin d) (x : Fin (d+d)) (listEq : (vertices c).get x = row c i) :
      ∃ z ∈ extra c i, d + z = w.1.get x := by
    have mem := ok.1.1 x
    rw [listEq] at mem
    rcases List.mem_append.mp mem with base | add
    · exact False.elim (outside_base ok x (mem_range.mpr (List.mem_range.mp base)))
    · exact List.mem_map.mp add
  let A := (univ : Finset (Fin d)).image fun i => w.1.get (left d i) - d
  obtain ⟨i,inA | out⟩ := monochromatic_row c A
  · obtain ⟨z,hz,eq⟩ := pick i (right d i) (vertices_right c i)
    obtain ⟨k,_,sub⟩ := mem_image.mp (inA (List.mem_toFinset.mpr hz))
    have low : d ≤ w.1.get (left d k) := Nat.le_of_not_gt (fun h => outside_base ok _ (mem_range.mpr h))
    change w.1.get (left d k) - d = z at sub
    apply ok.1.2 _ _ (cross_linked k i)
    change w.1.get (left d k) = w.1.get (right d i)
    omega
  · obtain ⟨z,hz,eq⟩ := pick i (left d i) (vertices_left c i)
    exact Finset.disjoint_left.mp out (List.mem_toFinset.mpr hz)
      (mem_image.mpr ⟨i,mem_univ _,by omega⟩)

/-- Exact list sizes, the actual maximum degree, and both shores are explicit. -/
theorem fixed_constant_witness (c : ℕ) :
    let d := side c
    let G := graph d d
    2 ≤ d ∧ maxDegree G = d ∧ (∃ s, twoColor G univ s) ∧
      (∀ x, ((vertices c).get x).toFinset.card = d+c) ∧
      (∀ e : Fin (d*d), ((palette (d*d) d).get e).toFinset.card = d) ∧
      ¬ mixedChoosable G (maxDegree G+c) (maxDegree G) := by
  dsimp only
  refine ⟨le_max_left ..,maximum _,bipartite ..,vertex_size c,fun e => ?_,?_⟩
  · rw [palette_get,card_range]
  · rw [maximum]
    intro all
    exact mixed_impossible c (all (vertices c) (palette _ _) (fun x => (vertex_size c x).ge)
      (fun e => by rw [palette_get,card_range]))

theorem no_fixed_constant : ¬ ∃ c : ℕ, ∀ {n m} (G : Multi n m), 2 ≤ maxDegree G →
    (∃ s, twoColor G univ s) → mixedChoosable G (maxDegree G+c) (maxDegree G) := by
  rintro ⟨c,all⟩
  obtain ⟨two,deg,bp,_,_,bad⟩ := fixed_constant_witness c
  exact bad (all _ (two.trans_eq deg.symm) bp)

/-- With d+1 common colours, the d edges at x use every colour except its own. -/
theorem star_missing_one {w} (ok : totalLegal (graph d d) (palette (d+d) (d+1)) (palette (d*d) (d+1)) w)
    (x : Fin (d+d)) : (star (graph d d) x).image w.2.get = (range (d+1)).erase (w.1.get x) := by
  have mem : w.1.get x ∈ range (d+1) := by simpa [palette,Vector.get] using ok.1.1 x
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨avoids_incident ok he,by simpa [palette,Vector.get] using ok.2.1.1 e⟩
  · rw [card_erase_of_mem mem,card_range,card_image_of_injOn (star_injection _ ok.2.1 x),degree]
    omega

theorem uniform_impossible (d : ℕ) (positive : 0 < d) :
    ¬ ∃ w, totalLegal (graph d d) (palette (d+d) (d+1)) (palette (d*d) (d+1)) w := by
  classical
  rintro ⟨w,ok⟩
  let i₀ : Fin d := ⟨0,positive⟩
  let z := w.1.get (left d i₀)
  have hz : z ∈ range (d+1) := by simpa [z,palette,Vector.get] using ok.1.1 (left d i₀)
  have hits (j : Fin d) : ∃ i : Fin d, w.2.get (edge i j) = z := by
    have h := mem_erase.mpr ⟨ok.1.2 _ _ (cross_linked i₀ j),hz⟩
    rw [← star_missing_one ok (right d j)] at h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    rw [right_star] at he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨i,eq⟩
  choose f hf using hits
  have inj : Function.Injective f := by
    intro j k same
    have e := ok.2.1.2 (edge (f j) j) (edge (f k) k)
      (Or.inl (Or.inl (by simp only [first_edge,same]))) ((hf j).trans (hf k).symm)
    exact congrArg Prod.snd (finProdFinEquiv.injective e)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj i₀
  have bad := (ok.2.2 (edge (f j) j)).1
  rw [first_edge,hj] at bad
  exact bad (by simpa only [hj] using hf j)

theorem uniform_failure (d : ℕ) (positive : 0 < d) :
    ¬ totalChoosable (graph d d) (maxDegree (graph d d)+1) := by
  rw [maximum]
  intro all
  exact uniform_impossible d positive (all (palette _ _) (palette _ _)
    (fun x => by rw [palette_get,card_range]) (fun e => by rw [palette_get,card_range]))

end MathPapers.Combinatorics.BKWTheoremCCounterexamples
