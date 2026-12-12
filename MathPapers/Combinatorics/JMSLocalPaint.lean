import MathPapers.Combinatorics.JMSLocalEnumerate

/-! A computable form of the local paste lemma, with an explicit table value. -/
namespace MathPapers.Combinatorics.JMSLocalPaint
open Finset BKWCut BKWSevenPaint JMSLocalEnumerate
variable {n m : ℕ}

def Fits (G : Multi n m) (L : Item n m → List ℕ) (D : Active n m) (w : Table n m ℕ)
    (f : Item n m → ℕ) :=
  (∀ i ∈ D, f i ∈ (free G L Dᶜ w i).toFinset) ∧
  ∀ i ∈ D, ∀ j ∈ D, conflict G i j → f i ≠ f j

instance (G : Multi n m) (L : Item n m → List ℕ) (D : Active n m) (w : Table n m ℕ)
    (f : Item n m → ℕ) : Decidable (Fits G L D w f) := by unfold Fits; infer_instance

def paint (D : Active n m) (w : Table n m ℕ) (f : Item n m → ℕ) :=
  table fun i => if i ∈ D then some (f i) else entry w i

theorem paint_ok (G : Multi n m) (L : Item n m → List ℕ) (D : Active n m) (w : Table n m ℕ)
    (ok : valid G L Dᶜ w) (f : Item n m → ℕ) (fits : Fits G L D w f) :
    valid G L univ (paint D w f) := by
  obtain ⟨supply,proper⟩ := fits
  let v := table fun i => if i ∈ D then some (f i) else entry w i
  change valid G L univ v
  have new {i} (h : i ∈ D) : entry v i = some (f i) := by simp [v,lookup,h]
  have old {i} (h : i ∉ D) : entry v i = entry w i := by simp [v,lookup,h]
  have cross {i j} (a : i ∈ D) (b : j ∉ D) (link : conflict G i j) : entry v i ≠ entry v j := by
    rw [new a,old b]
    intro eq
    have mem := supply i a
    rw [free_set] at mem
    exact (mem_sdiff.mp mem).2 (mem_biUnion.mpr
      ⟨j,mem_filter.mpr ⟨mem_compl.mpr b,link⟩,by simp [←eq]⟩)
  constructor
  · intro i _
    by_cases h : i ∈ D
    · have mem := supply i h
      rw [free_set] at mem
      exact ⟨_,List.mem_toFinset.mp (mem_sdiff.mp mem).1,new h⟩
    rw [old h]
    exact ok.1 _ (mem_compl.mpr h)
  · intro i _ j _ link
    by_cases a : i ∈ D
    · by_cases b : j ∈ D
      · rw [new a,new b]
        exact fun eq => proper i a j b link (Option.some.inj eq)
      exact cross a b link
    by_cases b : j ∈ D
    · exact (cross b a (flip_conflict G link)).symm
    rw [old a,old b]
    exact ok.2 _ (mem_compl.mpr a) _ (mem_compl.mpr b) link

def pick (G : Multi n m) (L : Item n m → List ℕ) (D : Active n m) (w : Table n m ℕ) :=
  (JMSLocalEnumerate.all L (indices D)).find? (fun f => decide (Fits G L D w f))

theorem success (G : Multi n m) (L : Item n m → List ℕ) (D : Active n m) (w : Table n m ℕ)
    (feasible : ∃ f, Fits G L D w f) : ∃ f, pick G L D w = some f := by
  obtain ⟨f,mem,sep⟩ := feasible
  have supply (i) (hi : i ∈ indices D) : f i ∈ L i := by
    have h := mem i ((mem_indices D i).mp hi)
    rw [free_set] at h
    exact List.mem_toFinset.mp (mem_sdiff.mp h).1
  obtain ⟨g,hg,eq⟩ := cover L (indices D) f supply
  have same (i) (hi : i ∈ D) := eq i ((mem_indices D i).mpr hi)
  have ok : Fits G L D w g := by
    constructor
    · intro i hi
      rw [same i hi]
      exact mem i hi
    · intro i hi j hj link
      rw [same i hi,same j hj]
      exact sep i hi j hj link
  cases h : pick G L D w with
  | none => exact (List.find?_eq_none.mp h g hg (decide_eq_true ok)).elim
  | some a => exact ⟨a,rfl⟩

theorem correct (G : Multi n m) (L : Item n m → List ℕ) (D : Active n m) (w : Table n m ℕ)
    (ok : valid G L Dᶜ w) {f} (found : pick G L D w = some f) :
    valid G L univ (paint D w f) := by
  have good := List.find?_some found
  exact paint_ok G L D w ok f (of_decide_eq_true good)

end MathPapers.Combinatorics.JMSLocalPaint
