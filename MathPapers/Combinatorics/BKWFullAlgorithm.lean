import MathPapers.Combinatorics.BKWCoreAlgorithm
import MathPapers.Combinatorics.BKWCutSearch

/-! Recursion along zero- and one-edge cuts. Both recursive arguments
are materialised on compact vertex and edge tables. -/
namespace MathPapers.Combinatorics.BKWFullAlgorithm
open BKWMatchingInterface BKWCut BKWInducedTotal BKWSixRemainder BKWCutSearch BKWBridgeGlue
variable {n m : ℕ}

def combine (G : Multi n m) (D : ℕ) (s : Fin n → Bool)
    (left : Option (Colors (vertices (shore s false)).length (ids (delete G (shore s false))).length (budget D)))
    (right : Option (Colors (vertices (shore s true)).length (ids (delete G (shore s true))).length (budget D))) :=
  left.bind fun l => right.bind fun r => BKWPaletteJoin.join G s
    (fun b => if b then liftRows G (shore s true) ⟨0,by unfold budget; omega⟩ r
      else liftRows G (shore s false) ⟨0,by unfold budget; omega⟩ l)

def run (d : Decision) (D : ℕ) (two : 2 ≤ D) : ℕ → {i j : ℕ} → (G : Multi i j) → Option (Colors i j (budget D))
  | 0,_,_,_ => none
  | fuel+1,_,_,G =>
    match cuts G with
    | none => BKWCoreAlgorithm.solve d G D two
    | some T =>
      let s := side T
      let l := run d D two fuel (induced G (shore s false))
      let r := run d D two fuel (induced G (shore s true))
      combine G D s l r

theorem run_correct (d : Decision) (ok : correct d) (D) (two : 2 ≤ D) (fuel : ℕ) (G : Multi n m)
    (room : n < fuel) (bound : ∀ x, (star G x).card ≤ D) : ∃ w, run d D two fuel G = some w ∧ ordinary G w := by
  induction fuel generalizing n m with
  | zero => omega
  | succ fuel ih =>
    cases eq : cuts G with
    | none =>
      obtain ⟨con,free⟩ := BKWSixCutsInduction.core G (exhaustive G eq)
      simpa only [run,eq] using BKWCoreAlgorithm.solve_correct d ok G D two bound con free
    | some T =>
      let s := side T
      obtain ⟨both,one⟩ := found G eq
      let half (b : Bool) := induced G (shore s b)
      have good (b : Bool) : ∃ w, run d D two fuel (half b) = some w ∧ ordinary (half b) w := by
        obtain ⟨x,hx⟩ := both (!b)
        have lt := fewer (shore s b) (x := x) (by cases b <;> simp_all [shore,s])
        exact ih (half b) (by omega) (fun z => (degree_le G _ z).trans (bound _))
      obtain ⟨l,hl,pl⟩ := good false
      obtain ⟨r,hr,pr⟩ := good true
      let base : Fin (budget D) := ⟨0,by unfold budget; omega⟩
      let W := fun (b : Bool) => if b then liftRows G (shore s true) base r else liftRows G (shore s false) base l
      have legal (b : Bool) : locally G (shore s b) (W b) := by
        cases b
        · exact lift_correct G _ base pl
        · exact lift_correct G _ base pr
      obtain ⟨w,hw,pw⟩ := BKWPaletteJoin.join_correct G s W legal (by unfold budget; omega)
        (fun x => by have := bound x; unfold budget; omega) both one
      refine ⟨w,?_,pw⟩
      simp only [run,eq]
      change combine G D s (run d D two fuel (half false)) (run d D two fuel (half true)) = some w
      rw [hl,hr]; exact hw

def color (d : Decision) (G : Multi n m) (two : 2 ≤ BKWShannon.maxDegree G) :=
  run d _ two (n+1) G

theorem algorithm_correct (d : Decision) (ok : correct d) (G : Multi n m) (two : 2 ≤ BKWShannon.maxDegree G) :
    ∃ w, color d G two = some w ∧ ordinary G w :=
  run_correct d ok _ two _ G (by omega) (fun x => Finset.le_sup (f := fun z => (star G z).card) (Finset.mem_univ x))

end MathPapers.Combinatorics.BKWFullAlgorithm
