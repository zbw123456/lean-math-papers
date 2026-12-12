import MathPapers.Combinatorics.BKWPaletteSolver
import MathPapers.Combinatorics.BKWPaletteWork

/-! Trim first, then encode just the retained colours. Equality comparisons
and graph adjacency queries have unit cost. The colour type need not be
inhabited. -/
namespace MathPapers.Combinatorics.BKWPaletteCost
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWTrimRows BKWColorLabels
open BKWTrimSearch BKWPaletteWork
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def overhead (slots labels : ℕ) := 8*(slots+labels+1)+slots*(labels+4)

def solve (G : Multi n m) (kv ke : ℕ) (V : Input n C) (E : Input m C) :
    Option (Vector C n × Vector C m) × ℕ :=
  let v := prepare kv V
  let e := prepare ke E
  let vr := v.map Row.colors
  let er := e.map Row.colors
  let S := support vr ++ support er
  let u := labeled S vr
  let f := labeled S er
  let trial := execute G kv ke (u.map Prod.fst) (f.map Prod.fst)
  (trial.answer.bind (BKWPaletteSolver.recover S),
    ((∑ i,(v.get i).cost)+(∑ i,(e.get i).cost)) + ((∑ i,(u.get i).2)+(∑ i,(f.get i).2)) +
    trial.cost+overhead (n+m) S.length)

theorem answer (G : Multi n m) (kv ke : ℕ) (V : Input n C) (E : Input m C) :
    (solve G kv ke V E).1 = BKWPaletteSolver.run (fun U F => (execute G kv ke U F).answer)
      (table kv V) (table ke E) := by
  simp [solve,BKWPaletteSolver.run,prepared_colors,colors]

theorem trim_cost (k : ℕ) (V : Input n C) : ∑ i,((prepare k V).get i).cost=charge k V := by
  simp [prepare,charge,BKWRegularize.row_get]

theorem combined (x y kv ke : ℕ) :
    x*(kv+3)+y*(ke+3) ≤ (x+y)*(max kv ke+3) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_left ..) _))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_right ..) _))

def parameter (slots k : ℕ) :=
  let z := slots*k
  3*slots+z*(z+3)+z*(k+3)+searchBound slots k+overhead slots z

theorem linear_input (G : Multi n m) (kv ke : ℕ) (V : Input n C) (E : Input m C) :
    (solve G kv ke V E).2 ≤ parameter (n+m) (max kv ke)+(entries V+entries E)*(max kv ke+3) := by
  let vr := table kv V
  let er := table ke E
  let S := support vr ++ support er
  let k := max kv ke
  let z := (n+m)*k
  have cap : entries vr+entries er ≤ z := by
    apply (Nat.add_le_add (trimmed_entries kv V) (trimmed_entries ke E)).trans
    dsimp [z]
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left ..)) (Nat.mul_le_mul_left _ (le_max_right ..))
  have sz : S.length=entries vr+entries er := by simp [S,support_length]
  have pool : S.length ≤ z := sz ▸ cap
  have first := Nat.add_le_add (linear kv V) (linear ke E)
  have first_bound := combined (entries V) (entries E) kv ke
  have encodeCost := Nat.add_le_add (cost S vr) (cost S er)
  have enc := Nat.mul_le_mul cap (Nat.add_le_add_right pool 3)
  rw [Nat.add_mul] at enc
  have search := time G kv ke (encode S vr) (encode S er)
  simp only [encoded_entries] at search
  have inner := (combined (entries vr) (entries er) kv ke).trans (Nat.mul_le_mul_right (k+3) cap)
  have fixed : overhead (n+m) S.length ≤ overhead (n+m) z := by
    unfold overhead
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  simp only [solve,prepared_colors,colors,trim_cost]
  change charge kv V+charge ke E+((∑ i,((labeled S vr).get i).2)+(∑ i,((labeled S er).get i).2))+
    (execute G kv ke (encode S vr) (encode S er)).cost+overhead (n+m) S.length ≤ _
  change _ ≤ 3*(n+m)+z*(z+3)+z*(k+3)+searchBound (n+m) k+overhead (n+m) z+(entries V+entries E)*(k+3)
  change _ ≤ (entries V+entries E)*(k+3) at first_bound
  change _ ≤ n+entries vr*(kv+3)+(m+entries er*(ke+3))+searchBound (n+m) k at search
  omega

end MathPapers.Combinatorics.BKWPaletteCost
