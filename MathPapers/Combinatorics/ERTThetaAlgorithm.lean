import MathPapers.Combinatorics.ERTPathAlgorithm

/-! Complete two-list theta coloring, returning all choices on the three paths. -/
namespace MathPapers.Combinatorics.ERTThetaAlgorithm

open ERTPathLists ERTThetaPairs ERTPathAlgorithm
variable {C : Type*}

structure Certificate where
  start : Bool
  finish : Bool
  firstArm : List Bool
  secondArm : List Bool
  spine : List Bool
  deriving DecidableEq, Repr

def valid (P Q A B : Palette C) (ts : List (Palette C)) (c : Certificate) :=
  witness P [A] Q c.start c.finish c.firstArm ∧ witness P [B] Q c.start c.finish c.secondArm ∧
    witness P ts Q c.start c.finish c.spine

def prefer {α : Type*} (x y : Option α) := match x with | none => y | some a => some a

theorem prefer_some {α : Type*} (x y : Option α) (a : α) (h : prefer x y = some a) :
    x=some a ∨ y=some a := by cases x <;> simp_all [prefer]

theorem prefer_exists {α : Type*} {x y : Option α} (h : (∃ z, x=some z) ∨ ∃ z, y=some z) :
    ∃ z, prefer x y = some z := by cases x <;> simp_all [prefer]

def read (i j : Bool) (a b s : Bank) : Option Certificate :=
  match result a i, result b i, result s i with
  | some l, some r, some t => some ⟨i,j,l,r,t⟩
  | _,_,_ => none

def fixed [DecidableEq C] (P Q A B : Palette C) (ts : List (Palette C)) (j : Bool) :
    Option Certificate × ℕ :=
  let a := table P [A] Q j
  let b := table P [B] Q j
  let s := table P ts Q j
  (prefer (read false j a b s) (read true j a b s), a.tests+b.tests+s.tests)

def solve [DecidableEq C] (P Q A B : Palette C) (ts : List (Palette C)) : Option Certificate × ℕ :=
  let l := fixed P Q A B ts false
  match l.1 with
  | some cert => (some cert,l.2)
  | none =>
    let r := fixed P Q A B ts true
    (r.1,l.2+r.2)

theorem read_sound [DecidableEq C] (P Q A B : Palette C) (ts : List (Palette C)) (i j : Bool)
    (c : Certificate) (h : read i j (table P [A] Q j) (table P [B] Q j) (table P ts Q j) = some c) :
    valid P Q A B ts c := by
  unfold read at h
  split at h
  · rename_i l r t hl hr ht
    cases h
    exact ⟨table_sound _ _ _ _ _ hl,table_sound _ _ _ _ _ hr,table_sound _ _ _ _ _ ht⟩
  · cases h

theorem fixed_sound [DecidableEq C] (P Q A B : Palette C) (ts : List (Palette C)) (j : Bool)
    (c : Certificate) (h : (fixed P Q A B ts j).1 = some c) : valid P Q A B ts c := by
  obtain left | right := prefer_some _ _ _ h
  · exact read_sound _ _ _ _ _ false _ _ left
  · exact read_sound _ _ _ _ _ true _ _ right

theorem solve_sound [DecidableEq C] (P Q A B : Palette C) (ts : List (Palette C)) (c : Certificate)
    (h : (solve P Q A B ts).1 = some c) : valid P Q A B ts c := by
  cases e : (fixed P Q A B ts false).1 with
  | none => exact fixed_sound _ _ _ _ _ true _ (by simpa [solve,e] using h)
  | some z =>
    have eq : z = c := by simpa [solve,e] using h
    exact eq ▸ fixed_sound _ _ _ _ _ false _ e

theorem fixed_complete [DecidableEq C] (P Q A B : Palette C) (ts : List (Palette C)) (i j : Bool)
    (a : path P [A] Q i j) (b : path P [B] Q i j) (s : path P ts Q i j) :
    ∃ c, (fixed P Q A B ts j).1 = some c := by
  obtain ⟨l,hl⟩ := table_complete _ _ _ _ _ a
  obtain ⟨r,hr⟩ := table_complete _ _ _ _ _ b
  obtain ⟨t,ht⟩ := table_complete _ _ _ _ _ s
  apply prefer_exists
  have found : read i j (table P [A] Q j) (table P [B] Q j) (table P ts Q j) = some ⟨i,j,l,r,t⟩ := by
    simp [read,hl,hr,ht]
  cases i
  · exact Or.inl ⟨_,found⟩
  · exact Or.inr ⟨_,found⟩

theorem solve_complete [DecidableEq C] (P Q A B : Palette C) (ts : List (Palette C))
    (even : (ts.length+1)%2=0) :
    ∃ c, (solve P Q A B ts).1 = some c ∧ valid P Q A B ts c := by
  obtain ⟨i,j,a,b,s⟩ := ends P Q A B ts even
  obtain ⟨c,found⟩ := fixed_complete _ _ _ _ _ _ _ a b s
  have existsResult : ∃ w, (solve P Q A B ts).1 = some w := by
    cases h : (fixed P Q A B ts false).1 with
    | some w => exact ⟨w,by simp [solve,h]⟩
    | none =>
      cases j
      · simp [h] at found
      · exact ⟨c,by simp [solve,h,found]⟩
  obtain ⟨w,h⟩ := existsResult
  exact ⟨w,h,solve_sound _ _ _ _ _ w h⟩

theorem fixed_tests [DecidableEq C] (P Q A B : Palette C) (ts : List (Palette C)) (j : Bool) :
    (fixed P Q A B ts j).2 ≤ 4*ts.length+14 := by
  have a := table_tests P Q [A] j
  have b := table_tests P Q [B] j
  have s := table_tests P Q ts j
  change _ ≤ 6 at a b
  change (table P [A] Q j).tests + (table P [B] Q j).tests + (table P ts Q j).tests ≤ _
  omega

theorem solve_tests [DecidableEq C] (P Q A B : Palette C) (ts : List (Palette C)) :
    (solve P Q A B ts).2 ≤ 8*ts.length+28 := by
  have a := fixed_tests P Q A B ts false
  have b := fixed_tests P Q A B ts true
  cases e : (fixed P Q A B ts false).1 <;> simp only [solve,e] <;> omega

end MathPapers.Combinatorics.ERTThetaAlgorithm
