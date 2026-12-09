import MathPapers.Combinatorics.BKWSixLeaves
import MathPapers.Combinatorics.BKWSixCompletion

/-! Colouring along the two-factor construction. Low vertices use their
missing edge colour, high vertices use a disjoint interval. -/
namespace MathPapers.Combinatorics.BKWSixFactorColor
open BKWCut BKWRegularize BKWSixSubgraph BKWSixLeaves BKWSixRemainder
variable {n m : ℕ}

def lowCode {D : ℕ} (h : 2 ≤ D) (b : Bool) : Fin (budget D) :=
  ⟨b.toNat,by have a : b.toNat ≤ 1 := by cases b <;> decide
              unfold budget; omega⟩

theorem low_val {D : ℕ} (h : 2 ≤ D) (b) : (lowCode h b).val < 2 := by change b.toNat < 2; cases b <;> decide

theorem low_inj {D : ℕ} (h : 2 ≤ D) : Function.Injective (lowCode h) := by
  intro a b eq
  have := congrArg Fin.val eq
  cases a <;> cases b <;> trivial

def highCode {D : ℕ} (_h : 2 ≤ D) (c : Fin (budget D-2)) : Fin (budget D) :=
  ⟨2+c.val,by have := c.isLt; unfold budget at *; omega⟩

def vertexRows (G : Multi n m) {D} (h : 2 ≤ D) (S : Edges m) (q : Vector Bool m)
    (a : Fin n → Fin (budget D-2)) :=
  Vector.ofFn fun x => if degree G S x ≤ 1 then lowCode h (missing G S q x) else highCode h (a x)

def fromEdges (G : Multi n m) {D} (h : 2 ≤ D) (S : Edges m) (q : Vector Bool m) (a : Fin n → Fin (budget D-2)) :=
  finish G D (BKWSixLeaves.mask S) (vertexRows G h S q a) (Vector.ofFn (lowCode h ∘ q.get))

def highProper (G : Multi n m) {D} (S : Edges m) (a : Fin n → Fin (budget D-2)) :=
  ∀ e, 2 ≤ degree G S (G.first.get e) → 2 ≤ degree G S (G.second.get e) → a (G.first.get e) ≠ a (G.second.get e)

theorem fromEdges_correct (G : Multi n m) {D} (h : 2 ≤ D) (bound : ∀ x, (star G x).card ≤ D)
    {S : Edges m} (ok : admissible G S) (use : useful G S) (mx : ∀ e ∉ S, ¬admissible G (insert e S))
    {q} (pr : BKWSixLeaves.proper G S q) {a} (ap : highProper G (D := D) S a) :
    ∃ w, fromEdges G h S q a = some w ∧ ordinary G w := by
  have diff (b c) : lowCode h b ≠ highCode h c := by
    intro eq
    have := low_val h b
    rw [eq] at this
    change 2+c.val < 2 at this
    omega
  apply finish_correct G D bound
  · intro x; rw [part_degree]; exact use.1 x
  · intro x; rw [part_degree,vertexRows,row_get]
    split <;> rename_i z
    · exact fun a => False.elim (Nat.not_le_of_lt (low_val h _) a)
    · omega
  · intro e; simp only [vertexRows,row_get]
    split <;> rename_i x <;> split <;> rename_i y
    · exact fun eq => leaf_separation G ok use mx pr e x y (low_inj h eq)
    · exact diff _ _
    · exact (diff _ _).symm
    · intro eq
      have := congrArg Fin.val eq
      exact ap e (by omega) (by omega) (Fin.ext (Nat.add_left_cancel this))
  · intro e _; simp only [row_get,Function.comp_apply]; exact low_val h _
  · intro e f he hf adj eq
    exact pr e ((mask_mem ..).mp he) f ((mask_mem ..).mp hf) adj (low_inj h (by simpa only [row_get,Function.comp_apply] using eq))
  · intro e he; have mem := (mask_mem ..).mp he
    have endpt (x) (inc : incident G x e) : lowCode h (q.get e) ≠ (vertexRows G h S q a).get x := by
      simp only [vertexRows,row_get]; split
      · exact fun eq => missing_diff G S q (by assumption) mem inc (low_inj h eq.symm)
      · exact diff _ _
    simpa only [row_get,Function.comp_apply] using And.intro (endpt _ (Or.inl rfl)) (endpt _ (Or.inr rfl))

def fromFactor (G : Multi n m) {D} (h : 2 ≤ D) (T : Vector Bool m) (a : Edges m → Fin n → Fin (budget D-2)) :=
  let S := subgraph G T
  (edgeColors G S).bind fun q => fromEdges G h S q (a S)

theorem fromFactor_correct (G : Multi n m) {D} (h : 2 ≤ D) (bound : ∀ x, (star G x).card ≤ D)
    {T} (fac : BKWTuttePorts.factor G T) {a} (ap : highProper G (D := D) (subgraph G T) (a (subgraph G T))) :
    ∃ w, fromFactor G h T a = some w ∧ ordinary G w := by
  obtain ⟨ok,use,mx⟩ := subgraph_correct G T fac
  obtain ⟨q,hq,pq⟩ := edgeColors_correct G _ ok
  obtain ⟨w,hw,pr⟩ := fromEdges_correct G h bound ok use mx pq ap
  exact ⟨w,by simpa only [fromFactor,hq,Option.bind_some] using hw,pr⟩

def highSide (G : Multi n m) (S : Edges m) (x : Fin n) : Fin (budget 2-2) :=
  ⟨(computedSide G S x).toNat,by cases computedSide G S x <;> decide⟩

theorem degree_two_factor (G : Multi n m) (reg : ∀ x, (star G x).card = 2) :
    ∃ w, fromFactor G (D := 2) (by decide) (Vector.replicate m true) (highSide G) = some w ∧ ordinary G w := by
  let T := Vector.replicate m true
  let S := subgraph G T
  have fac : BKWTuttePorts.factor G T := by intro x; simpa [part,T,Vector.get] using reg x
  obtain ⟨ok,_,_⟩ := subgraph_correct G T fac
  apply fromFactor_correct G (by decide) (fun x => (reg x).le) fac
  intro e dx _
  have mem : e ∈ S := by
    by_contra miss
    have lt := spare G (S := S) (T := Finset.univ) (Finset.subset_univ _) (Finset.mem_univ e) miss
      (Or.inl rfl : incident G (G.first.get e) e) (show degree G Finset.univ _ ≤ 2 from (reg _).le)
    change 2 ≤ degree G S (G.first.get e) at dx
    omega
  have diff := computedSide_correct G S ok.2 e mem
  intro eq
  have val := congrArg Fin.val eq
  change (computedSide G S (G.first.get e)).toNat = (computedSide G S (G.second.get e)).toNat at val
  cases a : computedSide G S (G.first.get e) <;> cases b : computedSide G S (G.second.get e) <;> simp_all

def degreeTwo (G : Multi n m) :=
  let d := BKWSixCompletion.deficit G 2
  let H := BKWSixCompletion.complete G d
  (fromFactor H (D := 2) (by decide) (Vector.replicate _ true) (highSide H)).map (BKWSixCompletion.restrictColor d)

theorem degree_two (G : Multi n m) (bound : ∀ x, (star G x).card ≤ 2) :
    ∃ w, degreeTwo G = some w ∧ ordinary G w := by
  obtain ⟨w,eq,pr⟩ := degree_two_factor _ (BKWSixCompletion.complete_regular G 2 bound)
  exact ⟨_,by simp [degreeTwo,eq],BKWSixCompletion.restrict_correct G _ pr⟩

end MathPapers.Combinatorics.BKWSixFactorColor
