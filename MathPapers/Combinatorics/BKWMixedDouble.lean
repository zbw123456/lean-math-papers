import MathPapers.Combinatorics.BKWMixedDeficit

/-! Simultaneous regularisation by two oppositely coloured copies. -/
namespace MathPapers.Combinatorics.BKWMixedDouble
open Finset BKWCut BKWNineRestriction BKWRegularize BKWMixedDeficit BKWShannon
  BKWThresholdDrop BKWVertexGraph
variable {n m : ℕ}

def labels (G : Multi n m) (D : ℕ) (r : Vector (Fin n) m) (s : Fin n → Fin (n+n)) :
    Fin ((m+m)+size (slots G D)) → Fin (n+n) :=
  Fin.addCases (Fin.addCases (fun e => left n (r.get e)) (fun e => right n (r.get e)))
    (fun i => s (source G D i))

def graph (G : Multi n m) (D : ℕ) : Multi (n+n) ((m+m)+size (slots G D)) :=
  ⟨Vector.ofFn (labels G D G.first (left n)),Vector.ofFn (labels G D G.second (right n)),by
    intro e
    refine Fin.addCases (fun i => ?_) (fun i => ?_) e
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simpa only [row_get,labels,Fin.addCases_left,Fin.addCases_right,ne_eq,same_left,same_right] using G.distinct j
    · simpa only [row_get,labels,Fin.addCases_right] using sides_ne (source G D i) (source G D i)⟩

theorem left_count (G : Multi n m) (D : ℕ) (x) :
    (star (graph G D) (left n x)).card = (star G x).card + missing G D x := by
  change weight _ = weight _ + _
  rw [weight_split,weight_split (a := m) (b := m)]
  simp only [incident,graph,row_get,labels,Fin.addCases_left,Fin.addCases_right,same_left,same_right,sides_ne,
    (fun v w => Ne.symm (sides_ne v w)),false_or,or_false,or_self,BKWMixedDeficit.count]
  simp [weight,incident]; rfl

theorem right_count (G : Multi n m) (D : ℕ) (x) :
    (star (graph G D) (right n x)).card = (star G x).card + missing G D x := by
  change weight _ = weight _ + _
  rw [weight_split,weight_split (a := m) (b := m)]
  simp only [incident,graph,row_get,labels,Fin.addCases_left,Fin.addCases_right,same_left,same_right,sides_ne,
    (fun v w => Ne.symm (sides_ne v w)),false_or,or_false,or_self,BKWMixedDeficit.count]
  simp [weight,incident]; rfl

theorem regular (G : Multi n m) {D} (cap : maxDegree G ≤ D) :
    ∀ x, (star (graph G D) x).card = D := by
  have eq (x) : (star G x).card + missing G D x = D :=
    Nat.add_sub_of_le ((BKWSectionSeven.degree_le_max G x).trans cap)
  exact Fin.addCases (fun x => (left_count ..).trans (eq x)) (fun x => (right_count ..).trans (eq x))

def side (c : Fin n → Bool) : Fin (n+n) → Bool := Fin.addCases c (fun x => !(c x))

theorem crossing (G : Multi n m) (D : ℕ) {c} (part : twoColor G univ c)
    (e) : side c ((graph G D).first.get e) ≠ side c ((graph G D).second.get e) := by
  have line (f) := part (G.first.get f) (mem_univ _) (G.second.get f) (mem_univ _) ⟨f,Or.inl ⟨rfl,rfl⟩⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) e
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [side,graph,row_get,labels,left,right,Fin.addCases_left,Fin.addCases_right] using line j
    · simp only [side,graph,row_get,labels,left,right,Fin.addCases_left,Fin.addCases_right]
      intro h
      have := congrArg Bool.not h
      exact line j (by simpa using this)
  · simp only [side,graph,row_get,labels,left,right,Fin.addCases_left,Fin.addCases_right]; simp

theorem bipartite (G : Multi n m) (D : ℕ) (bp : Bip G) : Bip (graph G D) := by
  obtain ⟨c,h⟩ := bp
  refine ⟨side c,?_⟩
  rintro x _ y _ ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact crossing G D h e
  · exact (crossing G D h e).symm

end MathPapers.Combinatorics.BKWMixedDouble
