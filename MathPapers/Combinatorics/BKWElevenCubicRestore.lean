import MathPapers.Combinatorics.BKWElevenCubicCounts

/-! Precolour the edges at the easy columns by restriction of a BKW
edge colouring. Recolour the retained edges and vertices together. -/
namespace MathPapers.Combinatorics.BKWElevenCubicRestore
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWCoreSets BKWCoreInduced BKWSevenBatch
open BKWNineRestriction BKWBalancedOrder BKWTwoHighShore BKWShorePrecolor
open BKWElevenCubicProfile BKWElevenCubicCounts BKWElevenCubicFinish
variable {n m : ℕ}

theorem first (G : Multi n m) (S : Nodes n) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (V : Input n ℕ) (E : Input m ℕ)
    (he : ∀ e, 4≤(E.get e).toFinset.card) : ∃ w, valid G (lists V E) (firstStage G S) w := by
  have d (x) := (BKWSectionSeven.degree_le_max G x).trans cap
  obtain ⟨u,_,hm,hp⟩ := local_edges G E ⟨s,bp⟩ (fun e =>
    (max_le (d _) (d _)).trans ((by decide : 3≤4).trans (he e)))
  let w := table (fun i : Item n m => Sum.elim (fun _ => none) (fun e => some (u.get e)) i)
  refine ⟨w,?_,?_⟩
  · intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact ⟨_,hm e,lookup ..⟩
  · intro i hi j hj
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    obtain ⟨f,_,rfl⟩ := mem_image.mp hj
    intro rel same
    simp only [w,lookup,Sum.elim_inr,Option.some.injEq] at same
    exact rel.1 (hp _ _ rel.2 same)

theorem filtered (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ok : admits (induced G (keep G s)) (s ∘ embed (keep G s)))
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, 5≤(V.get x).toFinset.card)
    (he : ∀ e, 4≤(E.get e).toFinset.card) (w : Table n m ℕ) :
    ∃ t, valid G (free G (lists V E) (firstStage G (keep G s)) w) (active G (keep G s)) t := by
  let S := keep G s
  let H := induced G S
  let L := lists V E
  let A := firstStage G S
  let F := free G L A w
  let V' : Input n ℕ := Vector.ofFn (fun x => F (.inl x))
  let E' : Input m ℕ := Vector.ofFn (fun e => F (.inr e))
  have vroom (x) : (if (s ∘ embed S) x then 5 else (star H x).card+2) ≤
      ((takeInput S V').get x).toFinset.card := by
    simp only [take_get,V',BKWRegularize.row_get]
    have a : 5≤(F (.inl (embed S x))).toFinset.card + (spent G S (embed S x)).card :=
      (hv _).trans ((free_card G L A w (.inl (embed S x))).trans (Nat.add_le_add_left (v_cost G S _) _))
    split
    · rename_i h
      rw [right_zero G s bp (member S x) h] at a
      exact a
    · have eq := BKWElevenCubicCounts.split G S x
      have := (BKWSectionSeven.degree_le_max G (embed S x)).trans cap
      unfold H
      omega
  have eroom (e) : (star H (preEnd H (s ∘ embed S) e)).card+1 ≤
      ((takeInput (rows G S) E').get e).toFinset.card := by
    simp only [take_get,E',BKWRegularize.row_get]
    let i := embed (rows G S) e
    let x := preEnd H (s ∘ embed S) e
    have eq : preEnd G s i=embed S x := by simp [x,i,H,preEnd,apply_ite (embed S)]
    have a : 4≤(F (.inr i)).toFinset.card + (spent G S (preEnd G s i)).card :=
      (he i).trans ((free_card G L A w (.inr i)).trans
        (Nat.add_le_add_left (e_cost G s bp i (member (rows G S) e)) _))
    rw [eq] at a
    have sum : (spent G S (embed S x)).card + (star H x).card = (star G (embed S x)).card :=
      BKWElevenCubicCounts.split G S x
    have := (BKWSectionSeven.degree_le_max G (embed S x)).trans cap
    change (star H x).card+1≤(F (.inr i)).toFinset.card
    omega
  obtain ⟨⟨a,b⟩,done'⟩ := ok (takeInput S V') (takeInput (rows G S) E') vroom eroom
  have eq : lists V' E'=F := by funext i; cases i <;> simp [lists,V',E',BKWRegularize.row_get]
  exact ⟨_,eq ▸ seed_valid G S V' E' a b done'⟩

theorem reduce (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (cap : maxDegree G≤3) (ok : admits (induced G (keep G s)) (s ∘ embed (keep G s))) :
    mixedChoosable G 5 4 := by
  intro V E hv he
  let S := keep G s
  obtain ⟨w,old⟩ := first G S s bp cap V E he
  obtain ⟨t,new⟩ := filtered G s bp cap ok V E hv he w
  have dis : Disjoint (firstStage G S) (active G S) := by
    apply disjoint_left.mpr
    intro i hi
    obtain ⟨e,h,rfl⟩ := mem_image.mp hi
    exact fun present => mem_compl.mp h (inr_mem_disjSum.mp present)
  obtain ⟨u,valid'⟩ := merge G (lists V E) _ _ w t dis old new
  apply fill_vertices G V E _ u valid'
  · intro e
    by_cases h : e∈rows G S
    · exact mem_union_right _ (inr_mem_disjSum.mpr h)
    · exact mem_union_left _ ((mem_tags ..).mpr (mem_compl.mpr h))
  · intro x out
    have no : x∉S := fun h => out (mem_union_right _ ((vertex_active ..).mpr h))
    have right : s x=true := by cases h : s x; exact (no (left_kept G s h)).elim; rfl
    have low : ¬3≤(star G x).card := fun h =>
      no (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,right⟩,h⟩))
    have := hv x
    omega

end MathPapers.Combinatorics.BKWElevenCubicRestore
