import MathPapers.Combinatorics.BKWSixCutsInduction
import MathPapers.Combinatorics.BKWCubicBlock

/-! Ordinary total colouring at maximum degree two and above, including the
cubic Brooks exception. The two-factor existence proof uses Tutte's theorem. -/
namespace MathPapers.Combinatorics.BKWTheoremSix
open BKWCut BKWRegularize BKWSixRemainder BKWInducedTotal BKWVertexGraph BKWSixCompletion
open BKWCubicBlock BKWVertexPaint BKWVertexTheorem BKWTotalColoring BKWSixBoundary BKWSixFactorColor
variable {n m : ℕ}

def cyclicColors (G : Multi 4 m) : Colors 4 m 5 :=
  (Vector.ofFn (fun x => ⟨(2*x.val)%5,Nat.mod_lt _ (by decide)⟩),
   Vector.ofFn (fun e => ⟨((G.first.get e).val+(G.second.get e).val)%5,Nat.mod_lt _ (by decide)⟩))

theorem cyclic_correct (G : Multi 4 m) (bound : ∀ x, (star G x).card ≤ 3) (reg : ∀ x, (nbr G Finset.univ x).card = 3) :
    ordinary G (cyclicColors G) := by
  let v := (cyclicColors G).1
  let p := (cyclicColors G).2
  have node (x) : (v.get x).val = (2*x.val)%5 := congrArg Fin.val (row_get ..)
  have edge (e) : (p.get e).val = ((G.first.get e).val+(G.second.get e).val)%5 := congrArg Fin.val (row_get ..)
  have distinct (e) : (G.first.get e).val ≠ (G.second.get e).val := fun eq => G.distinct e (Fin.ext eq)
  have ev (e z) (inc : incident G z e) : (p.get e).val = (z.val+(other G z e).val)%5 := by
    rcases inc with rfl | rfl
    · simp [edge,other]
    · simp [edge,other,G.distinct e,Nat.add_comm]
  refine ⟨fun e h => ?_,fun e f adj eq => ?_,fun e => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have eq := congrArg Fin.val h
    change (v.get _).val = (v.get _).val at eq
    rw [node,node] at eq
    have := distinct e; have := (G.first.get e).isLt; have := (G.second.get e).isLt; omega
  · obtain ⟨z,ze,zf⟩ : ∃ z, incident G z e ∧ incident G z f := adj.elim (fun h => ⟨_,Or.inl rfl,h⟩) (fun h => ⟨_,Or.inr rfl,h⟩)
    apply injection G bound reg z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ze⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zf⟩)
    apply Fin.ext
    have same := congrArg Fin.val eq
    change (p.get e).val = (p.get f).val at same
    rw [ev e z ze,ev f z zf] at same
    have := (other G z e).isLt; have := (other G z f).isLt; omega
  all_goals
    have eq := congrArg Fin.val h
    change (p.get e).val = (v.get _).val at eq
    rw [node,edge] at eq
    have := distinct e; have := (G.first.get e).isLt; have := (G.second.get e).isLt; omega

def duplicate (v : Fin n → Fin 3) : Fin (n+n) → Fin 3 :=
  Fin.addCases v (fun x => v x+1)

theorem duplicate_proper (G : Multi n m) (d : Fin n → ℕ) {v : Fin n → Fin 3}
    (ok : ∀ e, v (G.first.get e) ≠ v (G.second.get e)) (S) : highProper (complete G d) (D := 3) S (duplicate v) := by
  intro e _ _
  refine Fin.addCases (fun f => ?_) (fun t => ?_) e
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) f
    · simpa only [duplicate,complete,endsAt,row_get,left,Fin.addCases_left] using ok i
    · simpa only [duplicate,complete,endsAt,row_get,right,Fin.addCases_left,Fin.addCases_right,add_left_inj,ne_eq] using ok i
  · simp only [duplicate,complete,endsAt,row_get,left,right,Fin.addCases_right,Fin.addCases_left,Function.comp_apply]
    have der (c : Fin 3) : c ≠ c+1 := by decide +revert
    exact der _

theorem cubic_core (G : Multi n m) (bound : ∀ x, (star G x).card ≤ 3) (con : connected G Finset.univ)
    (free : ∀ b, crossing G b ≠ 1) : ∃ w : Colors n m (budget 3), ordinary G w := by
  classical
  by_cases inhabited : Nonempty (Fin n)
  · let L := palette n 3
    have sz (x : Fin n) : (pal L x).card = 3 := palette_card x
    have le (x) := (neighbor_degree G Finset.univ x).trans (bound x)
    have suff : sufficient G Finset.univ L := fun x _ => (sz x).symm ▸ le x
    by_cases q : qualifies G Finset.univ L
    · obtain ⟨v,_,vp⟩ := decode_valid G L _ (theorem_5 G con L suff q)
      let d := deficit G 3
      obtain ⟨T,fac⟩ := BKWRegularBridge.two_factor_completion G 3 (by decide) bound con free
      have reg := complete_regular G 3 bound
      have vv (e) := vp.2 _ _ (show linked G (G.first.get e) (G.second.get e) from ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
      obtain ⟨w,_,pw⟩ := fromFactor_correct (complete G d) (D := 3) (by decide) (fun x => (reg x).le)
        fac (a := fun _ => duplicate v.get) (duplicate_proper G d vv _)
      exact ⟨_,restrict_correct G d pw⟩
    · have reg (x) : (nbr G Finset.univ x).card = 3 := by
        have no : ¬ (nbr G Finset.univ x).card < (pal L x).card := fun h => q (Or.inl ⟨x,Finset.mem_univ _,h⟩)
        rw [sz] at no; have := le x; omega
      obtain ⟨x⟩ := inhabited
      have rb := robust_of_bridgeless G bound con free
      have blk : block G Finset.univ Finset.univ := ⟨Finset.Subset.rfl,rb,fun _ a b _ => Finset.Subset.antisymm b a⟩
      have noOdd : ¬oddCycle G Finset.univ := fun h => by have := h.1 x (Finset.mem_univ _); have := reg x; omega
      have cl : clique G Finset.univ := Classical.byContradiction (fun nc => q (Or.inr ⟨_,blk,nc,noOdd⟩))
      obtain rfl := four_vertices G cl reg x
      exact ⟨_,cyclic_correct G bound reg⟩
  · have no (x : Fin n) : False := inhabited ⟨x⟩
    exact ⟨(Vector.ofFn (fun x => (no x).elim), Vector.ofFn (fun e => (no (G.first.get e)).elim)),
      fun e => (no (G.first.get e)).elim,fun e => (no (G.first.get e)).elim,fun e => (no (G.first.get e)).elim⟩

theorem degree_three (G : Multi n m) (bound : ∀ x, (star G x).card ≤ 3) :
    ∃ w : Colors n m 5, ordinary G w := BKWSixCutsInduction.reduce 3 (by decide) cubic_core G bound

theorem bounded (G : Multi n m) (D : ℕ) (two : 2 ≤ D) (bound : ∀ x, (star G x).card ≤ D) :
    ∃ w : Colors n m (budget D), ordinary G w := by
  by_cases eq : D = 2
  · subst D; obtain ⟨w,_,ok⟩ := degree_two G bound; exact ⟨w,ok⟩
  by_cases eq : D = 3
  · subst D; exact degree_three G bound
  exact BKWSixCutsInduction.at_least_four G D (by omega) bound

theorem theorem_6 (G : Multi n m) (two : 2 ≤ BKWShannon.maxDegree G) :
    ∃ w : Colors n m (3 * BKWShannon.maxDegree G / 2 + 1), ordinary G w :=
  bounded G _ two (fun x => Finset.le_sup (f := fun z => (star G z).card) (Finset.mem_univ x))

end MathPapers.Combinatorics.BKWTheoremSix
