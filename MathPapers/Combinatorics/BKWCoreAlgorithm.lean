import MathPapers.Combinatorics.BKWTheoremSix
import MathPapers.Combinatorics.BKWFactorSearch
import MathPapers.Combinatorics.BKWPaletteJoin

/-! Regular completion and the algorithm for pieces having no one-edge cut.
The cyclic five-colour table is tested directly, avoiding a clique-recognition
precondition in the cubic implementation. -/
set_option maxHeartbeats 1500000
namespace MathPapers.Combinatorics.BKWCoreAlgorithm
open BKWMatchingInterface BKWCut BKWRegularize BKWInducedTotal BKWSixRemainder BKWVertexGraph
open BKWSixCompletion BKWSixFactorColor BKWSixEvenColor BKWTotalColoring BKWVertexTheorem BKWCubicBlock
open BKWTheoremSix BKWVertexPaint BKWSixBoundary
variable {n m : ℕ}

def cyclic (G : Multi n m) : Colors n m 5 :=
  (Vector.ofFn (fun x => ⟨(2*x.val)%5,Nat.mod_lt _ (by decide)⟩),
   Vector.ofFn (fun e => ⟨((G.first.get e).val+(G.second.get e).val)%5,Nat.mod_lt _ (by decide)⟩))

theorem qualifies_if_needed (G : Multi n m) (bound : ∀ x, (star G x).card ≤ 3) (con : connected G Finset.univ)
    (free : ∀ b, crossing G b ≠ 1) (need : ¬ ordinary G (cyclic G)) : qualifies G Finset.univ (palette n 3) := by
  classical
  by_contra q
  apply need
  by_cases inhabited : Nonempty (Fin n)
  · have reg (x) : (nbr G Finset.univ x).card = 3 := by
      have no : ¬ (nbr G Finset.univ x).card < (pal (palette n 3) x).card := fun h => q (Or.inl ⟨x,Finset.mem_univ _,h⟩)
      have sz : (pal (palette n 3) x).card = 3 := palette_card x
      have le := (neighbor_degree G Finset.univ x).trans (bound x)
      omega
    obtain ⟨x⟩ := inhabited
    have rb := robust_of_bridgeless G bound con free
    have blk : block G Finset.univ Finset.univ := ⟨Finset.Subset.rfl,rb,fun _ a b _ => Finset.Subset.antisymm b a⟩
    have noOdd : ¬oddCycle G Finset.univ := fun h => by have := h.1 x (Finset.mem_univ _); have := reg x; omega
    have cl : clique G Finset.univ := Classical.byContradiction (fun nc => q (Or.inr ⟨_,blk,nc,noOdd⟩))
    obtain rfl := four_vertices G cl reg x
    exact cyclic_correct G bound reg
  · have no (e : Fin m) : False := inhabited ⟨G.first.get e⟩
    exact ⟨fun e => (no e).elim,fun e => (no e).elim,fun e => (no e).elim⟩

def cubic (d : Decision) (G : Multi n m) : Option (Colors n m 5) :=
  if ordinary G (cyclic G) then some (cyclic G) else
  let f := deficit G 3
  let H := complete G f
  (BKWVariableLists.decode (table G (palette n 3))).bind fun v =>
    (fromFactor H (D := 3) (by decide) (BKWFactorSearch.factor d H) (fun _ => duplicate v.get)).map (restrictColor f)

theorem cubic_correct (d : Decision) (ok : correct d) (G : Multi n m) (bound : ∀ x, (star G x).card ≤ 3)
    (con : connected G Finset.univ) (free : ∀ b, crossing G b ≠ 1) :
    ∃ w, cubic d G = some w ∧ ordinary G w := by
  by_cases good : ordinary G (cyclic G)
  · exact ⟨_,by simp [cubic,good],good⟩
  let f := deficit G 3
  let H := complete G f
  have suff : sufficient G Finset.univ (palette n 3) := by
    intro x _
    change _ ≤ ((palette n 3).get x).toFinset.card
    rw [palette_card]; exact (neighbor_degree G _ x).trans (bound x)
  obtain ⟨v,hv,vp⟩ := decode_valid G _ _ (theorem_5 G con _ suff (qualifies_if_needed G bound con free good))
  have reg := complete_regular G 3 bound
  have fac := BKWFactorSearch.factor_correct d ok H 3 (by decide) reg (BKWRegularBridge.complete_oneBridge G con free f)
  have vv (e) := vp.2 _ _ (show linked G (G.first.get e) (G.second.get e) from ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
  obtain ⟨w,eq,pw⟩ := fromFactor_correct H (D := 3) (by decide) (fun x => (reg x).le)
    fac (a := fun _ => duplicate v.get) (duplicate_proper G f vv _)
  refine ⟨restrictColor f w,?_,restrict_correct G f pw⟩
  have yes : BKWVariableLists.decode (table G (palette n 3)) = some v := hv
  simp only [cubic,if_neg good,yes,Option.bind_some]
  change Option.map (restrictColor f) (fromFactor H (D := 3) (by decide) (BKWFactorSearch.factor d H) (fun _ => duplicate v.get)) = _
  rw [eq]; rfl

def solve (d : Decision) (G : Multi n m) (D : ℕ) (two : 2 ≤ D) : Option (Colors n m (budget D)) :=
  if h : D = 2 then h ▸ degreeTwo G else
  if h : D = 3 then h ▸ cubic d G else
  let f := deficit G D
  let H := complete G f
  (colorFactor H D (by omega) (BKWFactorSearch.factor d H)).map (restrictColor f)

theorem solve_correct (d : Decision) (ok : correct d) (G : Multi n m) (D) (two : 2 ≤ D)
    (bound : ∀ x, (star G x).card ≤ D) (con : connected G Finset.univ) (free : ∀ b, crossing G b ≠ 1) :
    ∃ w, solve d G D two = some w ∧ ordinary G w := by
  by_cases h : D = 2
  · subst D; simpa only [solve,dif_pos rfl] using degree_two G bound
  by_cases k : D = 3
  · subst D; simpa [solve] using cubic_correct d ok G bound con free
  let f := deficit G D
  let H := complete G f
  have reg := complete_regular G D bound
  have fac := BKWFactorSearch.factor_correct d ok H D (by omega) reg (BKWRegularBridge.complete_oneBridge G con free f)
  obtain ⟨w,eq,pr⟩ := colorFactor_correct H D (by omega) (fun x => (reg x).le) fac
  refine ⟨_,?_,restrict_correct G f pr⟩
  simp only [solve,dif_neg h,dif_neg k]
  change Option.map _ (colorFactor H D _ _) = _
  rw [eq]; rfl

end MathPapers.Combinatorics.BKWCoreAlgorithm
