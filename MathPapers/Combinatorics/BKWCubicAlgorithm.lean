import MathPapers.Combinatorics.BKWCubicEight
import MathPapers.Combinatorics.BKWCubicSearchTime

/-! Executable endpoint-table total colouring with a fixed polynomial cost bound at order at most eight. -/
namespace MathPapers.Combinatorics.BKWCubicAlgorithm
open Finset BKWCut BKWVariableLists BKWTotalColoring BKWVertexGraph BKWSevenPaint
open BKWSectionSevenQuestions BKWShannon BKWRectangleSubgraphs BKWCubicChoiceSearch BKWCubicSearchTime
variable {n m : ℕ}

def index : Item n m ≃ Fin (n+m) := finSumFinEquiv

def raw (V : Input n ℕ) (E : Input m ℕ) (i : Fin (n+m)) : List ℕ := lists V E (index.symm i)

def adj (G : Multi n m) (i j : Fin (n+m)) := decide (conflict G (index.symm i) (index.symm j))

def paint (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) := run (n+m) (raw V E) (adj G)

def decode (c : Fin (n+m) → ℕ) : Vector ℕ n × Vector ℕ m :=
  (Vector.ofFn fun x => c (index (.inl x)),Vector.ofFn fun e => c (index (.inr e)))

def solve (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) := (paint G V E).answer.map decode

theorem decoded (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) (c) (good : legal (raw V E) (adj G) c) :
    totalLegal G V E (decode c) := by
  have mem (i : Item n m) : c (index i) ∈ lists V E i := by simpa [raw] using good.1 (index i)
  have diff (i j : Item n m) (h : conflict G i j) : c (index i) ≠ c (index j) := by
    have ne : index i ≠ index j := fun eq => no_self G i ((index.injective eq) ▸ h)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact good.2 _ _ lt (by simpa [adj] using h)
    · exact (good.2 _ _ gt (by simpa [adj] using flip_conflict G h)).symm
  refine ⟨⟨fun x => ?_,fun x y h => ?_⟩,⟨fun e => ?_,fun e f h eq => ?_⟩,fun e => ⟨?_,?_⟩⟩
  · simpa [decode,BKWRegularize.row_get] using mem (.inl x)
  · simpa [decode,BKWRegularize.row_get] using diff (.inl x) (.inl y) h
  · simpa [decode,BKWRegularize.row_get] using mem (.inr e)
  · by_contra ne
    exact diff (.inr e) (.inr f) ⟨ne,h⟩ (by simpa [decode,BKWRegularize.row_get] using eq)
  · simpa [decode,BKWRegularize.row_get] using diff (.inr e) (.inl _) (Or.inl rfl)
  · simpa [decode,BKWRegularize.row_get] using diff (.inr e) (.inl _) (Or.inr rfl)

theorem solve_of_coloring (G : Multi n m) (V : Input n ℕ) (E : Input m ℕ) {w} (h : totalLegal G V E w) :
    ∃ z, solve G V E=some z ∧ totalLegal G V E z := by
  obtain ⟨v,e⟩ := w
  have hx := BKWCoreInduced.legal_on_items G V E v e h
  let c (i : Fin (n+m)) := (Sum.elim v.get e.get) (index.symm i)
  have good : legal (raw V E) (adj G) c :=
    ⟨fun i => hx.1 _,fun i j _ ok => hx.2 _ _ (of_decide_eq_true ok)⟩
  obtain ⟨d,hd⟩ := complete _ _ _ good
  refine ⟨decode d,?_,decoded G V E d (found _ _ _ hd)⟩
  simp [solve,paint,hd]

theorem solve_correct (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤8)
    (V : Input n ℕ) (E : Input m ℕ) (hv : ∀ x, maxDegree G+2≤(V.get x).toFinset.card)
    (he : ∀ e, maxDegree G+1≤(E.get e).toFinset.card) : ∃ z, solve G V E=some z ∧ totalLegal G V E z := by
  obtain ⟨w,ok⟩ := BKWCubicEight.eight G hs s bp ord V E hv he
  exact solve_of_coloring G V E ok

def inputLength (V : Input n ℕ) (E : Input m ℕ) := ∑ x, ((raw V E) x).length

theorem time (G : Multi n m) (hs : simple G) (s : Fin n → Bool) (bp : twoColor G univ s) (ord : n≤8)
    (V : Input n ℕ) (E : Input m ℕ) :
    (paint G V E).cost ≤ (1+inputLength V E*(3+24*(inputLength V E+2)))^25 := by
  have slots := objects_le G hs s bp ord
  have len (i) : (raw V E i).length ≤ inputLength V E := single_le_sum (f:=fun i => (raw V E i).length) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have bound := cost_bound 24 (inputLength V E) (n+m) (raw V E) (adj G) slots len
  apply bound.trans
  rw [←show scale 24 (inputLength V E) = 1+inputLength V E*(3+24*(inputLength V E+2)) by unfold scale branchCharge; ring]
  exact Nat.pow_le_pow_right (by simp [scale]) (by omega)

end MathPapers.Combinatorics.BKWCubicAlgorithm
