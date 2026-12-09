import MathPapers.Combinatorics.BKWCoreAlgorithm
import MathPapers.Combinatorics.BKWQueryClock
import MathPapers.Combinatorics.BKWPieceClock

/-! A single rectangular bound includes all expanded port rows, all queries
and the colour lists on a regular completion. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace MathPapers.Combinatorics.BKWCoreClock
open BKWCut BKWMachine BKWRegularize BKWVertexClock BKWVertexTime BKWTotalTime BKWSixEvenTime BKWSixClock
open BKWSixCompletion BKWSixRemainder BKWSixEvenColor BKWSixFactorColor BKWMatchingInterface
open BKWCoreAlgorithm BKWInducedTotal BKWSixBoundary BKWTheoremSix
variable {n m q : ℕ}

def width (x : ℕ) := 16*(32*(x+1)^3+1)^2

theorem width_mono : Monotone width := fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
  (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 3)) 1) 2)

theorem sizes (G : Multi n m) (D) (lim : width (n+m+D) ≤ q) :
    let M := m+m+(joins (deficit G D)).length
    n+n+M+M*budget D ≤ q ∧ (M*2+(n+n)*2)^2 ≤ q ∧ n+m+D+2 ≤ q := by
  let s := size n m D
  intro M
  have a : n+n+M+M*budget D ≤ s := (limits G D).1
  have b : s ≤ width (n+m+D) := by change s ≤ 16*(s+1)^2; nlinarith
  have c : M*2+(n+n)*2 ≤ 2*s := by omega
  have square := Nat.pow_le_pow_left c 2
  have room : n+m+D+2 ≤ s := by unfold s size; ring_nf; omega
  refine ⟨a.trans (b.trans lim),square.trans (le_trans ?_ lim),room.trans (b.trans lim)⟩
  change (2*s)^2 ≤ 16*(s+1)^2; ring_nf; omega

def coreCap (q t : ℕ) := 10^24*(q+2)^27+BKWQueryClock.ticks q t+100*phase q+factorCap q+100

theorem table_le (n q : ℕ) (h : n ≤ q) : tableCap n q ≤ 1000000*(q+1)^12 :=
  (show tableCap n q ≤ fullCap n q by unfold fullCap; omega).trans (cap_polynomial n q h)

theorem big (q : ℕ) : 1000000*(q+1)^12 ≤ 10^24*(q+2)^27 := by
  have a := Nat.pow_le_pow_left (show q+1 ≤ q+2 by omega) 12
  have b := Nat.pow_le_pow_right (by omega : 0 < q+2) (by decide : 12 ≤ 27)
  exact Nat.mul_le_mul (by decide) (a.trans b)

def cubicM (d : Decision) (G : Multi n m) (q t) (lim : width (n+m+3) ≤ q) :
    Meter (coreCap q t) (cubic d G) := by
  let f := deficit G 3
  let H := complete G f
  let M := m+m+(joins f).length
  obtain ⟨adj,port,raw⟩ := sizes G 3 lim
  change n+n+M+M*budget 3 ≤ q at adj
  change (M*2+(n+n)*2)^2 ≤ q at port
  let L := palette n 3
  let p := bindM (up (tableM G q (by omega) (by omega) L (fun x => by simp [L,palette,Vector.get]; omega))
    (table_le n q (by omega))) (fun u => scan q (BKWVariableLists.decode u))
  let work (v : Vector (Fin 3) n) :=
    bindM (scan q H) fun (H' : Multi (n+n) M) =>
      bindM (BKWQueryClock.factorM d H' q t port) fun T =>
      bindM (BKWSixClock.factorM H' (D := 3) (by decide) T (fun _ => duplicate v.get)
        (fun _ => up (scan q (duplicate v.get)) (by omega)) adj) (fun w => scan q (w.map (restrictColor f)))
  let completeWork (v : Option (Vector (Fin 3) n)) : Meter
      (phase q+(BKWQueryClock.ticks q t+2*phase q+2+(factorCap q+phase q+1)+1)+1)
      (v.bind (fun v => (fromFactor H (D := 3) (by decide) (BKWFactorSearch.factor d H) (fun _ => duplicate v.get)).map (restrictColor f))) := by
    cases v with
    | none => exact up (charge 1 none) (by omega)
    | some v => exact work v
  let alternate := bindM p completeWork
  let first := scan q (decide (ordinary G (cyclic G)))
  let choose (b : Bool) : Meter (1000000*(q+1)^12+phase q+1+
      (phase q+(BKWQueryClock.ticks q t+2*phase q+2+(factorCap q+phase q+1)+1)+1)+1)
      (if b then some (cyclic G) else (BKWVariableLists.decode (BKWVertexTheorem.table G L)).bind
        (fun v => (fromFactor H (D := 3) (by decide) (BKWFactorSearch.factor d H) (fun _ => duplicate v.get)).map (restrictColor f))) := by
    cases b
    · exact alternate
    · exact up (scan q (some (cyclic G))) (by omega)
  refine up (retag (bindM first choose) ?_) ?_
  · simp only [cubic,decide_eq_true_eq,L,H,f]
  · have := big q; unfold coreCap; omega

def largeM (d : Decision) (G : Multi n m) (D) (h : 4 ≤ D) (q t) (lim : width (n+m+D) ≤ q) :
    Meter (coreCap q t) ((colorFactor (complete G (deficit G D)) D h (BKWFactorSearch.factor d (complete G (deficit G D)))).map
      (restrictColor (deficit G D))) := by
  let f := deficit G D
  let M := m+m+(joins f).length
  obtain ⟨adj,port,_⟩ := sizes G D lim
  change n+n+M+M*budget D ≤ q at adj
  change (M*2+(n+n)*2)^2 ≤ q at port
  let w := bindM (scan q (complete G f)) fun (H : Multi (n+n) M) =>
    bindM (BKWQueryClock.factorM d H q t port) fun T =>
      BKWSixClock.factorM H (D := D) (by omega) T (fun _ => (highColors H D h).get) (fun _ => greedyM H h (by omega)) adj
  exact up (bindM w (fun z => scan q (z.map (restrictColor f)))) (by unfold coreCap; omega)

def runM (d : Decision) (G : Multi n m) (D) (two : 2 ≤ D) (q t) (lim : width (n+m+D) ≤ q) :
    Meter (coreCap q t) (BKWCoreAlgorithm.solve d G D two) := by
  by_cases e : D=2
  · subst D
    apply up (twoRun G)
    have le := (sizes G 2 lim).2.2
    have cap := full_polynomial n m 2
    have lift := Nat.pow_le_pow_left (by omega : n+m+2+2 ≤ q+2) 27
    have mul := Nat.mul_le_mul (by decide : 10^23 ≤ 10^24) lift
    unfold coreCap; omega
  by_cases e : D=3
  · subst D; exact cubicM d G q t lim
  · simpa only [BKWCoreAlgorithm.solve,dif_neg ‹D ≠ 2›,dif_neg e] using largeM d G D (by omega) q t lim

end MathPapers.Combinatorics.BKWCoreClock
