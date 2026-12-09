import MathPapers.Combinatorics.BKWVertexClock

/-! Composition of the vertex solver clock. The search trials have bounded lists of
vertex pairs, pairs of labels in one row, and a single label attached to a vertex pair. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWVertexTime

open BKWMachine BKWCut BKWVertexGraph BKWBlockSearch BKWBlockColors BKWVertexPaint
open BKWVertexTheorem BKWVariableLists BKWVertexClock
variable {n m : ℕ} {C : Type*} [DecidableEq C]

def fits (L : Input n C) (q : ℕ) := ∀ x, (L.get x).length ≤ q

theorem residual_fits (G : Multi n m) (A : Nodes n) (L : Input n C) (p : Paint n C)
    (h : fits L q) : fits (residual G A L p) q := by
  intro x
  rw [residual_get]
  exact (List.length_filter_le ..).trans (h x)

theorem flat_bound (xs : List A) (f : A → List B) (h : ∀ a, (f a).length ≤ q) :
    (xs.flatMap f).length ≤ xs.length*q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h a
    omega

theorem pairs_bound (n : ℕ) : (vertexPairs n).length ≤ n*n := by
  simp [vertexPairs]

omit [DecidableEq C] in
theorem seeds_bound (L : Input n C) (h : fits L q) : (seeds L).length ≤ n*n*q := by
  exact (flat_bound (vertexPairs n) _ (fun ab => by simpa using h ab.1)).trans
    (Nat.mul_le_mul_right q (pairs_bound n))

omit [DecidableEq C] in
theorem colors_bound (xs : List C) (h : xs.length ≤ q) : (colorPairs xs).length ≤ q*q :=
  (flat_bound xs _ (fun a => by simpa using h)).trans (Nat.mul_le_mul_right q h)

def allM (n : ℕ) {p : Fin n → Bool} (g : ∀ i, Meter k (p i)) :
    Meter (scanBound n k) (decide (∀ i, p i = true)) :=
  ⟨⟨decide (∀ i, (g i).value = true),fun _ => visits (fun i => (g i).toWork) (List.finRange n),
    by simpa [scanBound] using visits_le (fun i => (g i).toWork) (List.finRange n)⟩,
    by simp only [Meter.agrees]⟩

omit [DecidableEq C] in
theorem valid_edges (G : Multi n m) (S : Nodes n) (L : Input n C) (p : Paint n C) :
    valid G S L p ↔ (∀ x ∈ S, p.get x ∈ (L.get x).map some) ∧
      ∀ e, G.first.get e ∈ S → G.second.get e ∈ S → p.get (G.first.get e) ≠ p.get (G.second.get e) := by
  constructor
  · intro h
    exact ⟨h.1,fun e a b => h.2 _ a _ b ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩
  · rintro ⟨hl,he⟩
    refine ⟨hl,?_⟩
    rintro x hx y hy ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact he e hx hy
    · exact (he e hy hx).symm

def validM (G : Multi n m) (q) (hn : n ≤ q) (hm : m ≤ q) (S : Nodes n) (L : Input n C) (p : Paint n C) :
    Meter (passCap q) (decide (valid G S L p)) := by
  let vertices := allM n fun x => charge (rowCap q) (decide (x ∈ S → p.get x ∈ (L.get x).map some))
  let edges := allM m fun e => charge (rowCap q) (decide (G.first.get e ∈ S → G.second.get e ∈ S →
    p.get (G.first.get e) ≠ p.get (G.second.get e)))
  let run := bindM vertices fun a => bindM edges fun b => charge 1 (a && b)
  apply up (retag run ?_)
  · change scanBound n (rowCap q) + (scanBound m (rowCap q) + 1 + 1) + 1 ≤ passCap q
    have a := Nat.mul_le_mul_right (rowCap q+4) hn
    have b := Nat.mul_le_mul_right (rowCap q+4) hm
    simp only [passCap,scanBound]
    nlinarith [Nat.zero_le (q^2*(rowCap q+4)),Nat.zero_le (q*(rowCap q+4))]

  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,valid_edges]

def boundedTrial (test : W → Bool) (check : ∀ w, Meter j (test w)) (f : A → W) (run : ∀ a, Meter c (f a)) (d : W)
    (xs : List A) (hx : xs.length ≤ limit) : Meter (trialCap limit c j) (trial test f d xs) :=
  up (trialM test check f run d xs) (by unfold trialCap; gcongr)

def altCap (n q : ℕ) := iterCap n (passCap q) + passCap q + 1

def alternateM (G : Multi n m) (q) (S : Nodes n) (r : Fin n) (c d : C) : Meter (altCap n q) (alternate G S r c d) :=
  bindM (spreadM G q S n {r} ∅) fun t => charge (passCap q) (Vector.ofFn fun x => some (if x ∈ t.1 then c else d))

def seedCap (n q : ℕ) := passCap q + iterCap n (drainStep n q) + 1 + passCap q + 1

def seedM (G : Multi n m) (q) (S : Nodes n) (L : Input n C) (a b : Fin n) (c : C) :
    Meter (seedCap n q) (seed G S L a b c) :=
  let A : Nodes n := {a,b}
  let p := Vector.replicate n (some c)
  bindM (bindM (charge (passCap q) (residual G A L p,S \ A))
    fun t => drainM G q t.1 n t.2) fun d => charge (passCap q) (merge A p d)

def trialsCap (n q : ℕ) := trialCap (q*q) (altCap n q) (passCap q) +
  trialCap (n*n*q) (seedCap n q) (passCap q) + 1

def choicesM (G : Multi n m) (q) (hn : n ≤ q) (hm : m ≤ q) (S : Nodes n) (r : Fin n) (L : Input n C) (h : fits L q) (d : Paint n C) :=
  let test := fun p => decide (valid G S L p)
  let pairs : Rows (C × C) (q*q) := ⟨colorPairs (L.get r),colors_bound _ (h r)⟩
  let triples : Rows (Fin n × Fin n × C) (n*n*q) := ⟨seeds L,seeds_bound L h⟩
  bindM (charge (passCap q) (pairs,triples)) fun xs =>
    bindM (boundedTrial test (validM G q hn hm S L) (fun (c,k) => alternate G S r c k)
      (fun (c,k) => alternateM G q S r c k) d xs.1.items xs.1.size_le) fun alt =>
      boundedTrial test (validM G q hn hm S L) (fun (a,b,c) => seed G S L a b c)
        (fun (a,b,c) => seedM G q S L a b c) alt xs.2.items xs.2.size_le

def ifM {b : Bool} (test : Meter j b) (yes : Unit → Meter k v) (no : Unit → Meter k w) :
    Meter (j+k+1) (if b then v else w) :=
  bindM (f := fun b => if b then v else w) test fun t => by
    cases t with
    | true => exact yes ()
    | false => exact no ()

def coreCap (n q : ℕ) := iterCap n (drainStep n q) + (passCap q + (passCap q + trialsCap n q + 1) + 1) + 1

def coreM (G : Multi n m) (q) (hn : n ≤ q) (hm : m ≤ q) (S : Nodes n) (r : Fin n) (L : Input n C) (h : fits L q) :
    Meter (coreCap n q) (corePaint G S r L) := by
  let cont (d : Paint n C) :=
    ifM (validM G q hn hm S L d)
      (fun _ => up (charge 1 d) (show 1 ≤ passCap q + trialsCap n q + 1 by omega))
      (fun _ => choicesM G q hn hm S r L h d)
  exact bindM (drainM G q L n S) cont

def extendCap (n q : ℕ) := iterCap n (isolationStep n q) +
  (passCap q + (iterCap n (drainStep n q) + (passCap q + coreCap n q + 1 + passCap q + 1) + 1) + 1) + 1

def extendM (G : Multi n m) (q) (hn : n ≤ q) (hm : m ≤ q) (D : Nodes n) (L : Input n C) (h : fits L q) (a b : Fin n) :
    Meter (extendCap n q) (extendBlock G D L a b) :=
  bindM (isolateM G q a b n D) fun B =>
    bindM (charge (passCap q) (D \ B)) fun A =>
      bindM (drainM G q L n A) fun p =>
        let K : {T : Input n C // fits T q} := ⟨residual G A L p,residual_fits G A L p h⟩
        bindM (bindM (charge (passCap q) K) fun T => coreM G q hn hm B a T.val T.property)
          fun tail => charge (passCap q) (merge A p tail)

def pieceCap (n q : ℕ) := iterCap n (drainStep n q) +
  (passCap q + (passCap q + trialCap (n*n) (extendCap n q) (passCap q) + 1) + 1) + 1

def pieceM (G : Multi n m) (q) (hn : n ≤ q) (hm : m ≤ q) (D : Nodes n) (L : Input n C) (h : fits L q) :
    Meter (pieceCap n q) (piece G D L) := by
  let test := fun p => decide (valid G D L p)
  let cont (p : Paint n C) :=
    ifM (validM G q hn hm D L p)
      (fun _ => up (charge 1 p) (show 1 ≤ passCap q + trialCap (n*n) (extendCap n q) (passCap q) + 1 by omega))
      (fun _ => bindM (charge (passCap q) (⟨vertexPairs n,pairs_bound n⟩ : Rows _ (n*n))) fun xs =>
        boundedTrial test (validM G q hn hm D L) (fun (a,b) => extendBlock G D L a b)
          (fun (a,b) => extendM G q hn hm D L h a b) p xs.items xs.size_le)
  exact retag (bindM (drainM G q L n D) cont) (by simp [piece,test])

def tableCap (n q : ℕ) := scanBound n (iterCap n (passCap q) + pieceCap n q + 1 + 2 + 1)

def tableM (G : Multi n m) (q) (hn : n ≤ q) (hm : m ≤ q) (L : Input n C) (h : fits L q) : Meter (tableCap n q) (table G L) :=
  rowMap n fun x => bindM (bindM (floodM G q Finset.univ n {x}) (fun D => pieceM G q hn hm D L h))
    fun p => charge 2 (p.get x)

end MathPapers.Combinatorics.BKWVertexTime
