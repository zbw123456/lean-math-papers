import MathPapers.Combinatorics.BKWKernelTime
import MathPapers.Combinatorics.BKWListColoring

/-! A deterministic, metered implementation of the cubic bipartite case of BKW.
`solve` materializes the output vector. `execute` also exposes its sequential clock. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWAlgorithm

open BKWMachine BKWReference BKWReferenceTime BKWKernelTime BKWListColoring

attribute [local irreducible] BKWKernel.kernel matchRows rankPrefix BKWReference.build

variable {m : ℕ} {C : Type*} [DecidableEq C]

def eligible (L : Lists m C) (S : Rows (Edge m) m) (c : C) :=
  select S fun e => seq (pay 10 (⟨(L.get e).toList,by simp⟩ : Rows C 3))
    fun labels => member labels c

theorem eligible_value (L : Lists m C) (S : Rows (Edge m) m) (c : C) :
    (eligible L S c).value.items.toFinset = offered L S.items.toFinset c := by
  ext; simp [eligible,select,seq,pay,member_value,offered,palette]

def chooseRows (G : Graph m) (r : Table m) (L : Lists m C) (S : Rows (Edge m) m) (c : C) :=
  seq (eligible L S c) (matchRows G r m)

theorem seq_value (x : Work k α) (f : α → Work j β) :
    (seq x f).value = (f x.value).value := rfl

theorem matchRows_on {α : Type*} [LinearOrder α] (G : Graph m) (r : Vector α m) (input : Work k (Rows (Edge m) m))
    (U : Finset (Edge m)) (h : input.value.items.toFinset = U) :
    (seq input (matchRows G r m)).value.items.toFinset = BKWKernel.kernel G r m U := by
  rw [seq_value, matchRows_value, h]

attribute [local irreducible] eligible BKWListColoring.offered

theorem chooseRows_value (G : Graph m) (r : Table m) (L : Lists m C) (S : Rows (Edge m) m)
    (c : C) :
    (chooseRows G r L S c).value.items.toFinset = choose G r L S.items.toFinset c := by
  unfold chooseRows choose
  exact matchRows_on G r (eligible L S c) (offered L S.items.toFinset c) (eligible_value L S c)

def removeRows (S M : Rows (Edge m) m) :=
  select S fun f => seq (member M f) fun used => pay 1 (!used)

theorem removeRows_value (S M : Rows (Edge m) m) :
    (removeRows S M).value.items.toFinset = S.items.toFinset \ M.items.toFinset := by
  ext; simp [removeRows,select,seq,pay,member_value]

def phaseCap (m : ℕ) := 400*(m+1)^3

def paint (G : Graph m) (r : Table m) (L : Lists m C) :
    (cs : List C) → Rows (Edge m) m → Work (scanBound m 4 + cs.length*phaseCap m) (Vector C m)
  | [], _ => widen (tabulate m fun e => pay 4 ((L.get e).get 0)) (by simp)
  | c :: cs, S =>
    seq (chooseRows G r L S c) (fun M =>
      seq (removeRows S M) (fun rest =>
        seq (paint G r L cs rest) (fun tail =>
        tabulate m fun e => seq (member M e) fun hit => pay 4 (if hit then c else tail.get e))))
    |> fun result => widen result (by
      simp only [List.length_cons,Nat.succ_mul]; unfold phaseCap kernelStepCap scanBound; ring_nf; omega)

theorem paint_value (G : Graph m) (r : Table m) (L : Lists m C) (cs : List C)
    (S : Rows (Edge m) m) (hn : S.items.Nodup) (e : Edge m) :
    ((paint G r L cs S).value).get e =
      (lookup e (rounds G r L cs S.items.toFinset)).getD ((L.get e).get 0) := by
  induction cs generalizing S with
  | nil =>
    change (Vector.ofFn _)[e.val] = _
    simp [rounds,lookup,pay]
  | cons c cs ih =>
    let M := (chooseRows G r L S c).value
    let T := (removeRows S M).value
    have ht : T.items.Nodup := hn.filter _
    have hm : M.items.toFinset = choose G r L S.items.toFinset c := chooseRows_value G r L S c
    have hset : T.items.toFinset = S.items.toFinset \ M.items.toFinset := removeRows_value _ _
    have hm' : e ∈ M.items ↔ e ∈ choose G r L S.items.toFinset c := by rw [← hm,List.mem_toFinset]
    have htail := ih T ht
    rw [hset,hm] at htail
    change (Vector.ofFn _)[e.val] = _
    simp only [Vector.getElem_ofFn,seq,pay,member_value]
    change (if decide (e ∈ M.items) then c else ((paint G r L cs T).value).get e) = _
    rw [htail]
    by_cases h : e ∈ M.items
    · simp [h,hm'.mp h,rounds,lookup]
    · have h' := mt hm'.mpr h
      simp [h,h',rounds,lookup]

/-- At most three labels are copied for each row. The clock includes reading that triple
and building the new list before the duplicate-removal pass. -/
def gather (L : Lists m C) : (es : List (Edge m)) → Work (2+20*es.length) (Rows C (3*es.length))
  | [] => pay 2 (nullRows 0)
  | e :: es =>
    let prior := gather L es
    widen (seq prior fun tail =>
      pay 18 (⟨(L.get e).toList ++ tail.items,by
        simp only [List.length_append,Vector.length_toList,List.length_cons,Nat.mul_succ]
        have := tail.size_le
        omega⟩ : Rows C (3*(e :: es).length))) (by simp [Nat.mul_succ]; omega)

omit [DecidableEq C] in
theorem gather_value (L : Lists m C) (es : List (Edge m)) :
    (gather L es).value.items = es.flatMap (fun e => (L.get e).toList) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [gather,widen,seq,pay,List.flatMap_cons,ih]

def labels (L : Lists m C) (ids : Rows (Edge m) m) :=
  seq (widen (gather L ids.items) (show 2+20*ids.items.length ≤ 2+20*m by gcongr; exact ids.size_le))
    fun all => unique (⟨all.items, all.size_le.trans (Nat.mul_le_mul_left 3 ids.size_le)⟩ : Rows C (3*m))

theorem labels_value (L : Lists m C) :
    (labels L (indices m)).value.items = schedule L := by
  simp [labels,widen,seq,unique,gather_value,indices,schedule]

/-- The two preprocessing passes depend only on the input. Their outputs are shared
with the painting pass, and their clocks are each charged once. -/
def assemble (base : ℕ) (x : Work i α) (y : Work j β) (f : α → β → Work k γ) :
    Work (base+i+j+k+3) γ :=
  let z := f x.value y.value
  ⟨z.value,fun _ => base+x.clock ()+y.clock ()+z.clock ()+3,by
    change base+x.clock ()+y.clock ()+z.clock ()+3 ≤ base+i+j+k+3
    have := x.bounded
    have := y.bounded
    have := z.bounded
    omega⟩

def prepare (G : Graph m) (ids : Rows (Edge m) m) :=
  widen (rankPrefix G ids.items ids.size_le) (show _ ≤ initialCap m by
    unfold initialCap; gcongr; exact ids.size_le)

def finish (G : Graph m) (L : Lists m C) (ids : Rows (Edge m) m)
    (r : Table m) (cs : Rows C (3*m)) :=
  widen (paint G r L cs.items ids) (show _ ≤ scanBound m 4 + (3*m)*phaseCap m by
    gcongr; exact cs.size_le)

theorem widen_value (w : Work k α) (h : k ≤ b) : (widen w h).value = w.value := rfl

theorem paint_vector (G : Graph m) (r : Table m) (L : Lists m C) (cs : List C)
    (S : Rows (Edge m) m) (hn : S.items.Nodup) :
    (paint G r L cs S).value = Vector.ofFn (fun e =>
      (lookup e (rounds G r L cs S.items.toFinset)).getD ((L.get e).get 0)) := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact paint_value G r L cs S hn ⟨i,hi⟩

attribute [local irreducible] paint labels

theorem paint_all (G : Graph m) (L : Lists m C) (r : Table m) (cs : List C)
    (ids : Rows (Edge m) m) (hr : r = reference G) (hc : cs = schedule L)
    (hn : ids.items.Nodup) (hs : ids.items.toFinset = Finset.univ) :
    (paint G r L cs ids).value = color G L := by
  subst r
  subst cs
  rw [paint_vector _ _ _ _ _ hn,hs]
  rfl

theorem prepare_correct (G : Graph m) : (prepare G (indices m)).value = reference G := by
  unfold prepare
  rw [widen_value]
  exact (rankPrefix_value G (indices m).items (indices m).size_le (List.nodup_finRange m)).1

theorem finish_correct (G : Graph m) (L : Lists m C) (r : Table m) (cs : Rows C (3*m))
    (hr : r = reference G) (hc : cs.items = schedule L) :
    (finish G L (indices m) r cs).value = color G L := by
  unfold finish
  rw [widen_value]
  exact paint_all G L r cs.items (indices m) hr hc (List.nodup_finRange m) (by ext; simp [indices])

/-- The invariant proofs travel with the assembled computation and erase at runtime. -/
def assembledResult (base : ℕ) (x : Work i α) (y : Work j β) (f : α → β → Work k γ)
    (P : α → Prop) (Q : β → Prop) (R : γ → Prop) (hx : P x.value) (hy : Q y.value)
    (hf : ∀ a b, P a → Q b → R (f a b).value) :
    {w : Work (base+i+j+k+3) γ // R w.value} :=
  ⟨assemble base x y f, hf _ _ hx hy⟩

def result (G : Graph m) (L : Lists m C) :=
  let ids := indices m
  assembledResult (10*(m+1)) (prepare G ids) (labels L ids) (finish G L ids)
    (fun r => r = reference G) (fun cs => cs.items = schedule L) (fun v => v = color G L)
    (prepare_correct G) (labels_value L) (finish_correct G L)

/-- The input supplies two endpoint identifiers and three labels per edge. -/
def execute (G : Graph m) (L : Lists m C) := (result G L).val

def solve (G : Graph m) (L : Lists m C) : Vector C m := (execute G L).value

theorem solve_eq_color (G : Graph m) (L : Lists m C) : solve G L = color G L := by
  unfold solve execute
  exact (result G L).property

theorem solve_correct (G : Graph m) (hd : subcubic G) (L : Lists m C)
    (hL : ∀ e, (palette L e).card = 3) :
    (∀ e, (solve G L).get e ∈ palette L e) ∧ proper G Finset.univ (solve G L).get := by
  rw [solve_eq_color]
  exact color_correct G hd L hL

theorem time_bound (G : Graph m) (L : Lists m C) : (execute G L).clock () ≤ 2000*(m+1)^4 := by
  apply (execute G L).bounded.trans
  unfold initialCap insertionCap phaseCap scanBound
  ring_nf
  omega

end MathPapers.Combinatorics.BKWAlgorithm
