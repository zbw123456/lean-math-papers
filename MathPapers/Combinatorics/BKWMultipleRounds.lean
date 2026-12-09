import MathPapers.Combinatorics.BKWDemand

/-! BKW Theorem 1 with per-edge demands and Corollary 1.1 with constant demand.
The metered solver visits each distinct input colour once. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWMultipleRounds

open BKWReference BKWVariableLists BKWListColoring BKWKernel BKWDemand BKWMachine
variable {m : ℕ} {C : Type*} [DecidableEq C]

def candidates (g : Vector ℕ m) :=
  seq (pay (m+2) (indices m)) fun ids => select ids fun e => pay 3 (decide (0 < g.get e))

theorem candidates_value (g : Vector ℕ m) : (candidates g).value.items.toFinset = active g.get := by
  ext
  simp [candidates,pay,seq,select,indices,active]

def selectMatching (G : Graph m) (r : Vector ℤ m) (L : Input m C) (g : Vector ℕ m) (c : C) :=
  seq (candidates g) fun ids => chosen G r L ids c

theorem selectMatching_value (G : Graph m) (r : Vector ℤ m) (L : Input m C) (g : Vector ℕ m) (c : C) :
    (selectMatching G r L g c).value.items.toFinset = choose G r L (active g.get) c := by
  unfold selectMatching
  rw [BKWAlgorithm.seq_value,chosen_value,candidates_value]

def lowerRows (M : Rows (Edge m) m) (g : Vector ℕ m) :=
  tabulate m fun e => seq (member M e) fun hit => pay 4 (if hit then g.get e - 1 else g.get e)

theorem lowerRows_value (M : Rows (Edge m) m) (g : Vector ℕ m) :
    (lowerRows M g).value.get = decrease g.get M.items.toFinset := by
  funext e
  simp [lowerRows,tabulate,seq,member_value,pay,decrease,Vector.get]

def addRows (M : Rows (Edge m) m) (c : C) (v : Vector (List C) m) :=
  tabulate m fun e => seq (member M e) fun hit => pay 4 (if hit then c :: v.get e else v.get e)

omit [DecidableEq C] in
theorem addRows_value (M : Rows (Edge m) m) (c : C) (v : Vector (List C) m) :
    (addRows M c v).value.get = prepend M.items.toFinset c v.get := by
  funext e
  simp [addRows,tabulate,seq,member_value,pay,prepend,Vector.get]

def phaseBound (m n : ℕ) := 500*(m+n+1)^3

def paint (G : Graph m) (r : Vector ℤ m) (L : Input m C) : (cs : List C) → Vector ℕ m →
    Work ((m+2)+cs.length*phaseBound m (entryCount L)) (Vector (List C) m)
  | [], _ => widen (pay (m+2) (Vector.replicate m [])) (by simp)
  | c :: cs, g =>
    seq (selectMatching G r L g c) (fun M =>
      seq (lowerRows M g) fun next =>
      seq (paint G r L cs next) fun tail => addRows M c tail)
    |> fun w => widen w (by
      simp only [List.length_cons,Nat.succ_mul]
      unfold phaseBound BKWKernelTime.kernelStepCap scanBound
      ring_nf
      omega)

theorem paint_cons (G : Graph m) (r : Vector ℤ m) (L : Input m C) (c : C) (cs : List C)
    (g : Vector ℕ m) :
    (paint G r L (c :: cs) g).value =
      let M := (selectMatching G r L g c).value
      (addRows M c (paint G r L cs (lowerRows M g).value).value).value := rfl

theorem paint_correct (G : Graph m) (r : Vector ℤ m) (hp : proper G Finset.univ r.get)
    (L : Input m C) (cs : List C) (g : Vector ℕ m) (hn : cs.Nodup)
    (h : feasible G r L cs g.get) :
    valid G L g.get (paint G r L cs g).value.get ∧
      ∀ e k, k ∈ (paint G r L cs g).value.get e → k ∈ cs := by
  induction cs generalizing g with
  | nil =>
    have zero (e) : g.get e = 0 := by
      by_contra! pos
      have := h e (by omega)
      simp [available] at this
      omega
    change valid G L g.get (Vector.replicate m ([] : List C)).get ∧ _
    constructor
    · simpa [valid,Vector.get] using fun e => (zero e).symm
    · intro e k hk
      change k ∈ (Vector.replicate m ([] : List C)).get e at hk
      simp [Vector.get] at hk
  | cons c cs ih =>
    let M := (selectMatching G r L g c).value
    let next := (lowerRows M g).value
    have eqM : M.items.toFinset = choose G r L (active g.get) c := selectMatching_value ..
    obtain ⟨sub,hm,ha⟩ := kernel_spec G r hp m (offered L (active g.get) c)
      (by simpa using (offered L (active g.get) c).card_le_univ)
    change choose G r L (active g.get) c ⊆ _ at sub
    change matching G (choose G r L (active g.get) c) at hm
    change absorbs _ _ _ (choose G r L (active g.get) c) at ha
    rw [← eqM] at sub hm ha
    have eqN : next.get = decrease g.get M.items.toFinset := lowerRows_value M g
    have budget := feasible_after G r L c cs g.get M.items.toFinset sub ha h
    obtain ⟨tail,suffix⟩ := ih next (List.nodup_cons.mp hn).2 (eqN.symm ▸ budget)
    rw [eqN] at tail
    have fresh (e) : c ∉ (paint G r L cs next).value.get e :=
      fun hk => (List.nodup_cons.mp hn).1 (suffix e c hk)
    rw [paint_cons]
    change valid G L g.get (addRows M c (paint G r L cs next).value).value.get ∧ _
    rw [addRows_value]
    refine ⟨prepend_valid G L g.get M.items.toFinset c _ sub hm fresh tail,?_⟩
    intro e k hk
    obtain ⟨rfl,_⟩ | htail := (prepend_mem ..).mp hk
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (suffix e k htail)

theorem theorem_1 (G : Graph m) (r : Vector ℤ m) (hp : proper G Finset.univ r.get)
    (L : Input m C) (g : Vector ℕ m) (h : ∀ e, g.get e + weighted G r g.get e ≤ (palette L e).card) :
    valid G L g.get (paint G r L (schedule L) g).value.get := by
  apply (paint_correct G r hp L _ g (List.nodup_dedup _) _).1
  intro e _
  have eq : available L e (schedule L) = palette L e :=
    Finset.inter_eq_left.mpr fun _ hc => List.mem_toFinset.mpr (schedule_mem L e hc)
  change _ ≤ (available L e (schedule L)).card
  rw [eq]
  exact h e

theorem corollary_1_1 (G : Graph m) (r : Vector ℤ m) (hp : proper G Finset.univ r.get)
    (L : Input m C) (t : ℕ) (f : Edge m → ℕ) (hr : ∀ e, (outgoing G r Finset.univ e).card < f e)
    (hl : ∀ e, t * f e ≤ (palette L e).card) :
    valid G L (fun _ => t) (paint G r L (schedule L) (Vector.replicate m t)).value.get := by
  have eq : (Vector.replicate m t).get = fun _ => t := by funext e; simp [Vector.get]
  rw [← eq]
  apply theorem_1 G r hp
  intro e
  rw [eq]
  simp only [weighted,Finset.sum_const, nsmul_eq_mul]
  have le := Nat.mul_le_mul_right t (hr e)
  rw [Nat.succ_mul] at le
  exact (by omega : t + (outgoing G r Finset.univ e).card * t ≤ f e * t) |>.trans (by simpa [Nat.mul_comm] using hl e)

end MathPapers.Combinatorics.BKWMultipleRounds
