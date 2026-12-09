import MathPapers.Combinatorics.BKWMatchingSearch
import MathPapers.Combinatorics.BKWTutteGadget

/-! Numbered port queries and executable recovery of a two-factor from
deterministic perfect-matching decisions. -/
namespace MathPapers.Combinatorics.BKWFactorSearch
open BKWMatchingInterface BKWMatchingSearch BKWTuttePorts BKWCut
variable {n m : ℕ}

def bit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by decide +revert

def numbered (n m : ℕ) : Node n m ≃ Fin (m*2+n*2) :=
  Equiv.trans (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) bit).trans finProdFinEquiv)
    ((Equiv.prodCongr (Equiv.refl _) bit).trans finProdFinEquiv)) finSumFinEquiv

instance (G : Multi n m) (x y : Node n m) : Decidable (allowed G x y) := by
  cases x <;> cases y <;> unfold allowed <;> infer_instance

def pairs (k : ℕ) : List (Pair k) := (List.finRange k).flatMap fun i => (List.finRange k).filterMap fun j =>
  if h : i < j then some ⟨(i,j),h⟩ else none

theorem mem_pairs {k} (p : Pair k) : p ∈ pairs k := by
  obtain ⟨⟨i,j⟩,ij⟩ := p
  apply List.mem_flatMap.mpr ⟨i,by simp,?_⟩
  exact List.mem_filterMap.mpr ⟨j,by simp,by simp [ij]⟩

def rows (G : Multi n m) : List (Pair (m*2+n*2)) := (pairs _).filter fun p =>
  decide (allowed G ((numbered n m).symm p.val.1) ((numbered n m).symm p.val.2))

theorem mem_rows (G : Multi n m) (p) : p ∈ rows G ↔
    allowed G ((numbered n m).symm p.val.1) ((numbered n m).symm p.val.2) := by simp [rows,mem_pairs]

theorem feasible_of_mate (G : Multi n m) {mate} (ok : perfect G mate) : feasible (rows G) := by
  classical
  let N := m*2+n*2
  let a := numbered n m
  let t (i : Fin N) := a (mate (a.symm i))
  have inv (i) : t (t i) = i := by simp [t,ok.2 _]
  have adj (i) : allowed G (a.symm i) (a.symm (t i)) := by simpa [t] using ok.1 (a.symm i)
  have diff (i) : i ≠ t i := fun eq => (BKWTutteGadget.graph G).loopless (a.symm i) (by have a1 := adj i; rwa [← eq] at a1)
  let P := (rows G).toFinset.filter fun p => t p.val.1 = p.val.2
  have pm (p : Pair N) : p ∈ P ↔ p ∈ rows G ∧ t p.val.1 = p.val.2 := by simp [P]
  have ordered (i j : Fin N) (lt : i < j) (eq : t i = j) : (⟨(i,j),lt⟩ : Pair N) ∈ P :=
    (pm _).mpr ⟨(mem_rows G _).mpr (eq ▸ adj i),eq⟩
  have unique {i} {p q : Pair N} (hp : p ∈ P ∧ covers p i) (hq : q ∈ P ∧ covers q i) : p = q := by
    obtain ⟨pp,pc⟩ := hp
    obtain ⟨qq,qc⟩ := hq
    have pe := (pm p).mp pp |>.2
    have qe := (pm q).mp qq |>.2
    have back (r : Pair N) (eq : t r.val.1 = r.val.2) : t r.val.2 = r.val.1 := eq ▸ inv _
    apply Subtype.ext
    apply Prod.ext
    · rcases pc with pc | pc <;> rcases qc with qc | qc
      · exact pc.trans qc.symm
      · have rev := (congrArg t pc).trans ((congrArg t qc).symm.trans (back q qe))
        have := p.property; have := q.property
        omega
      · have rev := (congrArg t qc).trans ((congrArg t pc).symm.trans (back p pe))
        have := p.property; have := q.property
        omega
      · exact (back p pe).symm.trans ((congrArg t (pc.trans qc.symm)).trans (back q qe))
    · rcases pc with pc | pc <;> rcases qc with qc | qc
      · exact pe.symm.trans ((congrArg t (pc.trans qc.symm)).trans qe)
      · have rev := (congrArg t pc).trans ((congrArg t qc).symm.trans (back q qe))
        have := p.property; have := q.property
        omega
      · have rev := (congrArg t qc).trans ((congrArg t pc).symm.trans (back p pe))
        have := p.property; have := q.property
        omega
      · exact pc.trans qc.symm
  refine ⟨P,?_,fun e h => ((pm e).mp h).1⟩
  intro i
  rcases lt_or_gt_of_ne (diff i) with h | h
  · have mem := ordered i (t i) h rfl
    exact ⟨_,⟨mem,Or.inl rfl⟩,fun _ hp => unique hp ⟨mem,Or.inl rfl⟩⟩
  · have mem := ordered (t i) i h (inv i)
    exact ⟨_,⟨mem,Or.inr rfl⟩,fun _ hp => unique hp ⟨mem,Or.inr rfl⟩⟩

def factor (d : Decision) (G : Multi n m) :=
  let a := numbered n m
  let kept := prune d (rows G) (rows G)
  extract (fun x => a.symm (partner kept (a x)))

theorem factor_correct (d : Decision) (dec : correct d) (G : Multi n m) (D) (three : 3 ≤ D)
    (reg : ∀ x, (star G x).card = D) (bridge : BKWTutteGadget.oneBridge G) : BKWTuttePorts.factor G (factor d G) := by
  let a := numbered n m
  let kept := prune d (rows G) (rows G)
  obtain ⟨mate,ok⟩ := BKWTutteGadget.has_matching G D three reg bridge
  obtain ⟨pr,sub⟩ := solve_correct d dec _ (feasible_of_mate G ok)
  apply extract_correct G
  constructor
  · intro x
    obtain ⟨e,em,⟨vx,px⟩ | ⟨vx,px⟩⟩ := (partner_correct kept pr (a x)).1
    all_goals
      have ad := (mem_rows G e).mp (sub e em)
      have ex := congrArg a.symm vx
      simp only [Equiv.symm_apply_apply] at ex
      change allowed G x (a.symm (partner kept (a x)))
      rw [px,ex]
    · exact ad
    · exact (BKWTutteGadget.graph G).symm ad
  · intro x
    simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using congrArg a.symm (partner_correct kept pr (a x)).2

end MathPapers.Combinatorics.BKWFactorSearch
