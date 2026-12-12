import MathPapers.Combinatorics.HMTPartitionLayers

/-! The two parity classes of transversals through disjoint pairs, with one endpoint bit per pair. -/
namespace MathPapers.Combinatorics.HMTSelectorParity

abbrev Bits (k : ℕ) := Fin k → Bool

def parity : {k : ℕ} → Bits k → Bool
  | 0,_ => false
  | _+1,f => xor (f 0) (parity (Fin.tail f))

def mirror {k} (f : Bits k) : Bits k := fun i => !(f i)

def toggle {k} (f : Bits k) (p : Fin k) : Bits k := fun i => if i=p then !(f i) else f i

theorem mirror_twice {k} (f : Bits k) : mirror (mirror f) = f := by funext i; simp [mirror]

theorem mirror_toggle {k} (f : Bits k) (p) : mirror (toggle f p) = toggle (mirror f) p := by
  funext i
  by_cases eq : i=p <;> simp [mirror,toggle,eq]

theorem toggle_parity {k} (f : Bits k) (p : Fin k) : parity (toggle f p) = !(parity f) := by
  induction k with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) p
    · have eq : Fin.tail (toggle f 0) = Fin.tail f := by funext i; simp [Fin.tail,toggle]
      simp only [parity,eq,toggle,if_pos rfl]
      cases f 0 <;> cases parity (Fin.tail f) <;> rfl
    · have eq : Fin.tail (toggle f j.succ) = toggle (Fin.tail f) j := by funext i; simp [Fin.tail,toggle]
      simp only [parity,eq,ih,toggle,Ne.symm (Fin.succ_ne_zero j),if_false]
      cases f 0 <;> cases parity (Fin.tail f) <;> rfl

def encode {k} (goal : Bool) (tail : Bits k) : Bits (k+1) := Fin.cons (xor goal (parity tail)) tail

theorem encode_parity {k} (goal : Bool) (tail : Bits k) : parity (encode goal tail) = goal := by
  simp only [parity,encode,Fin.cons_zero,Fin.tail_cons]
  cases goal <;> cases parity tail <;> rfl

theorem encode_all {k} (f : Bits (k+1)) : encode (parity f) (Fin.tail f) = f := by
  funext p
  refine Fin.cases ?_ (fun _ => by simp [encode,Fin.tail]) p
  simp only [encode,Fin.cons_zero,parity]
  cases f 0 <;> cases parity (Fin.tail f) <;> rfl

def outside {k} (f : Bits k) := parity f = true

def inside {k} (f : Bits k) := parity (mirror f) = false

theorem can_choose {k} (P : Fin k → Bool → Prop) (covered : ∀ i, ∃ d, P i d)
    {p} (both : P p false ∧ P p true) (classify : Bits k → Bool)
    (flips : ∀ f, classify (toggle f p) = !(classify f)) (q : Bool) :
    ∃ f, (∀ i, P i (f i)) ∧ classify f = q := by
  choose f hf using covered
  by_cases eq : classify f=q
  · exact ⟨f,hf,eq⟩
  refine ⟨toggle f p,fun i => ?_,?_⟩
  · by_cases ip : i=p
    · subst i; simp only [toggle,if_pos rfl]; cases f p <;> simp_all
    · simpa [toggle,ip] using hf i
  · rw [flips]; cases a : classify f <;> cases q <;> simp_all

theorem covers {k} (P : Fin k → Bool → Prop) (side : (∀ i, ∃ d, P i d) ∨ ∀ i, ∃ d, ¬P i d) :
    (∃ f, (∀ i, ¬P i (f i)) ∧ outside f) ∨ ∃ f, (∀ i, P i (f i)) ∧ inside f := by
  classical
  rcases side with yes | no
  · by_cases any : ∃ p, P p false ∧ P p true
    · obtain ⟨p,hp⟩ := any
      exact Or.inr (can_choose P yes hp (fun f => parity (mirror f)) (fun f => by change parity (mirror (toggle f p)) = _; rw [mirror_toggle,toggle_parity]) false)
    choose f hf using yes
    have opposite (i) : ¬P i (mirror f i) := by
      intro h
      apply any
      refine ⟨i,?_⟩
      have cur := hf i
      cases eq : f i <;> simp [mirror,eq] at h cur ⊢ <;> exact ⟨by assumption,by assumption⟩
    cases eq : parity (mirror f) with
    | false => exact Or.inr ⟨f,hf,eq⟩
    | true => exact Or.inl ⟨mirror f,opposite,eq⟩
  · by_cases any : ∃ p, ¬P p false ∧ ¬P p true
    · obtain ⟨p,hp⟩ := any
      exact Or.inl (can_choose (fun i d => ¬P i d) no hp parity (fun _ => toggle_parity _ _) true)
    choose f hf using no
    have opposite (i) : P i (mirror f i) := by
      apply Classical.byContradiction
      intro h
      apply any
      refine ⟨i,?_⟩
      have cur := hf i
      cases eq : f i <;> simp [mirror,eq] at h cur ⊢ <;> exact ⟨by assumption,by assumption⟩
    cases eq : parity f with
    | false => exact Or.inr ⟨mirror f,opposite,by simpa [inside,mirror_twice] using eq⟩
    | true => exact Or.inl ⟨f,hf,eq⟩

end MathPapers.Combinatorics.HMTSelectorParity
