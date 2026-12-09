import MathPapers.Combinatorics.BKWRegularize

/-! The two-slot version of Tutte's matching reduction. Each end of each original
edge has its own port, including the ends of parallel edges. A perfect matching
uses the opposite port or one of the two slots of the incident vertex. -/
namespace MathPapers.Combinatorics.BKWTuttePorts
open BKWCut
variable {n m : ℕ}

abbrev Port (m : ℕ) := Fin m × Bool
abbrev Slot (n : ℕ) := Fin n × Bool
abbrev Node (n m : ℕ) := Sum (Port m) (Slot n)

def atVertex (G : Multi n m) (p : Port m) := if p.2 then G.second.get p.1 else G.first.get p.1

def opp (p : Port m) : Port m := (p.1,!p.2)

def allowed (G : Multi n m) : Node n m → Node n m → Prop
  | .inl p,.inl q => q = opp p
  | .inl p,.inr s | .inr s,.inl p => atVertex G p = s.1
  | .inr _,.inr _ => False

def perfect (G : Multi n m) (mate : Node n m → Node n m) :=
  (∀ a, allowed G a (mate a)) ∧ Function.Involutive mate

def factor (G : Multi n m) (T : Vector Bool m) := ∀ v, (part G T true v).card = 2

def extract (mate : Node n m → Node n m) :=
  Vector.ofFn fun e => (mate (.inl (e,false))).isRight

theorem ports_together (G : Multi n m) {mate} (h : perfect G mate) (e : Fin m) :
    (mate (.inl (e,false))).isRight = (mate (.inl (e,true))).isRight := by
  cases a : mate (.inl (e,false)) with
  | inl p =>
    have hp := h.1 (.inl (e,false))
    rw [a] at hp
    change p = (e,true) at hp
    have inv := h.2 (.inl (e,false))
    rw [a,hp] at inv
    simp [inv]
  | inr s =>
    cases b : mate (.inl (e,true)) with
    | inr => rfl
    | inl p =>
      have hp := h.1 (.inl (e,true))
      rw [b] at hp
      change p = (e,false) at hp
      have inv := h.2 (.inl (e,true))
      rw [b,hp,a] at inv
      contradiction

theorem selected_port (G : Multi n m) {mate} (h : perfect G mate) (e : Fin m) (b : Bool) :
    (extract mate).get e = (mate (.inl (e,b))).isRight := by
  rw [extract,BKWRegularize.row_get]
  cases b
  · rfl
  · exact ports_together G h e

def slotPort (mate : Node n m → Node n m) (s : Slot n) (h : ∃ p, mate (.inr s) = .inl p) : Port m :=
  (mate (.inr s)).getLeft (by obtain ⟨p,hp⟩ := h; simp [hp])

theorem slot_spec (G : Multi n m) {mate} (h : perfect G mate) (s : Slot n) :
    ∃ p, mate (.inr s) = .inl p := by
  have ha := h.1 (.inr s)
  cases eq : mate (.inr s) with
  | inl p => exact ⟨p,rfl⟩
  | inr t => rw [eq] at ha; exact ha.elim

def matePort (G : Multi n m) {mate} (h : perfect G mate) (s : Slot n) := slotPort mate s (slot_spec G h s)

theorem port_value (G : Multi n m) {mate} (h : perfect G mate) (s : Slot n) :
    mate (.inr s) = .inl (matePort G h s) := by
  exact (Sum.inl_getLeft _ _).symm

theorem port_owner (G : Multi n m) {mate} (h : perfect G mate) (s : Slot n) :
    atVertex G (matePort G h s) = s.1 := by
  have := h.1 (.inr s)
  rwa [port_value G h s] at this

theorem port_incident (G : Multi n m) (p : Port m) : incident G (atVertex G p) p.1 := by
  cases h : p.2 <;> simp [atVertex,incident,h]

theorem port_unique (G : Multi n m) (p q : Port m) (edge : p.1 = q.1)
    (owner : atVertex G p = atVertex G q) : p = q := by
  rcases p with ⟨e,b⟩
  rcases q with ⟨f,c⟩
  change e = f at edge
  subst f
  cases b <;> cases c <;> first | rfl | exact False.elim (G.distinct e owner) | exact False.elim (G.distinct e owner.symm)

theorem extract_correct (G : Multi n m) {mate} (h : perfect G mate) : factor G (extract mate) := by
  intro v
  let p := fun b => matePort G h (v,b)
  have different : (p false).1 ≠ (p true).1 := by
    intro eq
    have pp := port_unique G (p false) (p true) eq ((port_owner G h (v,false)).trans (port_owner G h (v,true)).symm)
    have bad := h.2.injective ((port_value G h (v,false)).trans ((congrArg Sum.inl pp).trans (port_value G h (v,true)).symm))
    simp at bad
  have here (b) : (p b).1 ∈ part G (extract mate) true v := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · have hp : atVertex G (p b) = v := port_owner G h (v,b)
      exact hp ▸ port_incident G (p b)
    · rw [selected_port G h _ (p b).2]
      have inv := h.2 (.inr (v,b))
      rw [port_value G h (v,b)] at inv
      change (mate (.inl (p b))).isRight = true
      rw [inv]; rfl
  have eq : part G (extract mate) true v = {(p false).1,(p true).1} := by
    apply Finset.Subset.antisymm _ (Finset.insert_subset (here false) (Finset.singleton_subset_iff.mpr (here true)))
    intro e he
    obtain ⟨inc,sel⟩ := Finset.mem_filter.mp he
    obtain ⟨b,hb⟩ : ∃ b, atVertex G (e,b) = v := (Finset.mem_filter.mp inc).2.elim
      (fun z => ⟨false,z.symm⟩) (fun z => ⟨true,z.symm⟩)
    rw [selected_port G h e b] at sel
    cases hm : mate (.inl (e,b)) with
    | inl t => simp [hm] at sel
    | inr s =>
      have hs := h.1 (.inl (e,b))
      rw [hm] at hs
      have fst : s.1 = v := hs.symm.trans hb
      rcases s with ⟨z,c⟩
      change z = v at fst
      subst z
      have inv := h.2 (.inl (e,b))
      rw [hm,port_value G h (v,c)] at inv
      have ep : (p c).1 = e := congrArg Prod.fst (Sum.inl.inj inv)
      cases c <;> simp [← ep]
  rw [eq,Finset.card_pair different]

end MathPapers.Combinatorics.BKWTuttePorts
