import MathPapers.Combinatorics.CGMNTournament

/-! A parity-reversing involution on edge-disjoint unions of numbered cliques.
The vertices of different cliques may coincide. Each directed edge belongs
to its own clique: its endpoints there determine its orientation. -/
namespace MathPapers.Combinatorics.CGMNParity

open Finset CGMNTournament
variable {b n : ℕ} {k : Fin b → ℕ}

abbrev Family (k : Fin b → ℕ) := ∀ i, Draw (k i)

abbrev Profile (k : Fin b → ℕ) := ∀ i, Fin (k i) → ℕ

abbrev Pair (k : Fin b → ℕ) := Σ i, Fin (k i) × Fin (k i)

def profile (d : Family k) : Profile k := fun i => degree (d i)

def totalDegree (node : ∀ i, Fin (k i) ↪ Fin n) (d : Family k) (v : Fin n) :=
  ∑ i, ∑ x, if node i x = v then profile d i x else 0

def transitive (d : Family k) := ∀ i, ordered (d i)

def totalBackwards (d : Family k) := ∑ i, backwards (d i)

def totalSign (d : Family k) : ℤ := ∏ i, sign (d i)

theorem sign_parity (d : Family k) : totalSign d = if totalBackwards d % 2 = 0 then 1 else -1 := by
  calc
    totalSign d = (-1 : ℤ)^totalBackwards d := by simp only [totalSign,totalBackwards,sign_backwards,prod_pow_eq_pow_sum]
    _ = _ := by simp only [neg_one_pow_eq_ite,Nat.even_iff]

def collision (g : Profile k) (z : Pair k) := z.2.1 ≠ z.2.2 ∧ g z.1 z.2.1 = g z.1 z.2.2

theorem bad_iff_collision (d : Family k) : ¬transitive d ↔ ∃ z, collision (profile d) z := by
  classical
  constructor
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨a,b,ne,eq⟩ := repeated_of_not_ordered _ hi
    exact ⟨⟨i,a,b⟩,ne,eq⟩
  · rintro ⟨⟨i,a,b⟩,ne,h⟩ all
    exact ne ((ordered_iff _).1 (all i) h)

noncomputable def choice (g : Profile k) : Option (Pair k) := by
  classical
  exact if h : ∃ z, collision g z then some h.choose else none

theorem choice_spec (g : Profile k) {z} (h : choice g = some z) : collision g z := by
  classical
  unfold choice at h
  split at h
  next v => exact (Option.some.inj h) ▸ v.choose_spec
  next => contradiction

theorem choice_some (d : Family k) (h : ¬transitive d) : ∃ z, choice (profile d) = some z := by
  classical
  have yes := (bad_iff_collision d).1 h
  exact ⟨yes.choose,by simp [choice,yes]⟩

def flipAt (d : Family k) (z : Pair k) : Family k :=
  Function.update d z.1 (relabel (d z.1) (Equiv.swap z.2.1 z.2.2))

theorem flip_profile (d : Family k) (z : Pair k) (h : collision (profile d) z) :
    profile (flipAt d z) = profile d := by
  funext i
  by_cases eq : i = z.1
  · subst i
    simpa [profile,flipAt] using swap_degrees (d z.1) h.2
  · simp [profile,flipAt,eq]

theorem flip_twice (d : Family k) (z : Pair k) : flipAt (flipAt d z) z = d := by
  funext i
  by_cases eq : i = z.1
  · subst i
    simp [flipAt,swap_twice]
  · simp [flipAt,eq]

theorem flip_sign (d : Family k) (z : Pair k) (ne : z.2.1 ≠ z.2.2) :
    totalSign (flipAt d z) = -totalSign d := by
  unfold totalSign
  rw [← prod_erase_mul _ _ (mem_univ z.1),← prod_erase_mul _ (fun i => sign (d i)) (mem_univ z.1)]
  have outside : ∏ i ∈ (univ.erase z.1), sign (flipAt d z i) =
      ∏ i ∈ (univ.erase z.1), sign (d i) := by
    apply prod_congr rfl
    intro i hi
    simp [flipAt,(mem_erase.mp hi).1]
  rw [outside]
  simp [flipAt,sign_swap _ ne]

noncomputable def toggle (d : Family k) : Family k :=
  match choice (profile d) with
  | none => d
  | some z => flipAt d z

theorem toggle_profile (d : Family k) : profile (toggle d) = profile d := by
  cases h : choice (profile d) with
  | none => simp [toggle,h]
  | some z => exact (show toggle d = flipAt d z by simp [toggle,h]) ▸ flip_profile d z (choice_spec _ h)

theorem toggle_twice (d : Family k) : toggle (toggle d) = d := by
  unfold toggle
  change (match choice (profile (toggle d)) with | none => toggle d | some z => flipAt (toggle d) z) = d
  rw [toggle_profile]
  cases h : choice (profile d) with
  | none => simp [toggle,h]
  | some z => simp [toggle,h,flip_twice]

theorem toggle_sign (d : Family k) (h : ¬transitive d) : totalSign (toggle d) = -totalSign d := by
  obtain ⟨z,hz⟩ := choice_some d h
  simpa only [toggle,hz] using flip_sign d z (choice_spec _ hz).1

theorem toggle_degree (node : ∀ i, Fin (k i) ↪ Fin n) (d : Family k) :
    totalDegree node (toggle d) = totalDegree node d := by
  funext v
  simp only [totalDegree,toggle_profile]

theorem toggle_bad (d : Family k) : ¬transitive (toggle d) ↔ ¬transitive d := by
  rw [bad_iff_collision,bad_iff_collision,toggle_profile]

theorem toggle_parity (d : Family k) (h : ¬transitive d) :
    totalBackwards (toggle d) % 2 = 1 - totalBackwards d % 2 := by
  have eq := toggle_sign d h
  simp only [sign_parity] at eq
  split at eq <;> split at eq <;> omega


noncomputable def orientations (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ) (parity : ℕ) :
    Finset (Family k) := by
  classical
  letI : Fintype (Family k) := Fintype.ofFinite _
  exact univ.filter (fun d => totalDegree node d = ρ ∧ totalBackwards d % 2 = parity)

theorem mem_orientations (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ) (p : ℕ) (d : Family k) :
    d ∈ orientations node ρ p ↔ totalDegree node d = ρ ∧ totalBackwards d % 2 = p := by
  classical
  simp [orientations]

noncomputable def nontransitive (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ) (parity : ℕ) :=
  by classical exact (orientations node ρ parity).filter (fun d => ¬transitive d)

theorem mem_nontransitive (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ) (p : ℕ) (d : Family k) :
    d ∈ nontransitive node ρ p ↔ (totalDegree node d = ρ ∧ totalBackwards d % 2 = p) ∧ ¬transitive d := by
  classical
  simp [nontransitive,mem_orientations]

theorem lemma_10 (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ) :
    (nontransitive node ρ 0).card = (nontransitive node ρ 1).card := by
  classical
  have maps (p q : ℕ) (h : 1 - p = q) (d : Family k) (hm : d ∈ nontransitive node ρ p) :
      toggle d ∈ nontransitive node ρ q := by
    obtain ⟨⟨deg,par⟩,bad⟩ := (mem_nontransitive _ _ _ _).1 hm
    exact (mem_nontransitive _ _ _ _).2 ⟨⟨(toggle_degree _ _).trans deg,by rw [toggle_parity _ bad,par,h]⟩,(toggle_bad _).2 bad⟩
  exact card_bij' (fun d _ => toggle d) (fun d _ => toggle d)
    (maps 0 1 rfl) (maps 1 0 rfl) (fun d _ => toggle_twice d) (fun d _ => toggle_twice d)

theorem conditioned_count (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ) (d : Family k)
    (valid : totalDegree node d = ρ ∧ transitive d)
    (unique : ∀ f, totalDegree node f = ρ ∧ transitive f → f = d) (p : ℕ) :
    (orientations node ρ p).card = (nontransitive node ρ p).card +
      (if totalBackwards d % 2 = p then 1 else 0) := by
  classical
  let S := orientations node ρ p
  have split := filter_card_add_filter_neg_card_eq_card (s:=S) transitive
  change _ + (nontransitive node ρ p).card = (orientations node ρ p).card at split
  rw [← split,add_comm]
  congr 1
  by_cases par : totalBackwards d % 2 = p
  · have eq : S.filter transitive = {d} := by
      ext f
      simp only [S,mem_filter,mem_orientations,mem_singleton]
      exact ⟨fun h => unique _ ⟨h.1.1,h.2⟩, fun h => h ▸ ⟨⟨valid.1,par⟩,valid.2⟩⟩
    simp [eq,par]
  · have eq : S.filter transitive = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro f hf
      obtain ⟨⟨deg,hp⟩,tr⟩ := (show (totalDegree node f = ρ ∧ totalBackwards f % 2 = p) ∧ transitive f by
        simpa [S,mem_orientations] using hf)
      exact par (unique _ ⟨deg,tr⟩ ▸ hp)
    simp [eq,par]

theorem corollary_unique (node : ∀ i, Fin (k i) ↪ Fin n) (ρ : Fin n → ℕ)
    (unique : ∃! d : Family k, totalDegree node d = ρ ∧ transitive d) :
    |((orientations node ρ 0).card : ℤ) - (orientations node ρ 1).card| = 1 := by
  obtain ⟨d,h,only⟩ := unique
  rw [conditioned_count node ρ d h only 0, conditioned_count node ρ d h only 1, lemma_10]
  have two := Nat.mod_lt (totalBackwards d) (by decide : 0 < 2)
  by_cases even : totalBackwards d % 2 = 0
  · simp [even]
  · have odd : totalBackwards d % 2 = 1 := by omega
    simp [odd]

end MathPapers.Combinatorics.CGMNParity
