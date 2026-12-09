import MathPapers.Combinatorics.BKWSixSubgraph

/-! The two colours on the selected edges also determine the colours of
the leaves. Orienting a path by its alternating colours separates two
sources, which expresses the even-path argument without enumerating paths. -/
namespace MathPapers.Combinatorics.BKWSixLeaves
open BKWCut BKWRegularize BKWSixSubgraph BKWBipartitePart BKWReference
variable {n m : ℕ}

def mask (S : Edges m) := Vector.ofFn fun e => decide (e ∈ S)

theorem mask_mem (S : Edges m) (e) : (mask S).get e = true ↔ e ∈ S := by simp [mask,row_get]

theorem part_degree (G : Multi n m) (S : Edges m) (v) : (part G (mask S) true v).card = degree G S v := by
  unfold degree
  congr 1
  ext e
  simp [part,star,edgesAt,mask_mem,and_comm]

def edgeColors (G : Multi n m) (S : Edges m) :=
  BKWTheoremThree.solve (bipartite G (mask S) (Vector.ofFn (computedSide G S))) (Vector.replicate m [false,true])

def proper (G : Multi n m) (S : Edges m) (q : Vector Bool m) :=
  ∀ e ∈ S, ∀ f ∈ S, touch G e f → q.get e = q.get f → e = f

theorem edgeColors_correct (G : Multi n m) (S : Edges m) (ok : admissible G S) :
    ∃ q, edgeColors G S = some q ∧ proper G S q := by
  let F := mask S
  let b := Vector.ofFn (computedSide G S)
  have sep : separated G F b := fun e he => by
    simpa only [b,row_get] using computedSide_correct G S ok.2 e ((mask_mem ..).mp he)
  have le (e) (c) : (fibre (side G F b c) Finset.univ e).card ≤ 2 := by
    cases he : F.get e with
    | false => exact (fibre_private G F b c e he).trans (by decide)
    | true =>
      apply (Finset.card_le_card (fibre_part G F b c e he)).trans
      rw [part_degree]
      exact ok.1 _
  obtain ⟨q,eq,_,pr⟩ := BKWTheoremThree.theorem_3 (bipartite G F b) (Vector.replicate m [false,true]) (by
    intro e
    simpa [Vector.get] using max_le (le e false) (le e true))
  exact ⟨q,eq,fun e he f hf ad => pr e (Finset.mem_univ _) f (Finset.mem_univ _)
    (bip_adj G F b sep ((mask_mem ..).mpr he) ((mask_mem ..).mpr hf) ad)⟩

def missing (G : Multi n m) (S : Edges m) (q : Vector Bool m) (x) :=
  decide (∃ e ∈ S, incident G x e ∧ q.get e = false)

theorem missing_diff (G : Multi n m) (S : Edges m) (q : Vector Bool m) {x e} (one : degree G S x ≤ 1)
    (he : e ∈ S) (inc : incident G x e) : missing G S q x ≠ q.get e := by
  cases h : q.get e with
  | false => simp [missing,show ∃ f ∈ S, incident G x f ∧ q.get f = false from ⟨e,he,inc,h⟩]
  | true =>
    have no : ¬∃ f ∈ S, incident G x f ∧ q.get f = false := by
      rintro ⟨f,hf,incf,hq⟩
      rw [one_edge G one hf he incf inc,h] at hq
      contradiction
    simp [missing,no]

theorem separate_sources {V : Type*} (r : V → V → Prop)
    (uniq : ∀ {a b c}, r a c → r b c → a = b) {x y : V} (ne : x ≠ y)
    (sx : ∀ a, ¬r a x) (sy : ∀ a, ¬r a y) :
    let K := Relation.ReflTransGen r x
    K x ∧ ¬K y ∧ ∀ {a b}, r a b → (K a ↔ K b) := by
  refine ⟨.refl,?_,?_⟩
  · intro h
    obtain eq | ⟨a,_,ay⟩ := h.cases_tail
    · exact ne eq.symm
    · exact sy a ay
  · intro a b ab
    refine ⟨fun h => h.tail ab,fun h => ?_⟩
    obtain rfl | ⟨c,hc,cb⟩ := h.cases_tail
    · exact False.elim (sx a ab)
    · exact uniq cb ab ▸ hc

theorem common_touch (G : Multi n m) {e f x} (a : incident G x e) (b : incident G x f) : touch G e f :=
  a.elim (fun h => Or.inl (h ▸ b)) (fun h => Or.inr (h ▸ b))

theorem leaf_separation (G : Multi n m) {S : Edges m} (ok : admissible G S) (use : useful G S)
    (maxi : ∀ e ∉ S, ¬admissible G (insert e S)) {q} (pr : proper G S q) (e)
    (lx : degree G S (G.first.get e) ≤ 1) (ly : degree G S (G.second.get e) ≤ 1) :
    missing G S q (G.first.get e) ≠ missing G S q (G.second.get e) := by
  classical
  let x := G.first.get e
  let y := G.second.get e
  intro eq
  have miss : e ∉ S := fun he => (use.2 e he).elim (by omega) (by omega)
  apply maxi e miss
  apply add_edge G ok miss (fun z hz => hz.elim (fun h => h ▸ Nat.lt_succ_of_le lx) (fun h => h ▸ Nat.lt_succ_of_le ly))
  obtain ⟨a,ha⟩ := ok.2
  by_cases diff : a x ≠ a y
  · exact ⟨a,ha,diff⟩
  have same := not_ne_iff.mp diff
  let c := missing G S q x
  let b := fun z => if a x = c then a z else !a z
  have hb : sides G S b := by intro f hf; by_cases h : a x = c <;> simp [b,h,ha f hf]
  have atx : b x = c := by cases h : a x <;> cases j : c <;> simp [b,h,j]
  have aty : b y = missing G S q y := by exact (show b y = b x by simp only [b,← same]).trans (atx.trans eq)
  let r := fun u v => ∃ f ∈ S, incident G u f ∧ incident G v f ∧ b u ≠ q.get f ∧ b v = q.get f
  have unique : ∀ {u v w}, r u w → r v w → u = v := by
    rintro u v w ⟨f,hf,uf,wf,nu,ew⟩ ⟨g,hg,vg,wg,nv,ew'⟩
    obtain rfl := pr f hf g hg (common_touch G wf wg) (ew.symm.trans ew')
    have uw : u ≠ w := fun h => nu (h ▸ ew)
    have vw : v ≠ w := fun h => nv (h ▸ ew)
    unfold incident at uf vg wf
    rcases wf with h | h <;> rcases uf with j | j <;> rcases vg with k | k <;> first | exact j.trans k.symm | exact (uw (j.trans h.symm)).elim | exact (vw (k.trans h.symm)).elim
  have source {z} (one : degree G S z ≤ 1) (col : b z = missing G S q z) (u) : ¬r u z := by
    rintro ⟨f,hf,_,zf,_,h⟩
    exact missing_diff G S q one hf zf (col.symm.trans h)
  obtain ⟨hx,hy,cl⟩ := separate_sources r unique (G.distinct e) (source lx atx) (source ly aty)
  let K := Finset.univ.filter (Relation.ReflTransGen r x)
  apply reorient G hb (K := K) _ (by simpa [K] using hx) (by simpa [K] using hy)
  intro f hf
  have sep := hb f hf
  have split : r (G.first.get f) (G.second.get f) ∨ r (G.second.get f) (G.first.get f) := by
    by_cases h : b (G.first.get f) = q.get f
    · exact Or.inr ⟨f,hf,Or.inr rfl,Or.inl rfl,fun j => sep (h.trans j.symm),h⟩
    · left
      refine ⟨f,hf,Or.inl rfl,Or.inr rfl,h,?_⟩
      cases j : b (G.first.get f) <;> cases k : b (G.second.get f) <;> cases l : q.get f <;> simp_all
  simpa only [K,Finset.mem_filter,Finset.mem_univ,true_and] using split.elim (fun h => cl h) (fun h => (cl h).symm)

end MathPapers.Combinatorics.BKWSixLeaves
