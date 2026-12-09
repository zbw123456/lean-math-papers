import MathPapers.Combinatorics.BKWEvenOrientation

/-! A balanced orientation of a regular graph gives a regular bipartite
graph on its tails and heads. Every colour class meets each side vertex
once. Selecting one class gives a spanning two-factor of the multigraph. -/
namespace MathPapers.Combinatorics.BKWEvenFactor
open BKWCut BKWReference BKWEvenOrientation BKWRegularize
variable {n m : ℕ}

def directed (G : Multi n m) (q : Vector Bool (m+m)) : Graph m :=
  ⟨Vector.ofFn (fun e => (endpoint G q false e).val),Vector.ofFn (fun e => (endpoint G q true e).val)⟩

def paint (G : Multi n m) (q : Vector Bool (m+m)) (k : ℕ) :=
  BKWTheoremThree.solve (directed G q) (Vector.replicate m (List.finRange k))

theorem paint_correct (G : Multi n m) {q : Vector Bool (m+m)} (pr : proper (pairs G) Finset.univ q.get)
    (k) (reg : ∀ x, (star G x).card = 2*k) :
    ∃ w, paint G q k = some w ∧ proper (directed G q) Finset.univ w.get := by
  obtain ⟨w,hw,_,wp⟩ := BKWTheoremThree.theorem_3 (directed G q) (Vector.replicate m (List.finRange k)) (by
    intro e
    have le (c : Bool) : (Finset.univ.filter (fun f => (endpoint G q c f).val = (endpoint G q c e).val)).card ≤ k := by
      simpa only [Fin.val_inj,shore] using (shore_degree G pr k reg c (endpoint G q c e)).le
    have eq : (List.finRange k).toFinset = Finset.univ := by ext; simp
    have listGet : (Vector.replicate m (List.finRange k)).get e = List.finRange k := by simp [Vector.get]
    simpa only [listGet,eq,Finset.card_univ,Fintype.card_fin,directed,fibre,row_get] using max_le (le false) (le true))
  exact ⟨w,hw,wp⟩

theorem shore_inj (G : Multi n m) (q : Vector Bool (m+m)) {k} {w : Vector (Fin k) m}
    (wp : proper (directed G q) Finset.univ w.get) (c x) : (↑(shore G q c x) : Set (Fin m)).InjOn w.get := by
  intro i hi j hj eq
  apply wp i (Finset.mem_univ _) j (Finset.mem_univ _) _ eq
  have same := ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm
  cases c
  · left; simp only [directed,row_get,same]
  · right; simp only [directed,row_get,same]

theorem one_per_shore (G : Multi n m) {q : Vector Bool (m+m)} {k} {w : Vector (Fin k) m}
    (wp : proper (directed G q) Finset.univ w.get) (c x) (size : (shore G q c x).card = k) (t : Fin k) :
    ((shore G q c x).filter (fun e => w.get e = t)).card = 1 := by
  have inj := shore_inj G q wp c x
  have all : (shore G q c x).image w.get = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_image_of_injOn inj,size]
  have mt : t ∈ (shore G q c x).image w.get := all ▸ Finset.mem_univ t
  obtain ⟨e,he,eq⟩ := Finset.mem_image.mp mt
  apply Finset.card_eq_one.mpr
  refine ⟨e,?_⟩
  ext f
  simp only [Finset.mem_filter,Finset.mem_singleton]
  exact ⟨fun h => inj h.1 he (h.2.trans eq.symm),fun h => h ▸ ⟨he,eq⟩⟩

def selectColor {k} (w : Vector (Fin k) m) (t : Fin k) := Vector.ofFn fun e => decide (w.get e = t)

theorem select_factor (G : Multi n m) {q : Vector Bool (m+m)} (pr : proper (pairs G) Finset.univ q.get)
    {k} (reg : ∀ x, (star G x).card = 2*k) {w : Vector (Fin k) m}
    (wp : proper (directed G q) Finset.univ w.get) (t : Fin k) : BKWTuttePorts.factor G (selectColor w t) := by
  intro x
  let A := fun c => (shore G q c x).filter (fun e => w.get e = t)
  have both (c) : (A c).card = 1 := one_per_shore G wp c x (shore_degree G pr k reg c x) t
  have un : A false ∪ A true = part G (selectColor w t) true x := by
    ext e
    cases h : q.get (Fin.castAdd m e) <;>
      simp only [A,shore,endpoint,part,star,incident,selectColor,row_get,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
        decide_eq_true_eq,h,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] <;> tauto
  have dis : Disjoint (A false) (A true) := by
    apply Finset.disjoint_left.mpr
    intro e hl hr
    have a := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
    have b := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    cases h : q.get (Fin.castAdd m e) <;> simp [endpoint,h] at a b <;> first | exact G.distinct e (a.trans b.symm) | exact G.distinct e (b.trans a.symm)
  rw [← un,Finset.card_union_of_disjoint dis,both,both]

def twoFactor (G : Multi n m) (k : ℕ) (h : 0 < k) :=
  (orientation G).bind fun q => (paint G q k).map fun w => selectColor w ⟨0,h⟩

theorem twoFactor_correct (G : Multi n m) {k} (h : 0 < k) (reg : ∀ x, (star G x).card = 2*k) :
    ∃ T, twoFactor G k h = some T ∧ BKWTuttePorts.factor G T := by
  obtain ⟨q,hq,pq⟩ := orientation_correct G
  obtain ⟨w,hw,pw⟩ := paint_correct G pq k reg
  exact ⟨_,by simp [twoFactor,hq,hw], select_factor G pq reg pw ⟨0,h⟩⟩

end MathPapers.Combinatorics.BKWEvenFactor
