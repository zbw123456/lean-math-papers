import MathPapers.Combinatorics.BKWBouquetTight

/-! Colour each component away from the prescribed centre. Components
that miss the centre can still be tight bipartite blocks. -/
namespace MathPapers.Combinatorics.BKWBouquetVertices
open Finset BKWCut BKWVariableLists BKWVertexGraph BKWShannon BKWSectionSeven
open BKWVertexTheorem BKWVertexPaint BKWBouquetBalance BKWBouquetTight
variable {n m : ℕ} {C : Type*} [DecidableEq C]
set_option Elab.async false
set_option maxHeartbeats 650000

def rest (z : Fin n) : Nodes n := univ \ {z}

def sufficientAway (G : Multi n m) (z : Fin n) (L : Input n C) :=
  ∀ x, x≠z → (nbr G univ x).card≤(pal L x).card ∧
    ((pal L x).card≤(nbr G univ x).card → (star G x).card=maxDegree G ∧ (nbr G univ x).card=2)

def exceptional (G : Multi n m) (z : Fin n) :=
  ¬ ((star G z).card=maxDegree G ∧ (nbr G univ z).card=2)

def pieces (G : Multi n m) (U : Nodes n) (L : Input n C) : Paint n C :=
  Vector.ofFn fun x => (piece G (component G U x) L).get x

theorem pieces_ok (G : Multi n m) (U : Nodes n) (L : Input n C)
    (suf : BKWVertexPaint.sufficient G U L) (good : ∀ x∈U, qualifies G (component G U x) L) :
    valid G U L (pieces G U L) := by
  let D := fun x => component G U x
  have ok (x) (hx : x∈U) : valid G (D x) L (piece G (D x) L) := by
    obtain ⟨_,sub,_⟩ := component_spec G U hx
    exact piece_correct G _ (component_connected G _ _) L
      (fun z hz => (card_le_card (filter_subset_filter _ sub)).trans (suf z (sub hz))) (good x hx)
  have get (x) : (pieces G U L).get x = (piece G (D x) L).get x := by simp [pieces,D,Vector.get]
  constructor
  · intro x hx
    rw [get]
    exact (ok x hx).1 x (component_spec G _ hx).1
  · intro x hx y hy adj
    obtain ⟨xx,_,cl⟩ := component_spec G U hx
    have xy := cl x xx y hy adj
    have eq : D y=D x := component_eq_of_mem G hx xy
    rw [get,get,eq]
    exact (ok x hx).2 x xx y xy adj

theorem room (G : Multi n m) (z : Fin n) (L : Input n C) (h : sufficientAway G z L)
    (p : Paint n C) (x : Fin n) (hx : x∈rest z) :
    (nbr G (rest z) x).card≤(pal (residual G {z} L p) x).card ∧
    ((pal (residual G {z} L p) x).card≤(nbr G (rest z) x).card →
      (star G x).card=maxDegree G ∧ (nbr G univ x).card=2) := by
  have ne : x≠z := by simpa [rest] using hx
  obtain ⟨bound,eq⟩ := h x ne
  have split := nbr_split G univ {z} (subset_univ _) x
  have lim := used_le G {z} p x
  have a := Finset.card_le_card_sdiff_add_card (s:=pal L x) (t:=used G {z} p x)
  rw [pal_residual]
  unfold rest
  exact ⟨by omega,fun lt => eq (by omega)⟩

theorem good (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (z : Fin n) (nz : exceptional G z) (L : Input n C) (h : sufficientAway G z L)
    (p : Paint n C) (x : Fin n) (hx : x∈rest z) :
    qualifies G (component G (rest z) x) (residual G {z} L p) := by
  let D := component G (rest z) x
  obtain ⟨inD,sub,closed⟩ := component_spec G (rest z) hx
  by_cases extra : ∃ y∈D, (nbr G D y).card < (pal (residual G {z} L p) y).card
  · exact Or.inl extra
  push_neg at extra
  have iso : isolated G z D :=
    ⟨fun hz => by simpa [rest] using sub hz,
      fun a ha b ne => closed a ha b (by simp [rest,ne])⟩
  have all (y) (hy : y∈D) : (star G y).card=maxDegree G ∧ (nbr G univ y).card=2 :=
    (room G z L h p y (sub hy)).2 ((extra y hy).trans (card_le_card (filter_subset_filter _ sub)))
  have none : ¬∃ y∈D, linked G z y :=
    fun touch => nz (tight G s bp z D iso (fun y hy => (all y hy).1) (fun y hy => (all y hy).2) touch)
  refine Or.inr (BKWSupportLists.good_block G inD (component_connected G _ x)
    (fun a _ b _ => bp a (mem_univ _) b (mem_univ _)) ?_)
  intro y hy
  rw [← (all y hy).2]
  apply card_le_card
  intro u hu
  have link := (mem_filter.mp hu).2
  have ne : u≠z := by
    rintro rfl
    exact none ⟨y,hy,BKWVertexGraph.swap G link⟩
  exact mem_filter.mpr ⟨iso.2 y hy u ne link,link⟩

def paint (G : Multi n m) (z : Fin n) (c : C) (L : Input n C) :=
  let p := Vector.replicate n (some c)
  merge {z} p (pieces G (rest z) (residual G {z} L p))

theorem paint_ok (G : Multi n m) (s : Fin n → Bool) (bp : twoColor G univ s)
    (z : Fin n) (nz : exceptional G z) (c : C) (L : Input n C)
    (mem : c∈L.get z) (h : sufficientAway G z L) : valid G univ L (paint G z c L) := by
  let p := Vector.replicate n (some c)
  have old : valid G {z} L p := by
    constructor
    · intro x hx
      rw [mem_singleton] at hx
      subst x
      simpa [p,Vector.get] using mem
    · intro x hx y hy rel
      simp only [mem_singleton] at hx hy
      subst x y
      exact (no_self G z rel).elim
  have tail := pieces_ok G (rest z) (residual G {z} L p)
    (fun x hx => (room G z L h p x hx).1) (good G s bp z nz L h p)
  have ans := merge_valid G _ _ L p _ old tail
  rwa [show {z}∪rest z=univ by simp [rest]] at ans

end MathPapers.Combinatorics.BKWBouquetVertices
