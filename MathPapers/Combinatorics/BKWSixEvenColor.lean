import MathPapers.Combinatorics.BKWEvenFactor

/-! The vertices above the leaves use a greedy palette when the degree
bound is at least four. Even degree bounds admit a constructive two-factor
after regular completion. -/
set_option Elab.async false
namespace MathPapers.Combinatorics.BKWSixEvenColor
open BKWCut BKWSixRemainder BKWSixFactorColor BKWSixSubgraph BKWVertexPaint BKWVertexGraph
open BKWVariableLists BKWTotalColoring BKWRegularize
variable {n m : ℕ}

def upperLists (n D : ℕ) : Input n (Fin (budget D-2)) := Vector.replicate n (List.finRange _)

theorem upper_card (D : ℕ) (x : Fin n) : (pal (upperLists n D) x).card = budget D-2 := by
  have eq (k : ℕ) : (List.finRange k).toFinset = Finset.univ := by ext; simp
  simp [pal,upperLists,Vector.get,eq]

def highColors (G : Multi n m) (D : ℕ) (h : 4 ≤ D) :=
  let p := drain G (upperLists n D) n Finset.univ
  Vector.ofFn fun x => (p.get x).getD ⟨0,by unfold budget; omega⟩

theorem high_correct (G : Multi n m) (D : ℕ) (h : 4 ≤ D) (bound : ∀ x, (star G x).card ≤ D) (S : Edges m) :
    highProper G (D := D) S (highColors G D h).get := by
  let L := upperLists n D
  let p := drain G L n Finset.univ
  have rd : reducibleOn G Finset.univ L := by
    intro T _ nt
    obtain ⟨v,hv⟩ := nt
    refine ⟨v,hv,?_⟩
    have le := (neighbor_degree G T v).trans (bound v)
    rw [upper_card]
    unfold budget
    omega
  have ok := drain_correct G L n Finset.univ (by simp) rd
  have present (x) : ∃ c, p.get x = some c := by
    obtain ⟨c,_,hc⟩ := List.mem_map.mp (ok.1 x (Finset.mem_univ _))
    exact ⟨c,hc.symm⟩
  intro e _ _
  let x := G.first.get e
  let y := G.second.get e
  have ne := ok.2 x (Finset.mem_univ _) y (Finset.mem_univ _) (show linked G x y from ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
  change p.get x ≠ p.get y at ne
  obtain ⟨a,ha⟩ := present x
  obtain ⟨b,hb⟩ := present y
  rw [ha,hb] at ne
  intro eq
  apply ne
  change (highColors G D h).get x = (highColors G D h).get y at eq
  simp only [highColors,row_get] at eq
  change (p.get x).getD _ = (p.get y).getD _ at eq
  simpa only [ha,hb,Option.getD_some,Option.some.injEq] using congrArg some eq

def colorFactor (G : Multi n m) (D : ℕ) (h : 4 ≤ D) (T : Vector Bool m) :=
  let a := highColors G D h
  fromFactor G (D := D) (by omega) T (fun _ => a.get)

theorem colorFactor_correct (G : Multi n m) (D : ℕ) (h : 4 ≤ D) (bound : ∀ x, (star G x).card ≤ D)
    {T} (fac : BKWTuttePorts.factor G T) :
    ∃ w, colorFactor G D h T = some w ∧ ordinary G w :=
  fromFactor_correct G (D := D) (a := fun _ => (highColors G D h).get) (by omega) bound fac (high_correct G D h bound _)

def colorPorts (G : Multi n m) (D : ℕ) (h : 4 ≤ D) (mate : BKWTuttePorts.Node n m → BKWTuttePorts.Node n m) :=
  colorFactor G D h (BKWTuttePorts.extract mate)

theorem colorPorts_correct (G : Multi n m) (D : ℕ) (h : 4 ≤ D) (bound : ∀ x, (star G x).card ≤ D)
    {mate} (matching : BKWTuttePorts.perfect G mate) :
    ∃ w, colorPorts G D h mate = some w ∧ ordinary G w :=
  colorFactor_correct G D h bound (BKWTuttePorts.extract_correct G matching)

def evenColor (G : Multi n m) (k : ℕ) (h : 2 ≤ k) :=
  let d := BKWSixCompletion.deficit G (2*k)
  let H := BKWSixCompletion.complete G d
  ((BKWEvenFactor.twoFactor H k (by omega)).bind (colorFactor H (2*k) (by omega))).map (BKWSixCompletion.restrictColor d)

theorem even_correct (G : Multi n m) (k : ℕ) (h : 2 ≤ k) (bound : ∀ x, (star G x).card ≤ 2*k) :
    ∃ w, evenColor G k h = some w ∧ ordinary G w := by
  let d := BKWSixCompletion.deficit G (2*k)
  let H := BKWSixCompletion.complete G d
  have reg := BKWSixCompletion.complete_regular G (2*k) bound
  obtain ⟨T,eq,fac⟩ := BKWEvenFactor.twoFactor_correct H (by omega : 0 < k) reg
  obtain ⟨w,hw,pr⟩ := colorFactor_correct H (2*k) (by omega) (fun x => (reg x).le) fac
  refine ⟨_,?_,BKWSixCompletion.restrict_correct G d pr⟩
  change (((BKWEvenFactor.twoFactor H k _).bind (colorFactor H (2*k) _)).map (BKWSixCompletion.restrictColor d)) = _
  rw [eq]; change (colorFactor H (2*k) _ T).map _ = _
  rw [hw]; rfl

end MathPapers.Combinatorics.BKWSixEvenColor
