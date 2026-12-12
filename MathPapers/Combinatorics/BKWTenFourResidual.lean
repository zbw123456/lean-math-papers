import MathPapers.Combinatorics.ACKFourPairBoundary

/-! Four pairs against one pair and two triples. These are the residual
lists when exactly one column of a maximal four-by-six board is full. -/
namespace MathPapers.Combinatorics.BKWTenFourResidual
open Finset HMTPartitionLayers ACKTransversals

def need (i : Fin 3) : ℕ := if i=0 then 2 else 3

def free (L : Fin 4 → Finset ℕ) (x : ℕ) := univ.filter (fun i => x∉L i)

def triples : Fin 6 → Finset (Fin 8) := ![{0,2,5},{0,3,6},{0,4,7},{1,2,6},{1,3,7},{1,4,5}]

def zone : Fin 8 → Fin 3 := ![0,0,1,1,1,2,2,2]

def digit (k : Fin 8) : Fin (need (zone k)) := ⟨![0,1,0,1,2,0,1,2] k,
  (by decide : ∀ i : Fin 8, ![0,1,0,1,2,0,1,2] i < need (zone i)) k⟩

theorem separated (L : Fin 4 → Finset ℕ) (R : Fin 3 → Finset ℕ) (hl : ∀ i, 2≤(L i).card)
    (hr : ∀ i, need i≤(R i).card) (no : ∀ i j, i≠j → Disjoint (R i) (R j)) : hits L R := by
  classical
  let select (i) : Fin (need i) ↪ ↥(R i) := (Fin.castLEEmb (hr i)).trans ((R i).equivFin.symm.toEmbedding)
  let f (k : Fin 8) := (select (zone k) (digit k)).val
  have mem (k) : f k∈R (zone k) := (select _ _).property
  have inj : Function.Injective f := by
    intro x y eq
    have same : zone x=zone y := by
      by_contra ne
      exact disjoint_left.mp (no _ _ ne) (mem x) (eq.symm ▸ mem y)
    have read {u v : Fin 3} (sameRow : u=v) (p : Fin (need u)) (q : Fin (need v))
        (h : (select u p).val=(select v q).val) : p.val=q.val := by
      subst v
      exact congrArg Fin.val ((select u).injective (Subtype.ext h))
    have valx := read same (digit x) (digit y) eq
    exact (by decide : ∀ i j : Fin 8, zone i=zone j → (digit i).val=(digit j).val → i=j) _ _ same valx
  apply HMTPartitionLayers.swap R L
  by_contra bad
  have failed (t : Fin 6) : ∃ j, L j ⊆ (triples t).image f := by
    by_contra! h
    apply bad
    refine ⟨_,fun i => ?_,fun j => not_subset.mp (h j)⟩
    obtain ⟨k,hk,hz⟩ := (by decide : ∀ t : Fin 6, ∀ i : Fin 3, ∃ k∈triples t, zone k=i) t i
    exact ⟨f k,hz ▸ mem k,mem_image.mpr ⟨k,hk,rfl⟩⟩
  choose blocked sub using failed
  have injection : Function.Injective blocked := by
    intro i j eq
    by_contra ne
    have bound := card_le_card (subset_inter (sub i) (eq.symm ▸ sub j))
    rw [←image_inter _ _ inj,card_image_of_injective _ inj] at bound
    have small := (by decide : ∀ i j : Fin 6, i≠j → (triples i ∩ triples j).card≤1) i j ne
    have := hl (blocked i)
    omega
  have := Fintype.card_le_of_injective blocked injection
  simp at this

theorem free_bound (L : Fin 4 → Finset ℕ) (R : Fin 3 → Finset ℕ) (hl : ∀ i, 2≤(L i).card)
    (bad : ¬hits L R) (k : Fin 3) (x : ℕ) (shared : ∀ j, j≠k → x∈R j) (out : x∉R k) :
    (free L x).card+(R k).card≤4 := by
  classical
  have one (z : ↥(R k)) : ∃ i, L i={x,z.val} := by
    by_contra! h
    apply bad (HMTPartitionLayers.swap R L ?_)
    refine ⟨{x,z.val},fun i => ?_,fun j => not_subset.mp (fun sub => h j (eq_of_subset_of_card_le sub ?_))⟩
    · by_cases eq : i=k
      · subst i; exact ⟨z.val,z.property,by simp⟩
      · exact ⟨x,shared i eq,by simp⟩
    · exact (card_insert_le x {z.val}).trans (by simpa using hl j)
  choose row hr using one
  let C := univ.filter fun i => x∈L i
  let lift (z : ↥(R k)) : ↥C := ⟨row z,mem_filter.mpr ⟨mem_univ _,hr z ▸ mem_insert_self _ _⟩⟩
  have injection : Function.Injective lift := by
    intro u v eq
    have rows : row u=row v := congrArg Subtype.val eq
    have sets : ({x,u.val}:Finset ℕ)={x,v.val} := (hr u).symm.trans ((congrArg L rows).trans (hr v))
    have inside : u.val∈({x,v.val} : Finset ℕ) := sets ▸ (by simp : u.val∈({x,u.val} : Finset ℕ))
    rcases (by simpa using inside : u.val=x ∨ u.val=v.val) with same|same
    · exact (out (same ▸ u.property)).elim
    · exact Subtype.ext same
  have bound : (R k).card≤C.card := by simpa using Fintype.card_le_of_injective lift injection
  have sum : C.card+(free L x).card=4 := by
    simpa [C,free] using filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin 4))) (fun i => x∈L i)
  omega

theorem two_free (L : Fin 4 → Finset ℕ) (R : Fin 3 → Finset ℕ) (hl : ∀i, 2≤(L i).card) (x : ℕ)
    (few : (free L x).card≤2) (leftover : ∀i, 2≤((R i).erase x).card) : hits L R := by
  classical
  let F := free L x
  let lists (i : Fin 2) := if h : i.val<F.card then L (F.equivFin.symm ⟨i.val,h⟩).val else range 2
  have sizes (i) : 2≤(lists i).card := by unfold lists; split <;> first | exact hl _ | simp
  obtain ⟨A,hitsF,avoid⟩ := small_sharp (a:=2) (p:=2) (by decide) (by decide : 3<2^2) lists
    (fun i => (R i).erase x) sizes leftover
  refine ⟨insert x A,fun i => ?_,fun j => ?_⟩
  · by_cases active : i∈F
    · let u : ↥F := ⟨i,active⟩
      let q := F.equivFin u
      obtain ⟨z,hz,ok⟩ := hitsF (Fin.castLE few q)
      have eq : lists (Fin.castLE few q)=L i := by
        unfold lists
        rw [dif_pos (show (Fin.castLE few q).val<F.card from q.isLt)]
        change L (F.equivFin.symm (F.equivFin u)).val = L i
        rw [Equiv.symm_apply_apply]
      exact ⟨z,eq ▸ hz,mem_insert_of_mem ok⟩
    · have h : x∈L i := by simpa [F,free] using active
      exact ⟨x,h,mem_insert_self _ _⟩
  · obtain ⟨z,hz,out⟩ := avoid j
    have h := mem_erase.mp hz
    exact ⟨z,h.2,by simpa using And.intro h.1 out⟩

theorem one_free (L : Fin 4 → Finset ℕ) (R : Fin 3 → Finset ℕ) (hl : ∀ i, 2≤(L i).card)
    (hr : ∀ i, need i≤(R i).card) (x : ℕ) (few : (free L x).card≤1) : hits L R := by
  have get : ((R 0).erase x).Nonempty := by
    apply card_pos.mp
    have := Finset.pred_card_le_card_erase (s:=R 0) (a:=x)
    have := hr 0
    change 2≤_ at this
    omega
  obtain ⟨u,hu⟩ := get
  have choose : ∃ c, c≠u ∧ ∀ i∈free L x, c∈L i := by
    by_cases active : (free L x).Nonempty
    · obtain ⟨w,hw⟩ := active
      have positive : ((L w).erase u).Nonempty := by
        apply card_pos.mp
        have low := hl w
        have rem := Finset.pred_card_le_card_erase (s:=L w) (a:=u)
        omega
      obtain ⟨c,hc⟩ := positive
      refine ⟨c,(mem_erase.mp hc).1,fun j hj => ?_⟩
      have eq := card_le_one.mp few j hj w hw
      exact eq.symm ▸ (mem_erase.mp hc).2
    · exact ⟨u+1,by omega,fun i hi => (active ⟨i,hi⟩).elim⟩
  obtain ⟨c,diff,chosen⟩ := choose
  refine ⟨{x,c},fun i => ?_,fun j => ?_⟩
  · by_cases h : x∈L i
    · exact ⟨x,h,by simp⟩
    · exact ⟨c,chosen i (mem_filter.mpr ⟨mem_univ _,h⟩),by simp⟩
  · by_cases eq : j=0
    · subst j; exact ⟨u,(mem_erase.mp hu).2,by simp [(mem_erase.mp hu).1,diff.symm]⟩
    · apply not_subset.mp
      intro sub
      have size := (card_le_card sub).trans (card_insert_le x {c})
      have enough : 3≤(R j).card := by simpa [need,eq] using hr j
      simp only [card_singleton] at size
      omega

theorem weighted (L : Fin 4 → Finset ℕ) (R : Fin 3 → Finset ℕ) (hl : ∀ i, 2≤(L i).card)
    (hr : ∀i, need i≤(R i).card) : hits L R := by
  classical
  by_cases all : ∀ i j, i≠j → Disjoint (R i) (R j)
  · exact separated L R hl hr all
  push_neg at all
  obtain ⟨i,j,ne,overlap⟩ := all
  obtain ⟨x,hi,hj⟩ := not_disjoint_iff.mp overlap
  obtain ⟨k,ki,kj⟩ := (by decide : ∀ i j : Fin 3, i≠j → ∃ k, k≠i ∧ k≠j) i j ne
  have shared (w) (diff : w≠k) : x∈R w := by
    have two := (by decide : ∀ i j k w : Fin 3, i≠j → k≠i → k≠j → w≠k → w=i ∨ w=j) i j k w ne ki kj diff
    rcases two with rfl|rfl <;> assumption
  by_cases common : x∈R k
  · apply HMTPartitionLayers.swap R L
    refine ⟨{x},fun w => ⟨x,by by_cases eq : w=k; exact eq ▸ common; exact shared w eq,by simp⟩,fun i => ?_⟩
    apply not_subset.mp
    intro sub
    have bound := card_le_card sub
    simp at bound
    have := hl i
    omega
  by_contra bad
  have bound := free_bound L R hl bad k x shared common
  by_cases thin : k=0
  · subst k
    have size : 2≤(R 0).card := hr 0
    apply bad (two_free L R hl x (by omega) _)
    intro u
    by_cases eq : u=0
    · subst u; simpa [common] using size
    · have enough : 3≤(R u).card := by simpa [need,eq] using hr u
      have := Finset.pred_card_le_card_erase (s:=R u) (a:=x)
      omega
  · have size : 3≤(R k).card := by simpa [need,thin] using hr k
    exact bad (one_free L R hl hr x (by omega))

end MathPapers.Combinatorics.BKWTenFourResidual
