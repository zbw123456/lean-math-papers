import MathPapers.Combinatorics.BKWVertexGraph
import Mathlib.Data.Finset.Powerset

/-! A nonseparating pair for the uniform-palette, minimum-degree-three case.
Maximality is used only in the existence proof. The solver tests pairs of vertices. -/
namespace MathPapers.Combinatorics.BKWBlockPair

open BKWCut BKWVertexGraph
variable {n m : ℕ}

def wedge (G : Multi n m) (S : Nodes n) (a b : Fin n) :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬linked G a b ∧ ∃ z ∈ S, linked G z a ∧ linked G z b

theorem wedge_exists (G : Multi n m) {S : Nodes n} (con : connected G S) (nc : ¬clique G S) :
    ∃ a b, wedge G S a b := by
  unfold clique at nc
  push_neg at nc
  obtain ⟨a,ha,b,hb,ab,miss⟩ := nc
  let T := insert a (nbr G S a)
  have sub : T ⊆ S := Finset.insert_subset ha (Finset.filter_subset _ _)
  have bn : b ∉ T := by simp [T,nbr,Ne.symm ab,miss]
  have ne : T ≠ S := fun eq => bn (eq ▸ hb)
  obtain ⟨z,hz,y,ys,yt,zy⟩ := con T sub ⟨a,Finset.mem_insert_self ..⟩ ne
  have ay : ¬linked G a y := fun h => yt (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ys,h⟩))
  have az : linked G a z := by
    rcases Finset.mem_insert.mp hz with rfl | inside
    · exact False.elim (ay zy)
    · exact (Finset.mem_filter.mp inside).2
  exact ⟨a,y,ha,ys,(fun eq => yt (eq ▸ Finset.mem_insert_self a (nbr G S a))),ay,z,sub hz,swap G az,zy⟩

def rest (S : Nodes n) (a b : Fin n) := (S.erase a).erase b

theorem rest_mem {S : Nodes n} {a b x} : x ∈ rest S a b ↔ x ∈ S ∧ x ≠ a ∧ x ≠ b := by
  simp [rest]; tauto

theorem attachment (G : Multi n m) {S K : Nodes n} {a b : Fin n}
    (rob : robust G S) (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b)
    (sub : K ⊆ rest S a b) (non : K.Nonempty)
    (closed : ∀ x ∈ K, ∀ y ∈ rest S a b, linked G x y → y ∈ K) :
    (∃ x ∈ K, linked G x a) ∧ ∃ x ∈ K, linked G x b := by
  have go (p q : Fin n) (hp : p ∈ S) (hq : q ∈ S) (pq : p ≠ q)
      (ord : (p = a ∧ q = b) ∨ (p = b ∧ q = a)) : ∃ x ∈ K, linked G x p := by
    have mem (x) (hx : x ∈ K) := rest_mem.mp (sub hx)
    have sub' : K ⊆ S.erase q := by
      intro x hx
      rcases ord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [mem x hx]
    have pn : p ∉ K := by
      intro h; rcases ord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa using mem _ h
    have ne : K ≠ S.erase q := fun eq => pn (eq ▸ Finset.mem_erase.mpr ⟨pq,hp⟩)
    obtain ⟨x,hx,y,hy,yn,xy⟩ := rob.2 q hq K sub' non ne
    have yp : y = p := Classical.byContradiction fun h => yn (closed x hx y (by
      obtain ⟨nq,ys⟩ := Finset.mem_erase.mp hy
      rcases ord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [rest_mem,ys,nq,h]) xy)
    exact ⟨x,hx,yp ▸ xy⟩
  exact ⟨go a b ha hb ab (Or.inl ⟨rfl,rfl⟩),go b a hb ha ab.symm (Or.inr ⟨rfl,rfl⟩)⟩

theorem erase_twin (G : Multi n m) {T : Nodes n} (con : connected G T) {d j}
    (hj : j ∈ T.erase d)
    (twin : ∀ z ∈ T, linked G d z → z = j ∨ linked G j z) : connected G (T.erase d) := by
  let K := component G (T.erase d) j
  obtain ⟨jk,ks,cl⟩ := component_spec G (T.erase d) hj
  have sub : T ⊆ insert d K := by
    apply connected_subset G con (fun _ h => h) ⟨j,(Finset.mem_erase.mp hj).2,Finset.mem_insert_of_mem jk⟩
    intro x hx y hy adj
    by_cases yd : y = d
    · simp [yd]
    · apply Finset.mem_insert_of_mem
      have hy' := Finset.mem_erase.mpr ⟨yd,hy⟩
      rcases Finset.mem_insert.mp hx with rfl | xk
      · rcases twin y hy adj with rfl | h
        · exact jk
        · exact cl _ jk _ hy' h
      · exact cl _ xk _ hy' adj
  have eq : K = T.erase d := Finset.Subset.antisymm ks fun y hy =>
    (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hy).2)).resolve_left (Finset.mem_erase.mp hy).1
  exact eq ▸ component_connected G _ _

theorem nonseparating_pair (G : Multi n m) {S : Nodes n} (rob : robust G S) (nc : ¬clique G S)
    (degree : ∀ x ∈ S, 3 ≤ (nbr G S x).card) :
    ∃ a b, wedge G S a b ∧ connected G (rest S a b) := by
  classical
  let eligible := fun K : Nodes n => K.Nonempty ∧ connected G K ∧ ∃ a b, wedge G S a b ∧ K ⊆ rest S a b
  let family := S.powerset.filter eligible
  have member {K : Nodes n} (ok : eligible K) : K ∈ family := by
    obtain ⟨a,b,_,sub⟩ := ok.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun x hx => (rest_mem.mp (sub hx)).1),ok⟩
  obtain ⟨p,q,w⟩ := wedge_exists G rob.1 nc
  obtain ⟨z,hz,za,zb⟩ := w.2.2.2.2
  have single : connected G {z} := by
    intro T sub ne diff
    obtain ⟨x,hx⟩ := ne
    have xz := Finset.mem_singleton.mp (sub hx)
    exact False.elim (diff (Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (xz ▸ hx))))
  have initial : eligible {z} := ⟨⟨z,by simp⟩,single,p,q,w,Finset.singleton_subset_iff.mpr
    (rest_mem.mpr ⟨hz,fun eq => no_self G _ (eq ▸ za),fun eq => no_self G _ (eq ▸ zb)⟩)⟩
  obtain ⟨K,kin,largest⟩ := Finset.exists_max_image family Finset.card ⟨_,member initial⟩
  obtain ⟨kn,kcon,a,b,ww,ks⟩ := (Finset.mem_filter.mp kin).2
  have better {x p q} (xn : x ∉ K) (adds : ∃ z ∈ K, linked G z x)
      (w' : wedge G S p q) (sub : insert x K ⊆ rest S p q) : False := by
    obtain ⟨z,hz,adj⟩ := adds
    have ok : eligible (insert x K) := ⟨⟨x,Finset.mem_insert_self ..⟩,connected_insert G kcon hz adj,p,q,w',sub⟩
    have := largest _ (member ok)
    rw [Finset.card_insert_of_not_mem xn] at this
    omega
  have km (x) (h : x ∈ K) := rest_mem.mp (ks h)
  have closed (x) (hx : x ∈ K) (y) (hy : y ∈ rest S a b) (adj : linked G x y) : y ∈ K :=
    Classical.byContradiction fun h => better h ⟨x,hx,adj⟩ ww (Finset.insert_subset hy ks)
  by_cases eq : K = rest S a b
  · exact ⟨a,b,ww,eq ▸ kcon⟩
  obtain ⟨d,dr,dn⟩ := Finset.not_subset.mp (fun h => eq (Finset.Subset.antisymm ks h))
  let D := component G (rest S a b) d
  obtain ⟨dd,ds,dc⟩ := component_spec G (rest S a b) dr
  have dis (x) (hx : x ∈ D) : x ∉ K := by
    intro xk
    exact dn (connected_subset G (component_connected G _ d) ds ⟨x,hx,xk⟩ closed dd)
  have dm (x) (hx : x ∈ D) := rest_mem.mp (ds hx)
  obtain ⟨ka,kb⟩ := attachment G rob ww.1 ww.2.1 ww.2.2.1 ks kn closed
  obtain ⟨da,db⟩ := attachment G rob ww.1 ww.2.1 ww.2.2.1 ds ⟨d,dd⟩ dc
  have an : a ∉ K := fun h => (km a h).2.1 rfl
  have bn : b ∉ K := fun h => (km b h).2.2 rfl
  have improveA {p q} (w' : wedge G S p q) (pn : p ∉ K) (qn : q ∉ K) (ap : a ≠ p) (aq : a ≠ q) :
      False := better an ka w' (Finset.insert_subset (rest_mem.mpr ⟨ww.1,ap,aq⟩)
        (fun x hx => rest_mem.mpr ⟨(km x hx).1,fun e => pn (e ▸ hx),fun e => qn (e ▸ hx)⟩))
  have improveB {p q} (w' : wedge G S p q) (pn : p ∉ K) (qn : q ∉ K) (bp : b ≠ p) (bq : b ≠ q) :
      False := better bn kb w' (Finset.insert_subset (rest_mem.mpr ⟨ww.2.1,bp,bq⟩)
        (fun x hx => rest_mem.mpr ⟨(km x hx).1,fun e => pn (e ▸ hx),fun e => qn (e ▸ hx)⟩))
  have completeD : clique G D := by
    by_contra h
    obtain ⟨p,q,pd,qd,pq,miss,z,zd,zp,zq⟩ := wedge_exists G (component_connected G _ d) h
    exact improveA ⟨(dm p pd).1,(dm q qd).1,pq,miss,z,(dm z zd).1,zp,zq⟩
      (dis p pd) (dis q qd) (dm p pd).2.1.symm (dm q qd).2.1.symm
  have allA (x) (xd : x ∈ D) : linked G x a := by
    by_contra miss
    obtain ⟨z,zd,za⟩ := da
    have zx : z ≠ x := fun e => miss (e ▸ za)
    exact improveB ⟨(dm x xd).1,ww.1,(dm x xd).2.1,miss,z,(dm z zd).1,completeD z zd x xd zx,za⟩
      (dis x xd) an (dm x xd).2.2.symm ww.2.2.1.symm
  have allB (x) (xd : x ∈ D) : linked G x b := by
    by_contra miss
    obtain ⟨z,zd,zb⟩ := db
    have zx : z ≠ x := fun e => miss (e ▸ zb)
    exact improveA ⟨(dm x xd).1,ww.2.1,(dm x xd).2.2,miss,z,(dm z zd).1,completeD z zd x xd zx,zb⟩
      (dis x xd) bn (dm x xd).2.1.symm ww.2.2.1
  have other : ∃ j ∈ D, j ≠ d := by
    by_contra! h
    have sub : nbr G S d ⊆ {a,b} := by
      intro z hz
      obtain ⟨zs,adj⟩ := Finset.mem_filter.mp hz
      by_contra zn
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at zn
      exact no_self G _ ((h z (dc d dd z (rest_mem.mpr ⟨zs,zn.1,zn.2⟩) adj)) ▸ adj)
    have := (Finset.card_le_card sub).trans Finset.card_le_two
    have := degree d (dm d dd).1
    omega
  obtain ⟨j,jd,jne⟩ := other
  obtain ⟨c,ck,ca⟩ := ka
  have cd : ¬linked G c d := fun h => dn (closed c ck d dr h)
  have neq : c ≠ d := fun e => dn (e ▸ ck)
  refine ⟨c,d,⟨(km c ck).1,(dm d dd).1,neq,cd,a,ww.1,swap G ca,swap G (allA d dd)⟩,?_⟩
  apply erase_twin G (rob.2 c (km c ck).1) (j := j)
  · exact rest_mem.mpr ⟨(dm j jd).1,fun eq => dis j jd (eq ▸ ck),jne⟩
  · intro z zs adj
    by_cases eq : z = j
    · exact Or.inl eq
    right
    by_cases za : z = a
    · exact za ▸ allA j jd
    by_cases zb : z = b
    · exact zb ▸ allB j jd
    exact completeD j jd z (dc d dd z (rest_mem.mpr ⟨(Finset.mem_erase.mp zs).2,za,zb⟩) adj) (Ne.symm eq)

end MathPapers.Combinatorics.BKWBlockPair
