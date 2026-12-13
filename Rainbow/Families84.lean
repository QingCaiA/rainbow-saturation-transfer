import Rainbow.Separation84

/-! A one-edge deficit, exact degeneracy, and loss against every saturated piece. -/
namespace Rainbow.Link84
open Graph Finset Canopy Hinge
open scoped Classical
variable {W : Type*} {S : Finset W} {G H : W → W → Prop} {a z x u : W}

def Failure (S : Finset W) (H : W → W → Prop) [DecidableRel H] :=
  Connected H S ∧ DegeneracyTwo H S ∧ twiceEdges H S + 8 = 4*S.card ∧
    FiveFourths S H ∧ AllLocal S H

lemma cut_sym (sym : ∀ x y, G x y → G y x) (a z x y : W) (e : cut G a z x y) :
    cut G a z y x :=
  ⟨sym _ _ e.1,fun h => e.2 (h.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩))⟩

lemma test_edge (t : Test H S a z) :
    ∃ x u, Spoke H S a x ∧ Spoke H S a u ∧ H z x ∧ H x u := by
  have step (x u v) (p : Pair H S a z x u v) :
      ∃ x u, Spoke H S a x ∧ Spoke H S a u ∧ H z x ∧ H x u :=
    ⟨x,u,p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1⟩
  rcases t with ⟨x,u,v,_,_,_,_,_,_,_,p,_⟩|⟨x,u,v,_,_,_,_,_,_,_,_,p,_⟩
  · exact step x u v p
  exact step x u v p.1

theorem connected (hs : ∀ x y, H x y → H y x) (ha : a ∈ S) (hz : z ∈ S)
    (all : ∀ y ∈ S, a ≠ y → y ≠ z → H a y)
    (hx : Spoke H S a x) (zx : H z x) : Connected H S := by
  refine ⟨⟨a,ha⟩,?_⟩
  intro T sub ne
  by_contra! no
  have step (i) (hi : i ∈ T) (j) (hj : j ∈ S) (ij : H i j) : j ∈ T :=
    of_not_not fun n => no j hj n i hi (hs _ _ ij)
  obtain ⟨i,hi⟩ := ne
  have root : a ∈ T := by
    by_cases e : a = i
    · rwa [e]
    by_cases u : i = z
    · exact step _ (step i hi x hx.1 (u.symm ▸ zx)) a ha (hs _ _ hx.2)
    exact step i hi a ha (hs _ _ (all i (sub.1 hi) e u))
  apply sub.2
  intro j hj
  by_cases e : a = j
  · rwa [← e]
  by_cases u : j = z
  · rw [u]
    exact step _ (step a root x hx.1 hx.2) z hz (hs _ _ zx)
  exact step a root j hj (all j hj e u)

variable [DecidableEq W]

lemma exact_two [DecidableRel G] [DecidableRel H] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬G x x) (ha : Grown G a S) (hs : ∀ x y, H x y → H y x)
    (inc : ∀ x y, H x y → G x y) (size : 3 ≤ S.card)
    (hx : Spoke H S a x) (hu : Spoke H S a u) (xu : H x u) : DegeneracyTwo H S := by
  constructor
  · intro T sub ne
    obtain ⟨v,hv,bd⟩ := (degeneracy sym loop ((rooted sym loop).mp ha).1 size).1 T sub ne
    refine ⟨v,hv,(card_le_card ?_).trans bd⟩
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,inc _ _ (mem_filter.mp hw).2⟩
  have ax : a ≠ x := fun e => loop _ (e ▸ inc _ _ hx.2)
  have au : a ≠ u := fun e => loop _ (e ▸ inc _ _ hu.2)
  have ux : x ≠ u := fun e => loop _ (e ▸ inc _ _ xu)
  let T : Finset W := {a,x,u}
  refine ⟨T,insert_subset ha.apex.1 (insert_subset hx.1 (singleton_subset_iff.mpr hu.1)),by simp [T],?_⟩
  have two (i j k) (hj : j ∈ T) (hk : k ∈ T) (d : j ≠ k) (e : H i j) (f : H i k) :
      2 ≤ (T.filter (H i)).card :=
    one_lt_card.mpr ⟨j,mem_filter.mpr ⟨hj,e⟩,k,mem_filter.mpr ⟨hk,f⟩,d⟩
  intro i hi
  simp [T] at hi
  rcases hi with rfl|rfl|rfl
  · exact two _ _ _ (by simp [T]) (by simp [T]) ux hx.2 hu.2
  · exact two _ _ _ (by simp [T]) (by simp [T]) au (hs _ _ hx.2) xu
  exact two _ _ _ (by simp [T]) (by simp [T]) ax (hs _ _ hu.2) (hs _ _ xu)

lemma deficit [DecidableRel G] [DecidableRel (cut G a z)] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (ha : Grown G a S) (hz : z ∈ S) (az : a ≠ z) :
    twiceEdges (cut G a z) S + 8 = 4*S.card := by
  let U := S.erase a
  have m := ha.apex.1
  have ne : a ∉ U := not_mem_erase _ _
  have back : insert a U = S := insert_erase m
  have f : U.filter (cut G a z a) = U.erase z := by
    ext y
    rw [mem_filter]
    conv_rhs => rw [mem_erase]
    have ny : y ∈ U → a ≠ y := fun h => (mem_erase.mp h).1.symm
    exact ⟨fun h => ⟨fun t => h.2.2 (.inl ⟨rfl,t⟩),h.1⟩,
      fun h => ⟨h.2,ha.apex.2 y (mem_erase.mp h.2).2 (ny h.2),
        fun e => e.elim (fun t => h.1 t.2) (fun t => az t.1)⟩⟩
  have g : U.filter (G a) = U := filter_true_of_mem fun y hy =>
    ha.apex.2 y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  have eq : twiceEdges (cut G a z) U = twiceEdges G U := by
    apply sum_congr rfl
    intro x hx
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun e => e.elim
      (fun t => (mem_erase.mp hx).1 t.1) (fun t => (mem_erase.mp h.1).1 t.2)⟩⟩
  have d := edge_insert (cut_sym sym a z) (fun i h => loop i h.1) ne
  have e := edge_insert sym loop ne
  rw [back,f,eq] at d
  rw [back,g] at e
  have := card_erase_add_one (show z ∈ U from mem_erase.mpr ⟨az.symm,hz⟩)
  have := (Cone.tree_count sym loop ((rooted sym loop).mp ha).1).2
  omega

theorem failure [DecidableRel G] [DecidableRel (cut G a z)] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (ha : Grown G a S) (hz : z ∈ S) (az : a ≠ z) (size : 3 ≤ S.card)
    (t : Test (cut G a z) S a z)
    (ok : ∀ U ⊆ S, z ∉ U → Grown (cut G a z) a U → Bottleneck (cut G a z) U a) :
    Failure S (cut G a z) := by
  have hs := cut_sym sym a z
  have hl (x) : ¬ cut G a z x x := fun e => loop _ e.1
  have missing : ¬ cut G a z a z := fun e => e.2 (.inl ⟨rfl,rfl⟩)
  have inc (x) (_ : x ∈ S) (y) (_ : y ∈ S) (e : cut G a z x y) := e.1
  have f := transfer sym loop ha hs hl inc ⟨a,ha.apex.1,.inl ⟨z,hz,az,missing,t⟩⟩
  obtain ⟨x,u,hx,hu,zx,xu⟩ := test_edge t
  refine ⟨connected hs ha.apex.1 hz ?_ hx zx,
    exact_two sym loop ha hs (fun _ _ e => e.1) size hx hu xu,
    deficit sym loop ha hz az,f,all_local sym loop ha hs hl inc az missing f ok⟩
  intro y hy ay yz
  exact ⟨ha.apex.2 _ hy ay,fun h => h.elim (fun e => yz e.2) (fun e => az e.1)⟩

theorem three_books (s t u : ℕ) :
    Failure (range (11+s+t+u)) (cut (cone (stars s t)) 0 1) := by
  obtain ⟨sym,loop⟩ := simple (stars s t)
  obtain ⟨g,h⟩ := stars_witness s t u
  exact failure sym loop g (by simp;omega) (by decide) (by simp;omega) h
    (fun _ _ e p => stars_local s t e p)

theorem two_fans (s : ℕ) :
    Failure (range (12+s)) (cut (cone paths) 0 1) := by
  obtain ⟨sym,loop⟩ := simple paths
  obtain ⟨g,h⟩ := paths_witness s
  exact failure sym loop g (by simp;omega) (by decide) (by simp;omega) h
    (fun _ _ e p => paths_local e p)

end Rainbow.Link84
