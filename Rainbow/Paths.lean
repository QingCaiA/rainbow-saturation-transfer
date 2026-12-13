import Rainbow.Root
import Rainbow.Layers

/-! A common edge with both ends of base degree at most two. -/
namespace Rainbow.Canopy
open Finset
set_option linter.unusedSectionVars false

variable {W C V : Type*} [DecidableEq W] {G : W → W → Prop} {S : Finset W}
  {a u v w t : W} {c : W → W → C}

def BaseVertex (S : Finset W) (a u : W) := u ∈ S ∧ a ≠ u

structure Four (G : W → W → Prop) (S : Finset W) (a u v w t : W) : Prop where
  first : BaseVertex S a u
  second : BaseVertex S a v
  third : BaseVertex S a w
  last : BaseVertex S a t
  distinct : [u,v,w,t].Nodup
  e : G u v
  f : G v w
  g : G w t

def Miss (i j x y : W) := ¬ ((i=x ∧ j=y) ∨ (i=y ∧ j=x))

def Low (G : W → W → Prop) (S : Finset W) (a i j : W) : Prop :=
  BaseVertex S a i → ∀ x y, BaseVertex S a x → BaseVertex S a y →
    G i x → G i y → x ≠ j → y ≠ j → x = y

/-- No one undirected edge belongs to every four-vertex path off a. -/
def Scattered (G : W → W → Prop) (S : Finset W) (a : W) : Prop :=
  ∀ i j : W, ∃ u v w t, Four G S a u v w t ∧ Miss i j u v ∧ Miss i j v w ∧ Miss i j w t

/-- For each pair with at most one further base neighbour at either
endpoint, some base path avoids the pair as an edge. -/
def Branching (G : W → W → Prop) (S : Finset W) (a : W) : Prop :=
  ∀ i j : W, Low G S a i j → Low G S a j i →
    ∃ u v w t, Four G S a u v w t ∧ Miss i j u v ∧ Miss i j v w ∧ Miss i j w t

theorem broaden (h : Scattered G S a) : Branching G S a := fun i j _ _ => h i j

def RainbowOn (c : W → W → C) (G : W → W → Prop) (S : Finset W) :=
  ∀ i ∈ S, ∀ j ∈ S, G i j → ∀ x ∈ S, ∀ y ∈ S, G x y →
    c i j = c x y → (i=x ∧ j=y) ∨ (i=y ∧ j=x)

lemma fork (R : RainbowOn c G S) (hx : u ∈ S) (hy : v ∈ S) (hz : w ∈ S)
    (xy : G u v) (xz : G u w) (ne : v ≠ w) : c u v ≠ c u w := by
  intro e
  rcases R _ hx _ hy xy _ hx _ hz xz e with h|h
  · exact ne h.2
  exact ne (h.2.trans h.1)

lemma initial (test : Branching G S a) : ∃ u v w t, Four G S a u v w t := by
  have h : Low G S a a a := fun ha => (ha.2 rfl).elim
  obtain ⟨u,v,w,t,p,_⟩ := test a a h h
  exact ⟨u,v,w,t,p⟩

/-- A unique exceptional colour on the paths suffices if both
endpoints of its used edge have at most one other neighbour. -/
lemma pin {E : W → W → Prop} (R : RainbowOn c G S) (test : Branching G S a) (m : C)
    (hit : ∀ u v w t, Four G S a u v w t → E u v ∨ E v w ∨ E w t)
    (low : ∀ x y, BaseVertex S a x → BaseVertex S a y → G x y → E x y →
      c x y = m ∧ Low G S a x y ∧ Low G S a y x) : False := by
  have no (i) (hi : BaseVertex S a i) (j) (hj : BaseVertex S a j) (ij : G i j) (e : E i j) : False := by
    obtain ⟨ijm,l,r⟩ := low i j hi hj ij e
    obtain ⟨x,y,z,b,path,g,h,k⟩ := test i j l r
    have force (x) (hx : BaseVertex S a x) (y) (hy : BaseVertex S a y) (xy : G x y)
        (diff : Miss i j x y) (r : E x y) :=
      diff (R i hi.1 j hj.1 ij x hx.1 y hy.1 xy (ijm.trans (low x y hx hy xy r).1.symm))
    rcases hit _ _ _ _ path with a'|a'|a'
    · exact force _ path.first _ path.second path.e g a'
    · exact force _ path.second _ path.third path.f h a'
    exact force _ path.third _ path.last path.g k a'
  obtain ⟨i,j,k,l,path⟩ := initial test
  rcases hit _ _ _ _ path with e|e|e
  · exact no _ path.first _ path.second path.e e
  · exact no _ path.second _ path.third path.f e
  exact no _ path.third _ path.last path.g e

lemma colours (R : RainbowOn c G S) (p : Four G S a u v w t) :
    c u v ≠ c v w ∧ c u v ≠ c w t ∧ c v w ≠ c w t := by
  have d := p.distinct
  simp at d
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · exact (R _ p.first.1 _ p.second.1 p.e _ p.second.1 _ p.third.1 p.f e).elim
      (fun h => d.1.1 h.1) (fun h => d.1.2.1 h.1)
  · exact (R _ p.first.1 _ p.second.1 p.e _ p.third.1 _ p.last.1 p.g e).elim
      (fun h => d.1.2.1 h.1) (fun h => d.1.2.2 h.1)
  exact (R _ p.second.1 _ p.third.1 p.f _ p.third.1 _ p.last.1 p.g e).elim
    (fun h => d.2.1.1 h.1) (fun h => d.2.1.2 h.1)

lemma few_colours (R : RainbowOn c G S) (test : Branching G S a) (i j k : C)
    (bound : ∀ x y, BaseVertex S a x → BaseVertex S a y → G x y →
      c x y = i ∨ c x y = j ∨ c x y = k) : False := by
  classical
  let F : Finset C := {i,j,k}
  have full (x y z b) (p : Four G S a x y z b) :
      F = {c x y,c y z,c z b} := by
    have d := colours R p
    have sub : ({c x y,c y z,c z b}:Finset C) ⊆ F := by
      simp only [F,insert_subset_iff,mem_insert,mem_singleton,singleton_subset_iff]
      exact ⟨bound _ _ p.first p.second p.e,bound _ _ p.second p.third p.f,
        bound _ _ p.third p.last p.g⟩
    refine (eq_of_subset_of_card_le sub ?_).symm
    rw [show ({c x y,c y z,c z b}:Finset C).card = 3 by simp [d.1,d.2.1,d.2.2]]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  obtain ⟨x,y,z,b,p⟩ := initial test
  have covers (i j) (hi : BaseVertex S a i) (hj : BaseVertex S a j) (ij : G i j) :
      ((i=x ∧ j=y) ∨ (i=y ∧ j=x)) ∨ ((i=y ∧ j=z) ∨ (i=z ∧ j=y)) ∨
        ((i=z ∧ j=b) ∨ (i=b ∧ j=z)) := by
    have h : c i j ∈ F := by simpa [F] using bound i j hi hj ij
    rw [full _ _ _ _ p] at h
    simp only [mem_insert,mem_singleton] at h
    exact h.imp (R i hi.1 j hj.1 ij _ p.first.1 _ p.second.1 p.e)
      (Or.imp (R i hi.1 j hj.1 ij _ p.second.1 _ p.third.1 p.f)
        (R i hi.1 j hj.1 ij _ p.third.1 _ p.last.1 p.g))
  have d := p.distinct
  simp at d
  have l : Low G S a x y := by
    intro _ u v hu _ xu _ ne _
    have h := covers _ _ p.first hu xu
    simp [d.1.1,d.1.2.1,d.1.2.2,ne] at h
  have r : Low G S a y x := by
    intro _ u v hu hv yu yv ne ne'
    have h := covers _ _ p.second hu yu
    have h' := covers _ _ p.second hv yv
    simp [Ne.symm d.1.1,d.2.1.1,d.2.1.2,ne,ne'] at h h'
    exact h.trans h'.symm
  obtain ⟨u,v,w,t,a',m,n,o⟩ := test x y l r
  have h : c x y ∈ F := by simpa [F] using bound _ _ p.first p.second p.e
  rw [full _ _ _ _ a'] at h
  simp only [mem_insert,mem_singleton] at h
  have use := R x p.first.1 y p.second.1 p.e
  exact h.elim (fun q => m (use _ a'.first.1 _ a'.second.1 a'.e q)) (fun q =>
    q.elim (fun e => n (use _ a'.second.1 _ a'.third.1 a'.f e))
      (fun e => o (use _ a'.third.1 _ a'.last.1 a'.g e)))

end Rainbow.Canopy
