import Rainbow.Supply

/-! Either a rich edge already admits a turn or its pages make a new rich edge. -/
open Finset
namespace Rainbow.Gluing
open Book
variable {V C : Type*} {c : V → V → C} {x y z w : V} {d e : ℕ}

/-- A diamond with one of its four side edges marked for further pages. -/
def Turn (c : V → V → C) (x y z w : V) : Prop :=
  [c x y,c x z,c y z,c x w,c z w].Nodup

lemma turn_vertices (sc : ∀ u v, c u v = c v u) (t : Turn c x y z w) :
    x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
  simp [Turn] at t
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro rfl; exact t.2.1.1 rfl
  · rintro rfl; exact t.2.2.2 (by rfl)
  · rintro rfl; exact t.2.1.2.2 (sc x z)
  · rintro rfl; exact t.1.1 rfl
  · rintro rfl; exact t.1.2.2.1 rfl
  · rintro rfl; exact t.2.1.2.1 rfl



lemma weaken (p : Rich c d x y) (h : e ≤ d) : Rich c e x y :=
  fun F hF => p F (hF.trans h)

private lemma detour (sc : ∀ u v, c u v = c v u)
    (bad : ¬ ∃ a b i j, Rich c d a b ∧ Turn c a b i j) (p : Rich c d x y)
    (h : Page c x y z) (g : Page c x y w)
    (a : c x z ≠ c x w) (b : c y z ≠ c x w) (f : c x z ≠ c y w)
    (l : c y z ≠ c y w) (j : c z w ≠ c x y) : c z w = c x z ∨ c z w = c x w := by
  by_contra! u
  by_cases k : c z w = c y z
  · have r : c w z ≠ c y w := by rw [sc w z,k]; exact l
    apply bad
    refine ⟨x,y,w,z,p,?_⟩
    rw [sc w z] at r
    simp [Turn,sc w z,g.left.symm,g.right.symm,h.left.symm,j.symm,
      g.diff,a.symm,u.2.symm,f.symm,r.symm,u.1.symm]
  apply bad
  refine ⟨x,y,z,w,p,?_⟩
  simp [Turn,h.left.symm,h.right.symm,g.left.symm,j.symm,h.diff,a,u.1.symm,b,Ne.symm k,u.2.symm]

/-- Extension of the page-joining argument for the gem. -/
private lemma join (sc : ∀ u v, c u v = c v u)
    (bad : ¬ ∃ a b i j, Rich c d a b ∧ Turn c a b i j) (p : Rich c d x y)
    (h : Page c x y z) (g : Page c x y w)
    (a : c x z ≠ c x w) (b : c y z ≠ c x w) (f : c x z ≠ c y w)
    (l : c y z ≠ c y w) : c z w = c x y := by
  by_contra j
  have m := detour sc bad p h g a b f l j
  have n := detour sc bad (rich_flip sc p) (page_flip sc h) (page_flip sc g)
    l f b a (by rw [sc y x]; exact j)
  rcases m with m|m <;> rcases n with n|n <;> have eq := m.symm.trans n
  · exact h.diff eq
  · exact f eq
  · exact b eq.symm
  · exact g.diff eq

/-- The new spine zx inherits the palette freedom of the original pencil. -/
private lemma rotate (sc : ∀ u v, c u v = c v u)
    (bad : ¬ ∃ a b i j, Rich c d a b ∧ Turn c a b i j)
    (p : Pencil c d x z) : Rich c d z x := by
  classical
  intro F hF
  obtain ⟨y,r,h,xy⟩ := p F hF
  let J := insert (c x z) (insert (c y z) F)
  have size : J.card ≤ d+2 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right hF _)) _)
  obtain ⟨w,g,s,t⟩ := r J size
  simp [J] at s t
  have eq := join sc bad (weaken r (by omega)) h g (Ne.symm s.1) (Ne.symm s.2.1) (Ne.symm t.1) (Ne.symm t.2.1)
  refine ⟨w,⟨fun e => s.1 (by rw [e]),g.xv,?_,?_,?_⟩,by rwa [eq],s.2.2⟩
  · rw [eq]; exact g.left.symm
  · rw [eq,sc z x]; exact h.left.symm
  · rw [sc z x]; exact s.1

theorem rich_turn (sc : ∀ u v, c u v = c v u) (p : Pencil c d x z) :
    ∃ a b i j, Rich c d a b ∧ Turn c a b i j := by
  classical
  by_contra bad
  have new := rotate sc bad p
  obtain ⟨y,r,h,_⟩ := p ∅ (by simp)
  obtain ⟨w,g,s,t⟩ := r {c x z,c y z} ((card_insert_le _ _).trans (by simp))
  simp at s t
  have eq := join sc bad (weaken r (by omega)) h g (Ne.symm s.1) (Ne.symm s.2) (Ne.symm t.1) (Ne.symm t.2)
  apply bad
  refine ⟨z,x,w,y,new,?_⟩
  unfold Turn
  rw [sc z x,eq,sc z y,sc w y]
  simp [h.left,(Ne.symm s.1),h.diff,(Ne.symm t.1),g.left.symm,h.right.symm,g.right.symm,
    s.2,g.diff,(Ne.symm t.2)]

end Rainbow.Gluing
