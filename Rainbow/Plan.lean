import Rainbow.Pivot

/-! An oriented construction certificate. The direction only charges the new edges. -/
namespace Rainbow.Gluing
open Finset
variable {W V C : Type*} [DecidableEq W]

/-- In open mode one can add new spines at the root. In turned mode one
starts with a marked side of a diamond. Both modes allow any sequence of
pages on marked spines. R stores their other endpoints. -/
inductive Plan (a : W) : Bool → Finset W → Finset W → Finset (W × W) → Prop
  | start : Plan a true ∅ {a} ∅
  | turn (b i j : W) (distinct : [a,b,i,j].Nodup) :
      Plan a false {b} {a,b,i,j} {(a,b),(a,i),(b,i),(a,j),(i,j)}
  | spine {R X E} (old : Plan a true R X E) {u : W} (fresh : u ∉ X) :
      Plan a true (insert u R) (insert u X) (insert (a,u) E)
  | page {o R X E} (old : Plan a o R X E) {b u : W} (marked : b ∈ R) (fresh : u ∉ X) :
      Plan a o R (insert u X) (insert (a,u) (insert (b,u) E))

variable {a b i j : W} {R X : Finset W} {E : Finset (W × W)} {o : Bool}

theorem info (p : Plan a o R X E) :
    a ∈ X ∧ R ⊆ X ∧ ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X := by
  induction p with
  | start => simp
  | turn => simp
  | spine old _ ih =>
    refine ⟨mem_insert_of_mem ih.1, insert_subset_insert _ ih.2.1,?_⟩
    intro e h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨mem_insert_of_mem ih.1,mem_insert_self ..⟩
    exact ⟨mem_insert_of_mem (ih.2.2 _ h).1,mem_insert_of_mem (ih.2.2 _ h).2⟩
  | page old marked _ ih =>
    refine ⟨mem_insert_of_mem ih.1,ih.2.1.trans (subset_insert ..),?_⟩
    intro e h
    simp only [mem_insert] at h
    rcases h with rfl|rfl|h
    · exact ⟨mem_insert_of_mem ih.1,mem_insert_self ..⟩
    · exact ⟨mem_insert_of_mem (ih.2.1 marked),mem_insert_self ..⟩
    exact ⟨mem_insert_of_mem (ih.2.2 _ h).1,mem_insert_of_mem (ih.2.2 _ h).2⟩

variable {c : V → V → C} {d : ℕ}

/-- A reservoir of distinctly coloured, extendible edges at x. -/
def Hub (c : V → V → C) (d : ℕ) (x : V) : Prop :=
  ∀ F : Finset C, F.card ≤ d → ∃ y, c x y ∉ F ∧ Rich c d x y

private def State (c : V → V → C) (d : ℕ) (a : W) (o : Bool)
    (R X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ f : W → V, Set.InjOn f ↑X ∧ Set.InjOn (tint c f) ↑E ∧
    (o = true → Hub c d (f a)) ∧ ∀ b ∈ R, Rich c d (f a) (f b)

private lemma initTurn (sc : ∀ u v, c u v = c v u)
    (distinct : [a,b,i,j].Nodup) {x y z w : V} (p : Rich c d x y) (h : Turn c x y z w) :
    State c d a false {b} {a,b,i,j} {(a,b),(a,i),(b,i),(a,j),(i,j)} := by
  let f := fun u : W => if u = a then x else if u = b then y else if u = i then z else w
  simp at distinct
  obtain ⟨⟨ab,ai,aj⟩,⟨bi,bj⟩,ij⟩ := distinct
  have fa : f a = x := by simp [f]
  have fb : f b = y := by simp [f,(Ne.symm ab)]
  have fi : f i = z := by simp [f,(Ne.symm ai),(Ne.symm bi)]
  have fj : f j = w := by simp [f,(Ne.symm aj),(Ne.symm bj),(Ne.symm ij)]
  refine ⟨f,?_,?_,by simp,by simpa [fa,fb] using p⟩
  · obtain ⟨xy,xz,xw,yz,yw,zw⟩ := turn_vertices sc h
    intro s hs t ht e
    simp only [mem_coe,mem_insert,mem_singleton] at hs ht
    rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;>
      simp only [fa,fb,fi,fj] at e <;> first | rfl | exact False.elim (by first
        | exact xy e | exact xy e.symm | exact xz e | exact xz e.symm
        | exact xw e | exact xw e.symm | exact yz e | exact yz e.symm
        | exact yw e | exact yw e.symm | exact zw e | exact zw e.symm)
  · simp [Turn] at h
    obtain ⟨⟨u1,u2,u3,u4⟩,⟨u5,u6,u7⟩,⟨u8,u9⟩,u10⟩ := h
    intro s hs t ht e
    simp only [mem_coe,mem_insert,mem_singleton] at hs ht
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl|rfl <;>
      simp only [tint,fa,fb,fi,fj] at e <;> first | rfl | exact False.elim (by solve_by_elim (maxDepth := 3) [Eq.symm])


private lemma extend {A B : Type*} [DecidableEq A] [DecidableEq B] {s : Finset A}
    {f g : A → B} {u : A} (old : Set.InjOn f ↑s) (agree : ∀ x ∈ s, g x = f x)
    (fresh : g u ∉ s.image f) : Set.InjOn g ↑(insert u s) := by
  intro x hx y hy eq
  rcases mem_insert.mp hx with rfl|ox <;> rcases mem_insert.mp hy with rfl|oy
  · rfl
  · exact (fresh (mem_image.mpr ⟨y,oy,(agree y oy).symm.trans eq.symm⟩)).elim
  · exact (fresh (mem_image.mpr ⟨x,ox,(agree x ox).symm.trans eq⟩)).elim
  · rw [agree x ox,agree y oy] at eq
    exact old ox oy eq

variable [DecidableEq V] [DecidableEq C]

private lemma locate (sc : ∀ u v, c u v = c v u) {x z : V} (p : Pencil c d x z)
    (plan : Plan a o R X E) (size : X.card + E.card ≤ d) : State c d a o R X E := by
  induction plan with
  | start =>
    refine ⟨fun _ => x,?_,by simp,fun _ F hF => ?_,by simp⟩
    · intro i hi j hj _
      exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm
    obtain ⟨y,r,_,f⟩ := p F hF
    exact ⟨y,f,weaken r (by omega)⟩
  | turn b i j dist =>
    obtain ⟨u,v,w,t,r,h⟩ := rich_turn sc p
    exact initTurn sc dist r h
  | @spine R X E old u fresh ih =>
    have sd := card_le_card (subset_insert (a,u) E)
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,vf,ef,hub,rich⟩ := ih (by omega)
    obtain ⟨ha,hr,he⟩ := info old
    let F := (X.image f).image (c (f a)) ∪ E.image (tint c f)
    have lim : F.card ≤ d := (card_union_le _ _).trans
      ((Nat.add_le_add (card_image_le.trans card_image_le) card_image_le).trans (by omega))
    obtain ⟨y,safe,r⟩ := hub rfl F lim
    have free : y ∉ X.image f := fun hy => safe (mem_union_left _ (mem_image_of_mem _ hy))
    let g := Function.update f u y
    have same (s) (hs : s ∈ X) : g s = f s :=
      Function.update_of_ne (show s ≠ u from fun eq => fresh (eq ▸ hs)) _ _
    have read : g u = y := Function.update_self ..
    refine ⟨g,extend vf same (read.symm ▸ free),extend ef (tint_eq he same) ?_,?_,?_⟩
    · change c (g a) (g u) ∉ _
      rw [same a ha,read]
      exact fun h => safe (mem_union_right _ h)
    · rwa [same a ha]
    · intro b' hb
      rw [same a ha]
      rcases mem_insert.mp hb with rfl|hb
      · rwa [read]
      rw [same _ (hr hb)]
      exact rich _ hb
  | @page o R X E old b u marked fresh ih =>
    have sd := card_le_card ((subset_insert (b,u) E).trans (subset_insert (a,u) _))
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,vf,ef,hub,rich⟩ := ih (by omega)
    obtain ⟨ha,hr,he⟩ := info old
    let F := (X.image f).image (c (f a)) ∪ E.image (tint c f)
    have lim : F.card ≤ d := (card_union_le _ _).trans
      ((Nat.add_le_add (card_image_le.trans card_image_le) card_image_le).trans (by omega))
    obtain ⟨y,h,safe,t⟩ := rich b marked F lim
    have free : y ∉ X.image f := fun hy => safe (mem_union_left _ (mem_image_of_mem _ hy))
    let g := Function.update f u y
    have same (s) (hs : s ∈ X) : g s = f s :=
      Function.update_of_ne (show s ≠ u from fun eq => fresh (eq ▸ hs)) _ _
    have read : g u = y := Function.update_self ..
    have step : Set.InjOn (tint c g) ↑(insert (b,u) E) := by
      refine extend ef (tint_eq he same) ?_
      change c (g b) (g u) ∉ _
      rw [same _ (hr marked),read]
      exact fun ht => t (mem_union_right _ ht)
    refine ⟨g,extend vf same (read.symm ▸ free),extend step (fun _ _ => rfl) ?_,?_,?_⟩
    · rw [image_insert]
      intro m
      rcases mem_insert.mp m with eq|m
      · simp only [tint,same a ha,same b (hr marked),read] at eq
        exact h.diff eq
      obtain ⟨e,em,eq⟩ := mem_image.mp m
      rw [tint_eq he same e em] at eq
      change tint c f e = c (g a) (g u) at eq
      rw [same a ha,read] at eq
      exact safe (mem_union_right _ (mem_image.mpr ⟨e,em,eq⟩))
    · rwa [same a ha]
    · intro b' hb
      rw [same a ha,same _ (hr hb)]
      exact rich _ hb

theorem place (sc : ∀ u v, c u v = c v u) {x z : V} (p : Pencil c d x z)
    (plan : Plan a o R X E) (size : X.card + E.card ≤ d) : Rainbow.Copy c X E := by
  obtain ⟨f,vf,ef,_⟩ := locate sc p plan size
  exact ⟨f,vf,ef⟩
end Rainbow.Gluing
