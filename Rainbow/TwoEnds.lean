import Rainbow.Collapse
import Rainbow.Criterion

/-! Grow pages on both ends of the four-vertex path. The page step
adapts the original one-spine implementation from Rainbow.Plan. -/
namespace Rainbow.Hinge
open Finset Gluing Filter
set_option linter.unusedSectionVars false
variable {W V C : Type*} [DecidableEq W]

inductive Pattern (a : W) : Finset W → Finset W → Finset (W × W) → Prop
  | seed (b i j e : W) (distinct : [a,b,i,j,e].Nodup) :
      Pattern a {b,e} {a,b,i,j,e} {(a,e),(j,e),(a,b),(i,b),(a,i),(a,j),(i,j)}
  | spine {R X E} (old : Pattern a R X E) {u : W} (fresh : u ∉ X) :
      Pattern a (insert u R) (insert u X) (insert (a,u) E)
  | page {R X E} (old : Pattern a R X E) {b u : W} (marked : b ∈ R) (fresh : u ∉ X) :
      Pattern a R (insert u X) (insert (a,u) (insert (b,u) E))

variable {a b i j e : W} {R X : Finset W} {E : Finset (W × W)} {c : V → V → C} {d : ℕ}

lemma info (p : Pattern a R X E) :
    a ∈ X ∧ R ⊆ X ∧ ∀ u ∈ E, u.1 ∈ X ∧ u.2 ∈ X := by
  induction p with
  | seed b i j e _ => simp [Finset.subset_iff]
  | spine old _ ih =>
    refine ⟨mem_insert_of_mem ih.1, insert_subset_insert _ ih.2.1,?_⟩
    intro e h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨mem_insert_of_mem ih.1,mem_insert_self ..⟩
    exact ⟨mem_insert_of_mem (ih.2.2 _ h).1,mem_insert_of_mem (ih.2.2 _ h).2⟩
  | page old marked _ ih =>
    refine ⟨mem_insert_of_mem ih.1,ih.2.1.trans (subset_insert ..),?_⟩
    intro t h
    simp only [mem_insert] at h
    rcases h with rfl|rfl|h
    · exact ⟨mem_insert_of_mem ih.1,mem_insert_self ..⟩
    · exact ⟨mem_insert_of_mem (ih.2.1 marked),mem_insert_self ..⟩
    exact ⟨mem_insert_of_mem (ih.2.2 _ h).1,mem_insert_of_mem (ih.2.2 _ h).2⟩

private lemma distinct_image {A B : Type*} [DecidableEq A] (l : List A) (f : A → B)
    (h : (l.map f).Nodup) : Set.InjOn f ↑l.toFinset := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    have diff (x : A) (hx : x ∈ l) : f u ≠ f x :=
      fun e => h.1 (List.mem_map.mpr ⟨_,hx,e.symm⟩)
    intro x hx y hy eq
    simp only [mem_coe,List.mem_toFinset,List.mem_cons] at hx hy
    rcases hx with rfl|ox <;> rcases hy with rfl|oy
    · rfl
    · exact (diff y oy eq).elim
    · exact (diff x ox eq.symm).elim
    exact ih h.2 (List.mem_toFinset.mpr ox) (List.mem_toFinset.mpr oy) eq

private lemma vertices (sc : ∀ x y, c x y = c y x) {x y s t z : V}
    (h : [c x z,c t z,c x y,c s y,c x s,c x t,c s t].Nodup) :
    [x,y,s,t,z].Nodup := by
  simp at h ⊢
  obtain ⟨⟨_,zy,_,zs,zt,_⟩,⟨_,_,_,et,_⟩,⟨_,ys,yt,_⟩,⟨bs,_,_⟩,⟨st,si⟩,ti⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro rfl; exact bs (sc ..)
  · rintro rfl; exact ti rfl
  · rintro rfl; exact si (sc ..)
  · rintro rfl; exact et (sc ..)
  · rintro rfl; exact ys rfl
  · rintro rfl; exact yt rfl
  · rintro rfl; exact zy rfl
  · rintro rfl; exact st rfl
  · rintro rfl; exact zs rfl
  · rintro rfl; exact zt rfl

private def State (c : V → V → C) (d : ℕ) (a : W)
    (R X : Finset W) (E : Finset (W × W)) : Prop :=
  ∃ f : W → V, Set.InjOn f ↑X ∧ Set.InjOn (tint c f) ↑E ∧
    Hub c d (f a) ∧ ∀ b ∈ R, Rich c d (f a) (f b)

private lemma start (sc : ∀ x y, c x y = c y x) (p : Frame c d)
    (dist : [a,b,i,j,e].Nodup) :
    State c d a {b,e} {a,b,i,j,e} {(a,e),(j,e),(a,b),(i,b),(a,i),(a,j),(i,j)} := by
  obtain ⟨x,y,s,t,z,hub,r,r',h⟩ := p
  let f (u : W) := if u = a then x else if u = b then y else if u = i then s else if u = j then t else z
  simp at dist
  obtain ⟨⟨ab,ai,aj,ae⟩,⟨bi,bj,be⟩,⟨ij,ie⟩,je⟩ := dist
  have fa : f a = x := by simp [f]
  have fb : f b = y := by simp [f,Ne.symm ab]
  have fi : f i = s := by simp [f,Ne.symm ai,Ne.symm bi]
  have fj : f j = t := by simp [f,Ne.symm aj,Ne.symm bj,Ne.symm ij]
  have fe : f e = z := by simp [f,Ne.symm ae,Ne.symm be,Ne.symm ie,Ne.symm je]
  have vh := vertices sc h
  refine ⟨f,?_,?_,by rwa [fa],?_⟩
  · have ok := distinct_image [a,b,i,j,e] f (by simpa only
        [List.map_cons,List.map_nil,fa,fb,fi,fj,fe] using vh)
    simpa using ok
  · have ok := distinct_image [(a,e),(j,e),(a,b),(i,b),(a,i),(a,j),(i,j)] (tint c f)
      (by simpa only [List.map_cons,List.map_nil,tint,fa,fb,fi,fj,fe] using h)
    simpa using ok
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · rwa [fa,fb]
  rwa [fa,fe]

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


private lemma locate (sc : ∀ x y, c x y = c y x) (p : Frame c d)
    (plan : Pattern a R X E) (size : X.card + E.card ≤ d) : State c d a R X E := by
  induction plan with
  | seed b i j e dist => exact start sc p dist
  | @spine R X E old u fresh ih =>
    have sd := card_le_card (subset_insert (a,u) E)
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,vf,ef,hub,rich⟩ := ih (by omega)
    obtain ⟨ha,hr,he⟩ := info old
    let F := (X.image f).image (c (f a)) ∪ E.image (tint c f)
    have lim : F.card ≤ d := (card_union_le _ _).trans
      ((Nat.add_le_add (card_image_le.trans card_image_le) card_image_le).trans (by omega))
    obtain ⟨y,safe,r⟩ := hub F lim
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
  | @page R X E old b u marked fresh ih =>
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


theorem place (sc : ∀ x y, c x y = c y x) (p : Frame c d)
    (plan : Pattern a R X E) (size : X.card + E.card ≤ d) : Rainbow.Copy c X E := by
  obtain ⟨f,vf,ef,_⟩ := locate sc p plan size
  exact ⟨f,vf,ef⟩


variable {A B : Type*} {S : Finset B} {G : B → B → Prop}

theorem simultaneous [DecidableEq A] (d : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (a : A) R X E, Pattern a R X E → X.card + E.card ≤ d →
      ∀ (S : Finset B) G, Fits S G X E → Graph.Copy c S G := by
  obtain ⟨L,hl,h⟩ := force_frame d
  refine ⟨L,hl,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨w,hw,ok,force⟩ := hk
  refine ⟨w,hw,ok,?_⟩
  intro c hc a R X E plan size S G fit
  have p := force c hc
  exact restrict_copy hc.1 fit (place hc.1 p plan size)

theorem criterion (plan : Pattern a R X E)
    (fit : Fits S G X E) (dense : Dense S G) : Middle S G := by
  classical
  obtain ⟨L,hL,h⟩ := simultaneous (A := W) (B := B) (X.card + E.card)
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 4096] with k low hk
  have up : Graph.Universal S G k ⌈49152*cubeScale k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,sc,m,hc⟩ := Gem.universal_thin (n := n) hk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    refine ⟨c,sc,m,?_⟩
    intro hit
    obtain ⟨U,sub,D,ori,edges,big⟩ := dense
    exact not_le_of_gt big (Gem.edge_bound hc hit U sub D ori edges)
  have ex : ∃ N, Graph.Universal S G k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · have pos : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
    apply (Nat.floor_lt (by positivity)).mp
    by_contra! le
    obtain ⟨w,ws,_,hit⟩ := low
    obtain ⟨c,sc,m,nc⟩ := Nat.find_spec ex _ le w ws
    exact nc (hit c ⟨sc,m⟩ a R X E plan le_rfl S G fit)
  · have big : 1 ≤ cubeScale k :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
    have hn : (Nat.find ex:ℝ) ≤ ↑⌈49152*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
    have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 49152*cubeScale k)
    linarith only [hn,h',big]

end Rainbow.Hinge
