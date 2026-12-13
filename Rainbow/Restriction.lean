import Rainbow.Paths

/-! In the earlier block the exceptional edge must run between two
right-hand vertices. In the apex block all other edges either meet a
single vertex or use a palette of size at most three. -/
namespace Rainbow.Canopy
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {W C V : Type*} [DecidableEq W] {G : W → W → Prop} {S : Finset W}
  {a u v w t : W} {c : W → W → C}

private lemma spoke (R : RainbowOn c G S) (p : Apex G S a)
    (hu : BaseVertex S a u) (hv : BaseVertex S a v) (e : G u v) :
    c u v ≠ c a u ∧ c u v ≠ c a v := by
  have h := R u hu.1 v hv.1 e a p.1
  exact ⟨fun r => (h _ hu.1 (p.2 _ hu.1 hu.2) r).elim (fun g => hu.2 g.1.symm)
    (fun g => hv.2 g.2.symm),fun r => (h _ hv.1 (p.2 _ hv.1 hv.2) r).elim
    (fun g => hu.2 g.1.symm) (fun g => hv.2 g.2.symm)⟩

private lemma unique (R : RainbowOn c G S) (p : Apex G S a)
    (hu : BaseVertex S a u) (hv : BaseVertex S a v) (e : c a u = c a v) : u = v :=
  of_not_not fun ne => fork R p.1 hu.1 hv.1 (p.2 _ hu.1 hu.2) (p.2 _ hv.1 hv.2) ne e

private lemma gate (R : RainbowOn c G S) (test : Branching G S a)
    (sym : ∀ x y, G x y → G y x) (D : W → Prop) (m : C)
    (hit : ∀ u v w t, Four G S a u v w t → (D u ∧ D v) ∨ (D v ∧ D w) ∨ (D w ∧ D t))
    (mono : ∀ x y, BaseVertex S a x → BaseVertex S a y → D x → D y → c x y = m)
    (single : ∀ x y z, BaseVertex S a x → BaseVertex S a y → BaseVertex S a z →
      G x y → G x z → D x → ¬ D y → ¬ D z → y = z) : False := by
  have small (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y)
      (xy : G x y) (rx : D x) (ry : D y) : Low G S a x y := by
    intro _ z b hz hb xz xb nz nb
    have f (i) (hi : BaseVertex S a i) (xi : G x i) (ne : i ≠ y) : ¬ D i := fun h =>
      fork R hx.1 hi.1 hy.1 xi xy ne ((mono x i hx hi rx h).trans (mono x y hx hy rx ry).symm)
    exact single x z b hx hz hb xz xb rx (f _ hz xz nz) (f _ hb xb nb)
  exact pin (E := fun x y => D x ∧ D y) R test m hit (fun x y hx hy xy h =>
    ⟨mono x y hx hy h.1 h.2,small x y hx hy xy h.1 h.2,
      small y x hy hx (sym _ _ xy) h.2 h.1⟩)

private lemma earlier (l : Layers c S) (R : RainbowOn c G S) (p : Apex G S a)
    (sym : ∀ x y, G x y → G y x) (sc : ∀ x y, c x y = c y x)
    (test : Branching G S a) {r : ℕ} (less : r < l.level a)
    (all : ∀ z, BaseVertex S a z → l.level z = r) : False := by
  have used (x) (hx : BaseVertex S a x) : c a x = l.primary x :=
    (sc _ _).trans (l.outer _ hx.1 _ p.1 ((all _ hx).trans_lt less))
  have edge (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y) (e : G x y)
      (ny : ¬ l.right y) : l.right x ∧ c x y = l.ink x := by
    have sh := l.inner _ hy.1 _ hx.1 ((all _ hy).trans (all _ hx).symm)
    have diff := spoke R p hy hx (sym _ _ e)
    rw [used _ hy,used _ hx] at diff
    by_cases rx : l.right x
    · exact ⟨rx,(sc x y).trans ((sh.2.1 ny rx).resolve_left diff.1)⟩
    exact ((sh.2.2 ny rx).elim diff.1 diff.2).elim
  have single (x y z) (hx : BaseVertex S a x) (hy : BaseVertex S a y) (hz : BaseVertex S a z)
      (xy : G x y) (xz : G x z) (ny : ¬ l.right y) (nz : ¬ l.right z) : y = z :=
    of_not_not fun ne => fork R hx.1 hy.1 hz.1 xy xz ne
      ((edge _ _ hx hy xy ny).2.trans (edge _ _ hx hz xz nz).2.symm)
  apply gate R test sym l.right (l.mark r) _ _ (fun x y z hx hy hz xy xz _ =>
    single x y z hx hy hz xy xz)
  · intro u v w t b
    have d := b.distinct
    simp at d
    by_contra! bad
    have nv : ¬ l.right v := by
      intro rv
      exact d.1.2.1 (single v u w b.second b.first b.third (sym _ _ b.e) b.f
        (fun ru => bad.1 ru rv) (bad.2.1 rv))
    have rw' := (edge w v b.third b.second (sym _ _ b.f) nv).1
    exact d.2.1.2 (single w v t b.third b.second b.last (sym _ _ b.f) b.g nv (bad.2.2 rw'))
  intro x y hx hy rx ry
  rw [← all x hx]
  exact (l.inner _ hx.1 _ hy.1 ((all _ hx).trans (all _ hy).symm)).1 rx ry

private lemma left_apex (l : Layers c S) (R : RainbowOn c G S) (p : Apex G S a)
    (sym : ∀ x y, G x y → G y x) (sc : ∀ x y, c x y = c y x)
    (test : Branching G S a) (late : ∀ z, BaseVertex S a z → l.level a ≤ l.level z)
    (left : ¬ l.right a) : False := by
  let D (x) := l.level x = l.level a ∧ l.right x
  let special (x) := c a x = l.primary a
  have one (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y)
      (sx : special x) (sy : special y) := unique R p hx hy (sx.trans sy.symm)
  have loc (x) (hx : BaseVertex S a x) (nx : ¬ special x) :
      l.level x = l.level a ∧ (D x → c a x = l.ink x) ∧ (¬ D x → c a x = l.primary x) := by
    have eq := ((late _ hx).eq_or_lt.resolve_right
      (fun h => nx (l.outer _ p.1 _ hx.1 h))).symm
    have sh := l.inner _ p.1 _ hx.1 eq.symm
    exact ⟨eq,fun dx => (sh.2.1 left dx.2).resolve_left nx,
      fun nd => (sh.2.2 left (fun r => nd ⟨eq,r⟩)).resolve_left nx⟩
  have force (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y)
      (xy : G x y) (nx : ¬ special x) (ny : ¬ special y) : D x ∧ D y := by
    have fix (u v) (hu : BaseVertex S a u) (hv : BaseVertex S a v) (uv : G u v)
        (nu : ¬ special u) (nv : ¬ special v) : D u := by
      obtain ⟨eu,_,pu⟩ := loc _ hu nu
      obtain ⟨ev,iv,pv⟩ := loc _ hv nv
      have sh := l.inner _ hu.1 _ hv.1 (eu.trans ev.symm)
      have h := spoke R p hu hv uv
      by_contra ndu
      have lu : ¬ l.right u := fun r => ndu ⟨eu,r⟩
      rw [pu ndu] at h
      by_cases rv : l.right v
      · rw [iv ⟨ev,rv⟩] at h
        exact (sh.2.1 lu rv).elim h.1 h.2
      rw [pv (fun d => rv d.2)] at h
      exact (sh.2.2 lu rv).elim h.1 h.2
    exact ⟨fix _ _ hx hy xy nx ny,fix _ _ hy hx (sym _ _ xy) ny nx⟩
  apply gate R test sym D (l.mark (l.level a))
  · intro u v w t b
    have d := b.distinct
    simp at d
    by_cases su : special u
    · exact .inr (.inr (force _ _ b.third b.last b.g
        (fun e => d.1.2.1 (one _ _ b.first b.third su e))
        (fun e => d.1.2.2 (one _ _ b.first b.last su e))))
    by_cases sv : special v
    · exact .inr (.inr (force _ _ b.third b.last b.g
        (fun e => d.2.1.1 (one _ _ b.second b.third sv e))
        (fun e => d.2.1.2 (one _ _ b.second b.last sv e))))
    exact .inl (force _ _ b.first b.second b.e su sv)
  · intro x y hx hy dx dy
    rw [← dx.1]
    exact (l.inner _ hx.1 _ hy.1 (dx.1.trans dy.1.symm)).1 dx.2 dy.2
  intro x y z hx hy hz xy xz dx ny nz
  by_cases sx : special x
  · have e (u) (hu : BaseVertex S a u) (xu : G x u) (n : ¬ D u) : c x u = l.ink x := by
      have ns : ¬ special u := fun h => n ((one _ _ hx hu sx h) ▸ dx)
      obtain ⟨eu,_,pu⟩ := loc _ hu ns
      have sh := (l.inner _ hu.1 _ hx.1 (eu.trans dx.1.symm)).2.1 (fun r => n ⟨eu,r⟩) dx.2
      rw [sc]
      exact sh.resolve_left (fun e => (spoke R p hu hx (sym _ _ xu)).1 (e.trans (pu n).symm))
    exact of_not_not fun ne => fork R hx.1 hy.1 hz.1 xy xz ne ((e y hy xy ny).trans (e z hz xz nz).symm)
  exact one _ _ hy hz (of_not_not fun e => ny (force _ _ hx hy xy sx e).2)
    (of_not_not fun e => nz (force _ _ hx hz xz sx e).2)


private lemma right_apex (l : Layers c S) (R : RainbowOn c G S) (p : Apex G S a)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x) (sc : ∀ x y, c x y = c y x)
    (test : Branching G S a) (late : ∀ z, BaseVertex S a z → l.level a ≤ l.level z)
    (right : l.right a) : False := by
  have select (d : C) : ∃ z, ∀ u, BaseVertex S a u → c a u = d → u = z := by
    by_cases h : ∃ z, BaseVertex S a z ∧ c a z = d
    · obtain ⟨z,hz,e⟩ := h
      exact ⟨z,fun _ hu g => unique R p hu hz (g.trans e.symm)⟩
    exact ⟨a,fun u hu e => (h ⟨u,hu,e⟩).elim⟩
  obtain ⟨r,hr⟩ := select (l.mark (l.level a))
  obtain ⟨b,hb⟩ := select (l.ink a)
  let listed (j) := j = l.primary b ∨ j = l.primary r ∨ j = l.ink r
  have isR (x) (hx : BaseVertex S a x) (e : l.level x = l.level a) (rx : l.right x) :
      x = r := hr _ hx ((l.inner _ p.1 _ hx.1 e.symm).1 right rx)
  have paid (x) (hx : BaseVertex S a x) (e : l.level x = l.level a)
      (j) (ne : j ≠ c a x) (eq : j = l.primary x) : listed j := by
    by_cases rx : l.right x
    · exact .inr (.inl (eq.trans (congrArg _ (isR _ hx e rx))))
    have val := (l.inner _ hx.1 _ p.1 e).2.1 rx right
    rw [sc] at val
    have xb := hb _ hx (val.resolve_left (fun u => ne (eq.trans u.symm)))
    exact .inl (eq.trans (congrArg _ xb))
  have near (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y) (xy : G x y)
      (ex : l.level x = l.level a) : listed (c x y) := by
    have h := spoke R p hx hy xy
    rcases (late y hy).lt_or_eq with lt|ey
    · exact paid _ hx ex _ h.1 (l.outer _ hx.1 _ hy.1 (ex.trans_lt lt))
    have same := ex.trans ey
    have prop := l.inner _ hx.1 _ hy.1 same
    by_cases rx : l.right x
    · by_cases ry : l.right y
      · exact (h.1 (by rw [prop.1 rx ry,ex,(l.inner _ p.1 _ hx.1 ex.symm).1 right rx])).elim
      have g := (l.inner _ hy.1 _ hx.1 same.symm).2.1 ry rx
      rw [sc y x] at g
      exact g.elim (paid _ hy ey.symm _ h.2) (fun u =>
        .inr (.inr (u.trans (congrArg _ (isR _ hx ex rx)))))
    by_cases ry : l.right y
    · exact (prop.2.1 rx ry).elim (paid _ hx ex _ h.1) (fun u =>
        .inr (.inr (u.trans (congrArg _ (isR _ hy ey.symm ry)))))
    exact (prop.2.2 rx ry).elim (paid _ hx ex _ h.1) (paid _ hy ey.symm _ h.2)
  apply few_colours R test (l.primary b) (l.primary r) (l.ink r)
  intro x y hx hy xy
  rcases (late _ hx).eq_or_lt with ex|ex
  · exact near _ _ hx hy xy ex.symm
  rcases (late _ hy).eq_or_lt with ey|ey
  · rw [sc x y]
    exact near _ _ hy hx (sym _ _ xy) ey.symm
  have eq := unique R p hx hy ((l.outer _ p.1 _ hx.1 ex).trans (l.outer _ p.1 _ hy.1 ey).symm)
  exact (loop y (eq ▸ xy)).elim

private lemma impossible (l : Layers c S) (R : RainbowOn c G S) (p : Grown G a S)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (sc : ∀ x y, c x y = c y x) (test : Branching G S a) : False := by
  let tag (x) := min (l.level x) (l.level a)
  have ap := p.apex
  have eq (x) (hx : x ∈ S) (y) (hy : y ∈ S) (nx : a ≠ x) (ny : a ≠ y)
      (xy : G x y) : tag x = tag y := by
    have e : c a x ≠ c x y := by
      intro h
      rcases R a ap.1 x hx (ap.2 _ hx nx) x hx y hy xy h with t'|t'
      · exact nx t'.1
      exact ny t'.1
    have g : c a y ≠ c x y := by
      intro h
      rcases R a ap.1 y hy (ap.2 _ hy ny) x hx y hy xy h with t'|t'
      · exact nx t'.1
      exact ny t'.1
    unfold tag
    by_contra n
    rcases lt_or_gt_of_ne n with lt|lt
    · exact e (by rw [sc a x,l.outer _ hx _ ap.1 (by omega),l.outer _ hx _ hy (by omega)])
    exact g (by rw [sc a y,sc x y,l.outer _ hy _ ap.1 (by omega),l.outer _ hy _ hx (by omega)])
  obtain ⟨b,_,_,h⟩ := p.constant tag eq

  by_cases early : tag b < l.level a
  · apply earlier l R ap sym sc test early
    intro z hz
    have j := h z hz.1 hz.2
    unfold tag at *
    omega
  have late (z) (hz : BaseVertex S a z) : l.level a ≤ l.level z := by
    have j := h z hz.1 hz.2
    unfold tag at *
    omega
  by_cases right : l.right a
  · exact right_apex l R ap sym loop sc test late right
  exact left_apex l R ap sym sc test late right

theorem obstruction_free {col : V → V → C} (sc : ∀ x y, col x y = col y x)
    [Fintype V] (h : Layered col univ) (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (test : Branching G S a) : ¬ Graph.Copy col S G := by
  rintro ⟨f,inj,hf⟩
  let ink (x y) := col (f x) (f y)
  obtain ⟨l⟩ := map_layers (f := ink) h f (fun _ _ => mem_univ _) inj (fun _ _ _ _ => rfl)
  exact impossible l hf p sym loop (fun _ _ => sc _ _) test

end Rainbow.Canopy
