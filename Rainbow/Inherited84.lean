import Rainbow.Graft84

/-! The missing spoke prevents new four-vertex paths in the base of any
saturated piece. A common low edge in the old base remains sufficient. -/
namespace Rainbow.Link84
open Canopy Hinge Finset Sum
open scoped Classical
variable {W : Type*} [DecidableEq W] {S : Finset W} {G : W → W → Prop}
  {a b i j : W} {T : Finset (W ⊕ ℕ)} {x y u v : W ⊕ ℕ}

private lemma back (sub : T ⊆ sites S 7)
    (h : BaseVertex T (inl a) (inl i)) : BaseVertex S a i :=
  ⟨by simpa [sites] using sub h.1,fun e => h.2 (congrArg inl e)⟩

omit [DecidableEq W] in
private lemma old_step (no : inr 0 ∉ T)
    (h : BaseVertex T (inl a) (inl i)) (m : BaseVertex T (inl a) y)
    (e : plusSeven G a b (inl i) y) : ∃ j, y = inl j := by
  cases y with
  | inl j => exact ⟨_,rfl⟩
  | inr k =>
    rcases (show i = a ∨ (i=b ∧ k=0) from e.1) with g|g
    · exact (h.2 (congrArg inl g.symm)).elim
    exact (no (g.2 ▸ m.1)).elim

omit [DecidableEq W] in
private lemma high_new {r : ℕ} (no : inr 0 ∉ T)
    (h : BaseVertex T (inl a) (inr r)) (m : BaseVertex T (inl a) x)
    (n : BaseVertex T (inl a) y) (d : x ≠ y)
    (e : plusSeven G a b (inr r) x) (f : plusSeven G a b (inr r) y) : r=1 ∨ r=4 := by
  have pos : r ≠ 0 := fun g => no (g ▸ h.1)
  have side (u) (hu : BaseVertex T (inl a) u) (ru : plusSeven G a b (inr r) u) :
      ∃ k : ℕ, u = inr k ∧ ((r < k ∧ pred7 k = r) ∨ (k < r ∧ pred7 r = k)) := by
    cases u with
    | inl i =>
      have eq := (show i = a ∨ (i=b ∧ r=0) from ru.1).resolve_right (fun t => pos t.2)
      exact (hu.2 (congrArg inl eq.symm)).elim
    | inr k => exact ⟨_,rfl,ru.1⟩
  obtain ⟨i,rfl,p⟩ := side _ m e
  obtain ⟨j,rfl,q⟩ := side _ n f
  have diff : i ≠ j := fun t => d (congrArg inr t)
  have cap (k : ℕ) : pred7 k = 0 ∨ pred7 k = 1 ∨ pred7 k = 4 := by
    unfold pred7
    split_ifs <;> omega
  have := cap i
  have := cap j
  omega

lemma old_four (sym : ∀ x y, G x y → G y x) (sub : T ⊆ sites S 7) (no : inr 0 ∉ T)
    (p : Four (plusSeven G a b) T (inl a) x y u v) :
    ∃ X Y U V, x = inl X ∧ y = inl Y ∧ u = inl U ∧ v = inl V ∧ Four G S a X Y U V := by
  have sy := cut_sym (graft_sym sym a b) (inl a) (inr 0)
  obtain ⟨Y,rfl⟩ : ∃ Y, y = inl Y := by
    cases y with
    | inl i => exact ⟨_,rfl⟩
    | inr r =>
      have d := p.distinct
      simp at d
      have c := high_new no p.second p.first p.third d.1.2.1 (sy _ _ p.e) p.f
      cases u with
      | inl i =>
        obtain ⟨_,eq⟩ := old_step no p.third p.second (sy _ _ p.f)
        contradiction
      | inr t =>
        have d' := p.distinct
        simp at d'
        have c' := high_new no p.third p.second p.last d'.2.1.2 (sy _ _ p.f) p.g
        have e := p.f.1
        simp only [graft,Sum.elim_inr,pred7,if_pos c,if_pos c'] at e
        omega
  obtain ⟨X,rfl⟩ := old_step no p.second p.first (sy _ _ p.e)
  obtain ⟨U,rfl⟩ := old_step no p.second p.third p.f
  obtain ⟨V,rfl⟩ := old_step no p.third p.last p.g
  exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,back sub p.first,back sub p.second,back sub p.third,
    back sub p.last,by simpa using p.distinct,p.e.1,p.f.1,p.g.1⟩

lemma inherit_low (sub : T ⊆ sites S 7) (no : inr 0 ∉ T) (low : Low G S a i j) :
    Low (plusSeven G a b) T (inl a) (inl i) (inl j) := by
  intro hi x y hx hy e f dx dy
  obtain ⟨X,rfl⟩ := old_step no hi hx e
  obtain ⟨Y,rfl⟩ := old_step no hi hy f
  exact congrArg inl (low (back sub hi) X Y (back sub hx) (back sub hy) e.1 f.1
    (fun h => dx (congrArg inl h)) (fun h => dy (congrArg inl h)))

theorem inherit_test (sym : ∀ x y, G x y → G y x) (b : W)
    (sub : T ⊆ sites S 7) (no : inr 0 ∉ T) (h : Bottleneck G S a) :
    Bottleneck (plusSeven G a b) T (inl a) := by
  apply bottleneck (cut_sym (graft_sym sym a b) _ _)
  intro bad
  rcases h with n|⟨i,j,_,_,_,l,r,hit⟩
  · obtain ⟨x,y,u,v,p⟩ := initial bad
    obtain ⟨X,Y,U,V,_,_,_,_,q⟩ := old_four sym sub no p
    exact n ⟨_,_,_,_,q⟩
  obtain ⟨x,y,u,v,p,e,f,g⟩ := bad _ _ (inherit_low sub no l) (inherit_low sub no r)
  obtain ⟨X,Y,U,V,rfl,rfl,rfl,rfl,q⟩ := old_four sym sub no p
  apply hit _ _ _ _ q
  simpa [Miss] using And.intro e (And.intro f g)

end Rainbow.Link84
