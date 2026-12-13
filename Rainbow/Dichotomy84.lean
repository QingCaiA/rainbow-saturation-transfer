import Rainbow.Universal84

/-! A converse to monotone transfer. Here the surrounding graph need
only be contained in a cone over a tree. The negative witness can be
required to be induced, connected, and one edge short of saturation. -/
namespace Rainbow.Link84
open Graph Finset Filter Canopy Hinge Sum
open scoped Classical
variable {W V : Type*} {S : Finset W} {G : W → W → Prop} {T : Finset V}
  {H J : V → V → Prop} {a : W} {b : V} {k N : ℕ}

def Preserved (S : Finset W) (G : W → W → Prop) (T : Finset V) (H : V → V → Prop) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N P : ℕ,
    IsLeast {n | Graph.Universal T H k n} N ∧
    IsLeast {n | Graph.Universal S G k n} P ∧ N ≤ P ∧ P ≤ D*N

theorem mono (f : W → V) (one : Set.InjOn f ↑S) (maps : ∀ x ∈ S, f x ∈ T)
    (inc : ∀ x ∈ S, ∀ y ∈ S, G x y → H (f x) (f y))
    (p : Graph.Universal S G k N) : Graph.Universal T H k N := by
  intro n hn w hw
  obtain ⟨c,sc,h,no⟩ := p n hn w hw
  refine ⟨c,sc,h,?_⟩
  rintro ⟨g,i,e⟩
  apply no
  refine ⟨g ∘ f,fun _ hx _ hy eq => one hx hy (i (maps _ hx) (maps _ hy) eq),?_⟩
  intro x hx y hy xy u hu v hv uv eq
  exact (e _ (maps _ hx) _ (maps _ hy) (inc _ hx _ hy xy)
    _ (maps _ hu) _ (maps _ hv) (inc _ hu _ hv uv) eq).imp
    (fun h' => ⟨one hx hu h'.1,one hy hv h'.2⟩)
    (fun h' => ⟨one hx hv h'.1,one hy hu h'.2⟩)

theorem linear_transfer (f : W → V) (one : Set.InjOn f ↑S) (maps : ∀ x ∈ S, f x ∈ T)
    (inc : ∀ x ∈ S, ∀ y ∈ S, G x y → H (f x) (f y))
    (hl : ∀ x, ¬ H x x) (o : Hinge.Order S G Nat.cast) : Preserved S G T H := by
  classical
  obtain ⟨_,U,_,hu,p⟩ := o
  obtain ⟨D,pos,lo⟩ := Graph.linear_lower T H hl
  refine ⟨U*D,Nat.mul_pos hu pos,?_⟩
  filter_upwards [p,lo] with k g low
  obtain ⟨P,m,_,up⟩ := g
  have ex : ∃ n, Graph.Universal T H k n := ⟨_,mono f one maps inc m.1⟩
  refine ⟨Nat.find ex,P,Nat.isLeast_find ex,m,Nat.find_min' ex (mono f one maps inc m.1),?_⟩
  rw [mul_assoc]
  exact (show P ≤ U*k by exact_mod_cast up).trans
    (Nat.mul_le_mul_left _ (low _ (Nat.find_spec ex)))

theorem not_preserved (h : Strict T H S G) : ¬ Preserved S G T H := by
  rintro ⟨D,_,p⟩
  obtain ⟨_,⟨N,P,u,v,_,l⟩,M,Q,x,y,r⟩ := (p.and (h D)).exists
  have := u.unique x
  have := v.unique y
  subst Q M
  exact not_lt_of_ge l r

theorem carry [DecidableEq V] (f : W → V) (one : Set.InjOn f ↑S)
    (maps : ∀ x ∈ S, f x ∈ T) (inc : ∀ x ∈ S, ∀ y ∈ S, G x y → H (f x) (f y))
    (js : ∀ x y, J x y → J y x) (jl : ∀ x, ¬ J x x)
    (p : Grown J b T) (cover : ∀ x ∈ T, ∀ y ∈ T, H x y → J x y)
    (o : Hinge.Order S G rate) : Preserved S G T H := by
  classical
  obtain ⟨_,U,_,hu,g⟩ := o
  obtain ⟨tree,ap⟩ := (rooted js jl).mp p
  obtain ⟨L,pos,lo⟩ := lower js jl tree ap
  refine ⟨U*L,Nat.mul_pos hu pos,?_⟩
  filter_upwards [g,lo] with k h low
  obtain ⟨P,m,_,up⟩ := h
  have ex : ∃ n, Graph.Universal T H k n := ⟨_,mono f one maps inc m.1⟩
  refine ⟨Nat.find ex,P,Nat.isLeast_find ex,m,Nat.find_min' ex (mono f one maps inc m.1),?_⟩
  have lp := low _ (mono id (fun _ _ _ _ e => e) (fun _ h' => h') cover (Nat.find_spec ex))
  have bd := up.trans (mul_le_mul_of_nonneg_left lp.le (by positivity))
  rw [← mul_assoc] at bd
  exact_mod_cast bd

/-- A restricted test for the unrestricted conclusion of carry.
The left summand keeps all old labels, the right supplies fresh vertices. -/
def Stable7 [DecidableEq W] (S : Finset W) (G : W → W → Prop) :=
  ∀ (U : Finset (W ⊕ ℕ)) (F : W ⊕ ℕ → W ⊕ ℕ → Prop) [DecidableRel F],
    (∀ x y, F x y → F y x) → (∀ x, ¬ F x x) →
    U.card = S.card + 7 → (∀ x ∈ S, inl x ∈ U) →
    (∀ x ∈ S, ∀ y ∈ S, F (inl x) (inl y) ↔ G x y) →
    Connected F U → DegeneracyTwo F U → twiceEdges F U + 8 = 4*U.card →
    ∀ (R : W ⊕ ℕ → W ⊕ ℕ → Prop) (r : W ⊕ ℕ),
    (∀ x y, R x y → R y x) → (∀ x, ¬ R x x) → Grown R r U →
    (∀ x ∈ U, ∀ y ∈ U, F x y → R x y) → Preserved S G U F

theorem stable_rate [DecidableEq W] (h : Hinge.Order S G rate) : Stable7 S G := by
  intro U F _ _ _ _ maps e _ _ _ R r sym loop p cover
  exact carry inl (fun _ _ _ _ eq => inl.inj eq) maps
    (fun x hx y hy => (e x hx y hy).mpr) sym loop p cover h

variable [DecidableEq W] [DecidableRel G]

theorem unstable_middle (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : AtMostTwo G S) (big : 5 ≤ S.card)
    (sat : 4*S.card ≤ twiceEdges G S + 6) (order : Hinge.Order S G cubeScale) :
    ¬ Stable7 S G := by
  obtain ⟨a,b,ap,hb,⟨sy,lo,n,maps,eq,con,two,cnt,_⟩,lt⟩ := every_middle sym loop deg big sat order
  intro s
  exact not_preserved lt (s _ _ sy lo n maps (fun _ _ _ _ => eq _ _) con two cnt
    _ _ (graft_sym sym a b) (graft_loop loop a b)
    (grow_seven (exact_completion sym loop deg ap (by omega) sat) hb 7)
    (fun _ _ _ _ e => e.1))

theorem dichotomy (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : AtMostTwo G S) (big : 5 ≤ S.card)
    (sat : 4*S.card ≤ twiceEdges G S + 6) (ap : Apex G S a) :
    (Stable7 S G ↔ ¬ Bottleneck G S a) ∧
    (Stable7 S G ↔ Hinge.Order S G rate) ∧ (¬ Stable7 S G ↔ Hinge.Order S G cubeScale) := by
  have test := maximum_laws sym loop deg big sat
  have n (o : Hinge.Order S G cubeScale) := unstable_middle sym loop deg big sat o
  have p (h : ¬ Bottleneck G S a) : Hinge.Order S G rate := test.2.1.mpr ⟨a,ap,h⟩
  have u (h : Bottleneck G S a) : Hinge.Order S G cubeScale := test.2.2.mpr ⟨a,ap,h⟩
  have avoid (s : Stable7 S G) : ¬ Bottleneck G S a := fun h => n (u h) s
  exact ⟨⟨avoid,fun h => stable_rate (p h)⟩,⟨fun s => p (avoid s),stable_rate⟩,
    ⟨fun r => u (of_not_not fun h => r (stable_rate (p h))),n⟩⟩

end Rainbow.Link84
