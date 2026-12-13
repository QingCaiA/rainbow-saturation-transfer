import Rainbow.Orders
import Rainbow.Noncone
import Rainbow.Results

/-! Exact linear versus superlinear classification. Uniform lower
obstructions on the other side and a restriction on the unresolved cases. -/
namespace Rainbow.Canopy
open SmallTrees Finset Filter
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {S : Finset W} {G : W → W → Prop} {a : W}

def LinearOrderGrowth (S : Finset W) (G : W → W → Prop) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧ k ≤ C*N ∧ N ≤ C*k

def Between (S : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧
      rate k < (L:ℝ)*N ∧ (N:ℝ) ≤ 49153*cubeScale k

theorem simultaneous_lower (d : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, rate k ≤ (L:ℝ)*n ∧
    ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (A : Type*) [DecidableEq A] (X : Finset A) (H : A → A → Prop),
        (∀ i j, H i j → H j i) → (∀ i, ¬ H i i) → TwoTree H X →
        (∃ x, Apex H X x) → X.card ≤ d → Graph.Copy c X H := by
  obtain ⟨L,pos,hl⟩ := forcing (d^2)
  refine ⟨L,pos,?_⟩
  filter_upwards [hl] with k h
  obtain ⟨n,lo,w,ws,hm,hit⟩ := h
  refine ⟨n,lo,w,ws,hm,?_⟩
  rintro c hc A _ X H sym loop tree ⟨a,ap⟩ size
  obtain ⟨x,y,e⟩ := hit c hc
  exact place hc.1 sym loop ((rooted sym loop).mpr ⟨tree,ap⟩) e (Nat.pow_le_pow_left size 2)

theorem above_linear (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (ap : Apex G S a) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Graph.Universal S G k N → M*k < N := by
  obtain ⟨L,pos,h⟩ := lower sym loop tree ap
  filter_upwards [h,scales (L*M)] with k hk hl
  intro N hn
  have z := hl.1.trans (hk _ hn)
  rw [Nat.cast_mul,mul_assoc] at z
  exact_mod_cast (lt_of_mul_lt_mul_left z (by positivity))

theorem linear_iff (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) :
    LinearOrderGrowth S G ↔ ¬ ∃ a, Apex G S a := by
  classical
  constructor
  · rintro ⟨C,_,h⟩ ⟨x,ap⟩
    obtain ⟨k,⟨N,m,_,up⟩,l⟩ := (h.and (above_linear sym loop tree ap C)).exists
    exact not_lt_of_ge up (l N m.1)
  intro no
  obtain ⟨D,pos,h⟩ := Cone.tree_linear sym loop tree (by
    rintro ⟨x,hx,adj⟩
    exact no ⟨x,hx,fun v hv ne => adj _ hv ne.symm⟩)
  refine ⟨max D 2,by omega,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨N,m,lo,up⟩ := hk
  exact ⟨N,m,lo.trans (Nat.mul_le_mul_right _ (le_max_left ..)),
    up.trans (Nat.mul_le_mul_right _ (le_max_right ..))⟩

theorem interval (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (size : 5 ≤ S.card) (ap : Apex G S a) : Between S G := by
  obtain ⟨L,pos,h⟩ := lower sym loop tree ap
  refine ⟨L,pos,?_⟩
  filter_upwards [h,eventually_ge_atTop 4096] with k hk large
  obtain ⟨N,m,up⟩ := Gem.tree_bound tree size large
  exact ⟨N,m,hk N m.1,up⟩

def Bottleneck (G : W → W → Prop) (S : Finset W) (a : W) :=
  (¬ ∃ u v w t, Four G S a u v w t) ∨
  ∃ i j, BaseVertex S a i ∧ BaseVertex S a j ∧ G i j ∧ Low G S a i j ∧ Low G S a j i ∧
    ∀ u v w t, Four G S a u v w t → ¬ (Miss i j u v ∧ Miss i j v w ∧ Miss i j w t)

theorem bottleneck (sym : ∀ x y, G x y → G y x) (n : ¬ Branching G S a) :
    Bottleneck G S a := by
  classical
  by_cases ex : ∃ u v w t, Four G S a u v w t
  · obtain ⟨u,v,w,t,p⟩ := ex
    unfold Branching at n
    push_neg at n
    obtain ⟨i,j,l,r,h⟩ := n
    have touch (x y z b) (g : Four G S a x y z b) :
        ¬ (Miss i j x y ∧ Miss i j y z ∧ Miss i j z b) :=
      fun m => h x y z b g m.1 m.2.1 m.2.2
    have pair (x y) (hx : BaseVertex S a x) (hy : BaseVertex S a y) (xy : G x y)
        (nm : ¬ Miss i j x y) : BaseVertex S a i ∧ BaseVertex S a j ∧ G i j := by
      unfold Miss at nm
      rcases of_not_not nm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hx,hy,xy⟩
      exact ⟨hy,hx,sym _ _ xy⟩
    have edge : BaseVertex S a i ∧ BaseVertex S a j ∧ G i j := by
      by_cases e : Miss i j u v
      · by_cases f : Miss i j v w
        · exact pair _ _ p.third p.last p.g (fun g => touch _ _ _ _ p ⟨e,f,g⟩)
        exact pair _ _ p.second p.third p.f f
      exact pair _ _ p.first p.second p.e e
    exact .inr ⟨i,j,edge.1,edge.2.1,edge.2.2,l,r,touch⟩
  exact .inl ex

theorem residual (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (ap : Apex G S a) (avoid : ¬ FiveFourths S G) :
    Bottleneck G S a := by
  exact bottleneck sym (fun h => avoid (matching sym loop tree ap h))

theorem classification (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (size : 5 ≤ S.card) :
    (LinearOrderGrowth S G ∧ ¬ ∃ x, Apex G S x) ∨
    ((∃ x, Apex G S x) ∧ Between S G ∧ ¬ LinearOrderGrowth S G ∧
      (FiveFourths S G ∨ ∀ x, Apex G S x → Bottleneck G S x)) := by
  have iff' := linear_iff sym loop tree
  by_cases ex : ∃ x, Apex G S x
  · obtain ⟨x,ap⟩ := ex
    refine .inr ⟨⟨x,ap⟩,interval sym loop tree size ap,fun e => iff'.mp e ⟨x,ap⟩,?_⟩
    exact or_iff_not_imp_left.mpr fun e _ h => residual sym loop tree h e
  exact .inl ⟨iff'.mpr ex,ex⟩

end Rainbow.Canopy
