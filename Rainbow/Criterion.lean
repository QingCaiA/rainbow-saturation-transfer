import Rainbow.Plan
import Rainbow.Results

/-! A structural sandwich in the ordinary undirected formulation. -/
open Filter Finset
namespace Rainbow.Gluing
variable {W A V C : Type*} {G : W → W → Prop} {S : Finset W}
  {X R : Finset A} {E : Finset (A × A)} {a : A} {o : Bool} {c : V → V → C}

/-- The graph of a set of arcs, forgetting orientation. -/
def draw (E : Finset (A × A)) (u v : A) : Prop := (u,v) ∈ E ∨ (v,u) ∈ E

/-- A density witness inside the target. -/
def Dense (S : Finset W) (G : W → W → Prop) : Prop :=
  ∃ U ⊆ S, ∃ D : Finset (W × W), Graph.Oriented D ∧
    (∀ i j, (i,j) ∈ D → i ∈ U ∧ j ∈ U ∧ G i j) ∧
    U.card + U.card / 2 - 1 < D.card

def Middle (S : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧
      cubeScale k / L < N ∧ (N:ℝ) ≤ 49153*cubeScale k

def High (S : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧
      scale k / L < N ∧ (N:ℝ) ≤ 801*scale k

/-- Every undirected subgraph is allowed. No induced-subgraph assumption. -/
def Fits (S : Finset W) (G : W → W → Prop) (X : Finset A) (E : Finset (A × A)) : Prop :=
  ∃ e : W → A, Set.InjOn e ↑S ∧ (∀ u ∈ S, e u ∈ X) ∧
    ∀ u ∈ S, ∀ v ∈ S, G u v → draw E (e u) (e v)

lemma restrict_copy (sc : ∀ u v, c u v = c v u) (fit : Fits S G X E)
    (hit : Rainbow.Copy c X E) : Graph.Copy c S G := by
  obtain ⟨f,vf,ef⟩ := hit
  obtain ⟨g,vg,mem,rel⟩ := fit
  refine ⟨f ∘ g,fun _ h _ h' eq => vg h h' (vf (mem _ h) (mem _ h') eq),?_⟩
  intro x hx y hy xy u hu v hv uv eq
  change c (f (g x)) (f (g y)) = c (f (g u)) (f (g v)) at eq
  rcases rel x hx y hy xy with l|l <;> rcases rel u hu v hv uv with r|r
  · obtain ⟨s,t⟩ := Prod.mk.inj (ef l r eq)
    exact .inl ⟨vg hx hu s, vg hy hv t⟩
  · obtain ⟨s,t⟩ := Prod.mk.inj (ef l r (eq.trans (sc _ _)))
    exact .inr ⟨vg hx hv s, vg hy hu t⟩
  · obtain ⟨s,t⟩ := Prod.mk.inj (ef l r ((sc _ _).trans eq))
    exact .inr ⟨vg hx hv t, vg hy hu s⟩
  · obtain ⟨s,t⟩ := Prod.mk.inj (ef l r ((sc _ _).trans (eq.trans (sc _ _))))
    exact .inl ⟨vg hx hu t, vg hy hv s⟩

/-- Fixed d. A single vector forces every eligible subgraph of every
construction fitting in the size bound. Copies may depend on the target. -/
theorem simultaneous [DecidableEq A] (d : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (a : A) o R X E, Plan a o R X E → X.card + E.card ≤ d →
      ∀ (S : Finset W) G, Fits S G X E → Graph.Copy c S G := by
  obtain ⟨L,hl,h⟩ := forcing d
  refine ⟨L,hl,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨w,hw,ok,force⟩ := hk
  refine ⟨w,hw,ok,?_⟩
  intro c hc a o R X E plan size S G fit
  obtain ⟨x,z,p⟩ := force c hc
  exact restrict_copy hc.1 fit (place hc.1 p plan size)

theorem criterion [DecidableEq A] (plan : Plan a o R X E)
    (fit : Fits S G X E) (dense : Dense S G) : Middle S G := by
  classical
  obtain ⟨L,hL,h⟩ := simultaneous (A := A) (W := W) (X.card + E.card)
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
    exact nc (hit c ⟨sc,m⟩ a o R X E plan le_rfl S G fit)
  · have big : 1 ≤ cubeScale k :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
    have hn : (Nat.find ex:ℝ) ≤ ↑⌈49152*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
    have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 49152*cubeScale k)
    linarith only [hn,h',big]

theorem full [DecidableEq A] (plan : Plan a o R X E) (ori : Graph.Oriented E)
    (size : X.card + X.card / 2 - 1 < E.card) : Middle X (draw E) := by
  apply criterion plan ⟨id,fun _ _ _ _ e => e,fun _ h => h,fun _ _ _ _ h => h⟩
  exact ⟨X,Subset.rfl,E,ori,fun i j h => ⟨(info plan).2.2 (i,j) h |>.1,
    (info plan).2.2 (i,j) h |>.2,.inl h⟩,size⟩
end Rainbow.Gluing
