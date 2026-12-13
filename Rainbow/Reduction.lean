import Rainbow.Shape
import Rainbow.Criterion

/-! Reuse the common-page lower bound for the two short shapes. -/
namespace Rainbow.Canopy
open SmallTrees Finset Filter
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {S : Finset W} {G : W → W → Prop} {a i j b d : W}

open Gluing
variable {X : Finset W} {E : Finset (W × W)} {o : Bool}

private lemma fill (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Gluing.Plan a o {b} X E)
    (sub : X ⊆ S) (old : ∀ x ∈ X, ∀ y ∈ X, G x y → draw E x y)
    (rest : ∀ x ∈ S, x ∉ X → ∀ y ∈ S, G x y → y=a ∨ y=b) :
    ∃ D, Gluing.Plan a o {b} S D ∧ Fits S G S D := by
  have step (T : Finset W) (st : T ⊆ S) (dis : Disjoint T X) :
      ∃ D, Gluing.Plan a o {b} (T ∪ X) D ∧ ∀ x ∈ T ∪ X, ∀ y ∈ T ∪ X, G x y → draw D x y := by
    induction T using Finset.induction_on with
    | empty => rw [empty_union];exact ⟨E,p,old⟩
    | @insert u T fresh ih =>
      have su : T ⊆ S := (subset_insert ..).trans st
      have no : u ∉ X := disjoint_left.mp dis (mem_insert_self ..)
      obtain ⟨D,prev,cover⟩ := ih su (Disjoint.mono_left (subset_insert ..) dis)
      rw [insert_union]
      have new (x) (hx : x ∈ T ∪ X) (ux : G u x) :
          (x,u) ∈ insert (a,u) (insert (b,u) D) := by
        rcases rest _ (st (mem_insert_self ..)) no x (union_subset su sub hx) ux with rfl|rfl <;> simp
      refine ⟨_,.page prev (mem_singleton_self _) (by simp [fresh,no]),?_⟩
      intro x hx y hy e
      rcases mem_insert.mp hx with rfl|x' <;> rcases mem_insert.mp hy with rfl|y'
      · exact (loop _ e).elim
      · exact .inr (new _ y' e)
      · exact .inl (new _ x' (sym _ _ e))
      exact (cover x x' y y' e).imp (fun h => mem_insert_of_mem (mem_insert_of_mem h))
        (fun h => mem_insert_of_mem (mem_insert_of_mem h))
  obtain ⟨D,plan,h⟩ := step (S \ X) sdiff_subset sdiff_disjoint
  rw [sdiff_union_of_subset sub] at plan h
  exact ⟨D,plan,id,fun _ _ _ _ e => e,fun _ h => h,h⟩

private lemma short_plan (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (ap : Apex G S a) (h : StarBase G S a ∨ TurnBase G S a) :
    ∃ b o D, Gluing.Plan a o {b} S D ∧ Fits S G S D := by
  rcases h with ⟨b,hb,all⟩|⟨b,i,j,hb,hi,hj,distinct,_,_,bj,all⟩
  · have p : Gluing.Plan a true {b} {b,a} {(a,b)} :=
      .spine .start (by simp [Ne.symm hb.2])
    refine ⟨b,true,fill sym loop p (insert_subset hb.1 (singleton_subset_iff.mpr ap.1)) ?_ ?_⟩
    · intro x hx y hy e
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first
        | exact (loop _ e).elim
        | simp [draw]
    intro x hx no y hy e
    by_cases ay : a = y
    · exact .inl ay.symm
    simp at no
    exact .inr ((all _ _ ⟨hx,Ne.symm no.2⟩ ⟨hy,ay⟩ e).resolve_left no.1)
  refine ⟨b,false,fill sym loop (.turn b i j distinct)
    (insert_subset ap.1 (insert_subset hb.1 (insert_subset hi.1 (singleton_subset_iff.mpr hj.1)))) ?_ ?_⟩
  · intro x hx y hy e
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> first
      | exact (loop _ e).elim
      | exact (bj e).elim
      | exact (bj (sym _ _ e)).elim
      | simp [draw]
  intro x hx no y hy e
  by_cases ay : a = y
  · exact .inl ay.symm
  simp at no
  right
  rcases all _ _ ⟨hx,Ne.symm no.1⟩ ⟨hy,ay⟩ e with t|t|t|t
  · exact (no.2.1 t).elim
  · exact t
  · exact (no.2.2.1 t.1).elim
  exact (no.2.2.2 t.1).elim

theorem short_order (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (size : 5 ≤ S.card) (ap : Apex G S a)
    (h : StarBase G S a ∨ TurnBase G S a) : Middle S G := by
  obtain ⟨b,o,D,p,fit⟩ := short_plan sym loop ap h
  obtain ⟨L,pos,low⟩ := Gluing.simultaneous (A := W) (W := W) (S.card + D.card)
  refine ⟨L,pos,?_⟩
  filter_upwards [low,eventually_ge_atTop 4096] with k hl hk
  obtain ⟨N,mn,up⟩ := Gem.tree_bound tree size hk
  refine ⟨N,mn,?_,up⟩
  have nn : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  apply (Nat.floor_lt (by positivity)).mp
  by_contra! e
  obtain ⟨w,hw,_,hit⟩ := hl
  obtain ⟨c,sc,m,free⟩ := mn.1 _ e w hw
  exact free (hit c ⟨sc,m⟩ a o {b} S D p le_rfl S G fit)

/-- All 2-trees of order at least five. The last case is a residual
interval, without any assertion that those thresholds have a single order. -/
theorem reduction (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (size : 5 ≤ S.card) :
    (LinearOrderGrowth S G ∧ ¬ ∃ x, Apex G S x) ∨
    ∃ a, Apex G S a ∧ Between S G ∧
      (((StarBase G S a ∨ TurnBase G S a) ∧ Middle S G) ∨
       (Branching G S a ∧ FiveFourths S G) ∨
       (Handle G S a ∧ ¬ (StarBase G S a ∨ TurnBase G S a) ∧ ¬ Branching G S a)) := by
  by_cases h : ∃ x, Apex G S x
  · obtain ⟨x,ap⟩ := h
    refine .inr ⟨x,ap,interval sym loop tree size ap,?_⟩
    have short (s : StarBase G S x ∨ TurnBase G S x) :=
      And.intro s (short_order sym loop tree size ap s)
    by_cases covered : StarBase G S x ∨ TurnBase G S x
    · exact .inl (short covered)
    by_cases test : Branching G S x
    · exact .inr (.inl ⟨test,matching sym loop tree ap test⟩)
    have n := bottleneck sym test
    rcases reduce_shape sym loop ((rooted sym loop).mpr ⟨tree,ap⟩) n with g|g|g
    · exact .inl (short (.inl g))
    · exact .inl (short (.inr g))
    exact .inr (.inr ⟨g,covered,test⟩)
  exact .inl ⟨(linear_iff sym loop tree).mpr h,h⟩

end Rainbow.Canopy
