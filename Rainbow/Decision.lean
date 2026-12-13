import Rainbow.Recognition

/-! Exact tests and the classification, including the two-vertex convention. -/
namespace Rainbow.Hinge
open Canopy Gluing Finset Filter SmallTrees
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {S : Finset W} {a : W}

theorem separate (h : FiveFourths S G) : ¬ Middle S G := by
  rintro ⟨L,pos,p⟩
  obtain ⟨k,⟨N,mn,low,_⟩,M,mm,_,upper⟩ := (p.and (gap h L)).exists
  have eq := mn.unique mm
  subst M
  have := (div_lt_iff₀ (by exact_mod_cast pos : (0:ℝ) < L)).mp low
  linarith only [upper,this]

/-- A vertex witnessing the cone can be chosen arbitrarily. -/
theorem decide_apex (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (size : 5 ≤ S.card) (ap : Apex G S a) :
    (Middle S G ↔ Bottleneck G S a) ∧ (FiveFourths S G ↔ Branching G S a) ∧
    (Middle S G ∨ FiveFourths S G) := by
  have b := bottleneck_order sym loop tree size ap
  have f := matching sym loop tree ap
  have test : ¬ Branching G S a → Bottleneck G S a := bottleneck sym
  constructor
  · exact ⟨fun h => test (fun g => separate (f g) h),b⟩
  constructor
  · exact ⟨fun h => of_not_not (fun g => separate h (b (test g))),f⟩
  by_cases p : Branching G S a
  · exact .inr (f p)
  exact .inl (b (test p))

/-- The test for the 4/3 power uses the actual base edges of the paths. -/
def Decision (G : W → W → Prop) (S : Finset W) :=
  (LinearOrderGrowth S G ↔ ¬ ∃ a, Apex G S a) ∧
  (∀ a, Apex G S a →
    (Middle S G ↔ Bottleneck G S a) ∧ (FiveFourths S G ↔ Branching G S a) ∧
    (Middle S G ∨ FiveFourths S G)) ∧
  (LinearOrderGrowth S G ∨ Middle S G ∨ FiveFourths S G)

theorem two_trees (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (size : 5 ≤ S.card) : Decision G S := by
  have h := linear_iff sym loop tree
  have check := fun x => decide_apex (a := x) sym loop tree size
  refine ⟨h,check,?_⟩
  by_cases p : ∃ x, Apex G S x
  · obtain ⟨x,hx⟩ := p
    exact .inr (check _ hx).2.2
  exact .inl (h.mpr p)

theorem classification [Fintype W] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (tree : TwoTree G univ) :
    (Fintype.card W = 2 ∧ ∀ k : ℕ, 0 < k → ∀ N, ¬ Graph.Universal univ G k N) ∨
    (3 ≤ Fintype.card W ∧ Fintype.card W ≤ 4 ∧ High univ G) ∨
    (5 ≤ Fintype.card W ∧ Decision G univ) := by
  by_cases big : 5 ≤ Fintype.card W
  · exact .inr (.inr ⟨big,two_trees sym loop tree (by simpa)⟩)
  rcases small_isos tree (by omega) with ⟨n,e⟩|⟨n,e⟩|⟨n,e⟩|⟨n,_⟩
  · refine .inl ⟨n,?_⟩
    intro k hk N h
    apply edge_infinite k hk N
    change N ∈ {n | Graph.Universal univ (Book.adj 0) k n}
    rw [← iso_threshold e]
    exact h
  · refine .inr (.inl ⟨by omega,by omega,1000000000000000000,by decide,?_⟩)
    simp_rw [iso_threshold e]
    exact Book.one_page
  · refine .inr (.inl ⟨by omega,by omega,1000000000000000000,by decide,?_⟩)
    simp_rw [iso_threshold e]
    exact Book.diamond
  omega

end Rainbow.Hinge
