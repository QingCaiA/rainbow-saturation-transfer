import Rainbow.Dichotomy84

/-! A graph has a one-vertex feedback set if and only if it fits a tree
cone on the same vertices (at least two). Quantify over arbitrary extensions. -/
namespace Rainbow.Link84
open Graph Finset Canopy Hinge Sum
open scoped Classical
universe u
variable {W : Type u} {S : Finset W} {G H : W → W → Prop} {a : W}

/-- Every nonempty induced subgraph off a has a vertex of degree at most one. -/
def Feedback (H : W → W → Prop) (S : Finset W) (a : W) :=
  a ∈ S ∧ ∀ T ⊆ S, a ∉ T → T.Nonempty → ∃ x ∈ T,
    ∀ i ∈ T, ∀ j ∈ T, H x i → H x j → i = j

theorem feedback_of_cover [DecidableEq W]
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : Grown G a S) (inc : ∀ i ∈ S, ∀ j ∈ S, H i j → G i j) :
    Feedback H S a := by
  classical
  refine ⟨p.apex.1,?_⟩
  intro T sub no ne
  have bd := off_apex sym loop p sub no ne
  obtain ⟨x,hx,d⟩ : ∃ x ∈ T, (T.filter (G x)).card ≤ 1 := by
    by_contra! h
    have g : ∑ _x ∈ T, (2:ℕ) ≤ twiceEdges G T := sum_le_sum (fun x hx => h x hx)
    rw [sum_const,smul_eq_mul] at g
    omega
  exact ⟨x,hx,fun i hi j hj e f => card_le_one.mp d i (mem_filter.mpr
    ⟨hi,inc x (sub hx) i (sub hi) e⟩) j (mem_filter.mpr ⟨hj,inc x (sub hx) j (sub hj) f⟩)⟩

theorem cover_of_feedback [DecidableEq W]
    (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬ H x x) (size : 2 ≤ S.card)
    (p : Feedback H S a) : ∃ R, (∀ x y, R x y → R y x) ∧ (∀ x, ¬ R x x) ∧
    Grown R a S ∧ ∀ x ∈ S, ∀ y ∈ S, H x y → R x y := by
  classical
  let K (i j : W) := H i j ∨ (i ≠ j ∧ (i = a ∨ j = a))
  have sym (i j : W) : K i j → K j i :=
    fun h => h.imp (hs _ _) (fun t => ⟨t.1.symm,t.2.symm⟩)
  have loop (i : W) : ¬ K i i := fun h => h.elim (hl _) (fun t => t.1 rfl)
  have ap : Apex K S a := ⟨p.1,fun _ _ d => .inr ⟨d,.inl rfl⟩⟩
  have thin : AtMostTwo K S := by
    intro T sub ne
    let U := T.erase a
    rcases U.eq_empty_or_nonempty with empty|pos
    · obtain ⟨x,hx⟩ := ne
      have n := card_le_card (show T ⊆ insert a U from fun y h => by
        by_cases e : y = a
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (mem_erase.mpr ⟨e,h⟩))
      rw [empty] at n
      exact ⟨x,hx,(card_filter_le ..).trans (n.trans (by simp))⟩
    obtain ⟨x,hx,low⟩ := p.2 U ((erase_subset _ _).trans sub) (not_mem_erase _ _) pos
    obtain ⟨nx,h⟩ := mem_erase.mp hx
    have sm : (U.filter (H x)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact low i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
        (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have lo : T.filter (K x) ⊆ insert a (U.filter (H x)) := by
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      by_cases d : y = a
      · exact mem_insert.mpr (.inl d)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨d,m⟩,
        e.resolve_right (fun t => t.2.elim nx d)⟩)
    exact ⟨x,h,(card_le_card lo).trans ((card_insert_le ..).trans (by omega))⟩
  obtain ⟨R,rs,rl,g,e⟩ := completion sym loop thin ap size
  exact ⟨R,rs,rl,g,fun i hi j hj h => e _ hi _ hj (.inl h)⟩

/-- No size or density bound on the extension, no restriction on its labels.
The embedding only needs to preserve edges. -/
def Stable (S : Finset W) (G : W → W → Prop) :=
  ∀ (V : Type u) (T : Finset V) (H : V → V → Prop) (b : V) (f : W → V),
    (∀ x y, H x y → H y x) → (∀ x, ¬ H x x) → Feedback H T b →
    Set.InjOn f ↑S → (∀ x ∈ S, f x ∈ T) →
    (∀ x ∈ S, ∀ y ∈ S, G x y → H (f x) (f y)) → Preserved S G T H

theorem all_extensions (size : 2 ≤ S.card) (order : Hinge.Order S G rate) : Stable S G := by
  classical
  intro V T H b f sym loop p i m e
  have n : 2 ≤ T.card := size.trans (card_le_card_of_injOn f (fun x hx => m _ hx) i)
  obtain ⟨R,rs,rl,r,h⟩ := cover_of_feedback sym loop n p
  exact carry f i m e rs rl r h order

theorem universal_law [DecidableEq W] [DecidableRel G]
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : AtMostTwo G S) (big : 5 ≤ S.card)
    (sat : 4*S.card ≤ twiceEdges G S + 6) (ap : Apex G S a) :
    (Stable S G ↔ Stable7 S G) ∧ (Stable S G ↔ ¬ Bottleneck G S a) ∧
    (Stable S G ↔ Hinge.Order S G rate) ∧ (¬ Stable S G ↔ Hinge.Order S G cubeScale) := by
  have narrow (s : Stable S G) : Stable7 S G := by
    intro T H _ hs hl _ m e _ _ _ R r rs rl p inc
    exact s _ T H r inl hs hl (feedback_of_cover rs rl p inc)
      (fun _ _ _ _ q => inl.inj q) m (fun x hx y hy => (e x hx y hy).mpr)
  obtain ⟨a1,a2,a3⟩ := dichotomy sym loop deg big sat ap
  have iff : Stable S G ↔ Stable7 S G :=
    ⟨narrow,fun t => all_extensions (by omega) (a2.mp t)⟩
  exact ⟨iff,iff.trans a1,iff.trans a2,(not_congr iff).trans a3⟩

end Rainbow.Link84
