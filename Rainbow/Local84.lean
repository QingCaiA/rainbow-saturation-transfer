import Rainbow.Examples84

/-! The saturated pieces of a subgraph of a tree cone. -/
namespace Rainbow.Link84
open Finset Canopy Hinge Graph
variable {W : Type*} [DecidableEq W] {S T : Finset W} {a z : W}
  {G H : W → W → Prop} [DecidableRel G]

/-- Any nonempty subset off the apex spans at most one fewer edge than vertices. -/
theorem off_apex (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬G x x)
    (ha : Grown G a S) (sub : T ⊆ S) (away : a ∉ T) (nt : T.Nonempty) :
    twiceEdges G T + 2 ≤ 2*T.card := by
  induction ha generalizing T with
  | start b ne e =>
    have one : T ⊆ {b} := fun x hx =>
      (mem_insert.mp (sub hx)).resolve_left (fun h => away (h ▸ hx))
    have eq : T = {b} := eq_of_subset_of_card_le one (by
      rw [card_singleton]; exact card_pos.mpr nt)
    rw [eq]
    simp only [twiceEdges,card_filter,sum_singleton,loop,if_false,card_singleton]
    decide
  | @add X b u p hb nab fresh join ih =>
    by_cases hu : u ∈ T
    · let U := T.erase u
      have su : U ⊆ X := fun x hx =>
        (mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      have no : a ∉ U := fun h => away (mem_erase.mp h).2
      have nu : u ∉ U := not_mem_erase _ _
      have back : insert u U = T := insert_erase hu
      rw [← back,edge_insert sym loop nu,card_insert_of_not_mem nu]
      rcases U.eq_empty_or_nonempty with emp|ne
      · simp [emp,twiceEdges]
      have old := ih su no ne
      have one : U.filter (G u) ⊆ {b} := by
        intro x hx
        obtain ⟨inU,ux⟩ := mem_filter.mp hx
        exact mem_singleton.mpr (((join x (su inU)).mp (sym _ _ ux)).resolve_left
          (fun h => no (h ▸ inU)))
      have low := card_le_card one
      rw [card_singleton] at low
      omega
    exact ih (fun x hx => (mem_insert.mp (sub hx)).resolve_left (fun h => hu (h ▸ hx))) away nt

variable [DecidableRel H]

/-- Saturation already forces the apex, full spokes and equality on the
selected vertices from order three onwards. No condition on the other
missing edges, or on whether z belongs to S, is required. -/
theorem local_structure_three (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬G x x)
    (ha : Grown G a S) (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬H x x)
    (inc : ∀ x ∈ S, ∀ y ∈ S, H x y → G x y)
    (az : a ≠ z) (missing : ¬H a z) (sub : T ⊆ S) (size : 3 ≤ T.card)
    (sat : 4*T.card ≤ twiceEdges H T + 6) :
    z ∉ T ∧ Grown H a T ∧ (∀ x ∈ T, ∀ y ∈ T, H x y ↔ G x y) := by
  have row (U : Finset W) (su : U ⊆ S) (x) (hx : x ∈ U) :
      U.filter (H x) ⊆ U.filter (G x) := by
    intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨m,inc x (su hx) y (su m) e⟩
  have le (U : Finset W) (su : U ⊆ S) : twiceEdges H U ≤ twiceEdges G U :=
    sum_le_sum (fun x hx => card_le_card (row U su x hx))
  have haT : a ∈ T := by
    by_contra no
    have := off_apex sym loop ha sub no (card_pos.mp (by omega))
    have := le T sub
    omega
  let U := T.erase a
  have su : U ⊆ S := (erase_subset _ _).trans sub
  have no : a ∉ U := not_mem_erase _ _
  have back : insert a U = T := insert_erase haT
  have cu : U.card + 1 = T.card := card_erase_add_one haT
  have forest := off_apex sym loop ha su no (card_pos.mp (by omega))
  have upper : twiceEdges G T + 6 ≤ 4*T.card := by
    have eq := edge_insert sym loop no
    rw [back] at eq
    have := card_filter_le U (G a)
    omega
  have all : U.filter (H a) = U := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    have eq := edge_insert hs hl no
    rw [back] at eq
    have := le U su
    omega
  have ap : Apex H T a := by
    refine ⟨haT,fun x hx ne => ?_⟩
    have m : x ∈ U.filter (H a) := by rw [all]; exact mem_erase.mpr ⟨ne.symm,hx⟩
    exact (mem_filter.mp m).2
  have thin : AtMostTwo H T := by
    have old := (degeneracy sym loop ((rooted sym loop).mp ha).1
      (size.trans (card_le_card sub))).1
    intro V sv nv
    obtain ⟨x,hx,d⟩ := old V (sv.trans sub) nv
    exact ⟨x,hx,(card_le_card (row V (sv.trans sub) x hx)).trans d⟩
  refine ⟨fun hz => missing (ap.2 z hz az),exact_completion hs hl thin ap (by omega) sat,?_⟩
  intro x hx y hy
  refine ⟨inc _ (sub hx) _ (sub hy),fun e => ?_⟩
  have same : T.filter (H x) = T.filter (G x) := by
    apply eq_of_subset_of_card_le (row T sub x hx)
    by_contra! lt
    have strict : twiceEdges H T < twiceEdges G T :=
      sum_lt_sum (fun i hi => card_le_card (row T sub i hi)) ⟨x,hx,lt⟩
    omega
  have m : y ∈ T.filter (H x) := by rw [same]; exact mem_filter.mpr ⟨hy,e⟩
  exact (mem_filter.mp m).2

theorem local_structure (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬G x x)
    (ha : Grown G a S) (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬H x x)
    (inc : ∀ x ∈ S, ∀ y ∈ S, H x y → G x y)
    (az : a ≠ z) (missing : ¬H a z) (sub : T ⊆ S) (size : 5 ≤ T.card)
    (sat : 4*T.card ≤ twiceEdges H T + 6) :
    z ∉ T ∧ Grown H a T ∧ (∀ x ∈ T, ∀ y ∈ T, H x y ↔ G x y) :=
  local_structure_three sym loop ha hs hl inc az missing sub (by omega) sat

theorem local_middle (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬G x x)
    (ha : Grown G a S) (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬H x x)
    (inc : ∀ x ∈ S, ∀ y ∈ S, H x y → G x y)
    (az : a ≠ z) (missing : ¬H a z) (sub : T ⊆ S) (size : 5 ≤ T.card)
    (sat : 4*T.card ≤ twiceEdges H T + 6)
    (test : ∀ U ⊆ S, z ∉ U → Grown H a U → Bottleneck H U a) :
    Gluing.Middle T H := by
  obtain ⟨away,p,_⟩ := local_structure sym loop ha hs hl inc az missing sub size sat
  exact bottleneck_order hs hl ((rooted hs hl).mp p).1 size p.apex (test T sub away p)

end Rainbow.Link84
