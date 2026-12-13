import Rainbow.Completion

/-! Maximum-size graphs and local certificates inside non-maximal targets. -/
namespace Rainbow.Hinge
open Canopy Gluing SmallTrees Finset Graph Filter
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {G H : W → W → Prop}
  {S T : Finset W} {a b : W}

/-- Restrict the copy and keep its original colours. -/
lemma transfer {V C : Type*} {c : V → V → C} (sub : T ⊆ S)
    (inc : ∀ i ∈ T, ∀ j ∈ T, G i j → H i j) (copy : Graph.Copy c S H) :
    Graph.Copy c T G := by
  obtain ⟨f,one,r⟩ := copy
  refine ⟨f,fun _ h _ g => one (sub h) (sub g),?_⟩
  intro i hi j hj ij u hu v hv uv
  exact r _ (sub hi) _ (sub hj) (inc _ hi _ hj ij) _ (sub hu) _ (sub hv) (inc _ hu _ hv uv)

variable [DecidableRel G]

theorem exact_completion (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (deg : AtMostTwo G S) (ap : Apex G S a) (size : 2 ≤ S.card)
    (sat : 4*S.card ≤ twiceEdges G S + 6) : Grown G a S := by
  classical
  obtain ⟨H,hs,hl,p,inc⟩ := completion sym loop deg ap size
  have total := (Cone.tree_count hs hl ((rooted hs hl).mp p).1).2
  have sub (i) (hi : i ∈ S) : S.filter (G i) ⊆ S.filter (H i) :=
    fun j h => mem_filter.mpr ⟨(mem_filter.mp h).1,inc _ hi _ (mem_filter.mp h).1 (mem_filter.mp h).2⟩
  have le (i) (hi : i ∈ S) := card_le_card (sub _ hi)
  apply congr_grown p
  intro i hi j hj
  refine ⟨fun h => ?_,inc _ hi _ hj⟩
  have eq : S.filter (G i) = S.filter (H i) := by
    apply eq_of_subset_of_card_le (sub _ hi)
    by_contra! lt
    have t : twiceEdges G S < twiceEdges H S := sum_lt_sum le ⟨i,hi,lt⟩
    omega
  exact (mem_filter.mp (show j ∈ S.filter (G i) by rw [eq];exact mem_filter.mpr ⟨hj,h⟩)).2

/-- The main classification applies with no construction order supplied. -/
theorem maximum_edges (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (deg : AtMostTwo G S) (size : 5 ≤ S.card)
    (sat : 4*S.card ≤ twiceEdges G S + 6) : Decision G S := by
  by_cases ex : ∃ x, Apex G S x
  · obtain ⟨x,h⟩ := ex
    have p := exact_completion sym loop deg h (by omega) sat
    exact two_trees sym loop ((rooted sym loop).mp p).1 size
  obtain ⟨D,pos,t⟩ := Cone.noncone sym loop (Subset.refl S) (by omega) sat (by
    rintro ⟨x,hx,all⟩
    exact ex ⟨x,hx,fun v hv ne => all v hv ne.symm⟩)
  have lin : LinearOrderGrowth S G := by
    refine ⟨max D 2,by omega,?_⟩
    filter_upwards [t] with k hk
    obtain ⟨N,mn,l,u⟩ := hk
    exact ⟨N,mn,l.trans (Nat.mul_le_mul_right _ (le_max_left ..)),
      u.trans (Nat.mul_le_mul_right _ (le_max_right ..))⟩
  exact ⟨⟨fun _ => ex,fun _ => lin⟩,fun a h => (ex ⟨a,h⟩).elim,.inl lin⟩

/-- Allow deletion of any edges of a 2-degenerate graph with a universal vertex. -/
theorem subcone_lower (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (deg : AtMostTwo G S) (ap : Apex G S a) (size : 2 ≤ S.card)
    (inc : ∀ i ∈ S, ∀ j ∈ S, H i j → G i j) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      Graph.Universal S H k N → rate k < (L:ℝ)*N := by
  obtain ⟨J,js,jl,p,old⟩ := completion sym loop deg ap size
  obtain ⟨tree,ap'⟩ := (rooted js jl).mp p
  obtain ⟨L,pos,h⟩ := lower js jl tree ap'
  refine ⟨L,pos,?_⟩
  filter_upwards [h] with k hk
  intro N all
  apply hk N
  intro n hn w hw
  obtain ⟨c,sc,m,no⟩ := all n hn w hw
  exact ⟨c,sc,m,fun hit => no (transfer Subset.rfl (fun i hi j hj e =>
    old i hi j hj (inc i hi j hj e)) hit)⟩

/-- The lower certificate surrounds H. The upper certificate uses only
the subgraph on T. Neither certificate prescribes the other edges of H. -/
theorem block_order [DecidableRel H]
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (deg : AtMostTwo G S) (ap : Apex G S a)
    (hs : ∀ i j, H i j → H j i) (hl : ∀ i, ¬ H i i)
    (inc : ∀ i ∈ S, ∀ j ∈ S, H i j → G i j)
    (sub : T ⊆ S) (size : 2 ≤ T.card)
    (sat : 4*T.card ≤ twiceEdges H T + 6)
    (root : Apex H T b) (test : Branching H T b) :
    FiveFourths S H := by
  classical
  have thin : AtMostTwo H T := by
    intro U su ne
    obtain ⟨x,hx,small⟩ := deg U (su.trans sub) ne
    refine ⟨x,hx,(card_le_card ?_).trans small⟩
    intro z hz
    obtain ⟨uz,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨uz,inc _ (sub (su hx)) _ (sub (su uz)) e⟩
  have p := exact_completion hs hl thin root size sat
  obtain ⟨L,pos,lo⟩ := subcone_lower sym loop deg ap (size.trans (card_le_card sub)) inc
  obtain ⟨_,_,up⟩ := matching hs hl ((rooted hs hl).mp p).1 root test
  refine ⟨L,pos,?_⟩
  filter_upwards [lo,up] with k l u
  obtain ⟨N,mn,_,high⟩ := u
  have ok : Graph.Universal S H k N := by
    intro n hn w hw
    obtain ⟨c,sc,m,no⟩ := mn.1 n hn w hw
    exact ⟨c,sc,m,fun hit => no (transfer sub (fun _ _ _ _ e => e) hit)⟩
  have ex : ∃ n, Graph.Universal S H k n := ⟨_,ok⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,l _ (Nat.find_spec ex),
    (Nat.cast_le.mpr (Nat.find_min' ex ok)).trans high⟩

end Rainbow.Hinge
