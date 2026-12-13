import Rainbow.Small84

/-! All saturated subgraphs, including non-induced choices of edges. -/
namespace Rainbow.Link84
open Finset Filter Canopy Hinge Graph Gluing
variable {W : Type*} {S T : Finset W} {G H F : W → W → Prop} {a z : W}

-- The elementary rate comparison from Rainbow.Transition, restated locally.
private theorem grow_ratio (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M*cubeScale k ≤ scale k := by
  have large : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun k : ℕ => (k:ℝ)/(Real.log k)^3) atTop atTop := by
    refine ((Real.tendsto_exp_div_pow_atTop 3).comp large).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply,Real.exp_log (Nat.cast_pos.mpr hk)]
  filter_upwards [large.eventually (eventually_gt_atTop 0),
    ratio.eventually (eventually_ge_atTop (M^6))] with k hl hm
  apply Real.le_sqrt_of_sq_le
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    _ = M^6*((cubeScale k)^3)^2 := by ring
    _ ≤ ((k:ℝ)/(Real.log k)^3)*((cubeScale k)^3)^2 :=
      mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = _ := by rw [cubeScale_pow]; ring

def Loss (S : Finset W) (H : W → W → Prop) (T : Finset W) (F : W → W → Prop) :=
  ∀ M : ℕ, ∀ᶠ k : ℕ in atTop, ∃ N P : ℕ, IsLeast {n | Graph.Universal S H k n} N ∧
    IsLeast {n | Graph.Universal T F k n} P ∧ M*N < P

open scoped Classical

theorem high_loss (f : FiveFourths S H) (g : High T F) : Loss S H T F := by
  obtain ⟨L,pos,h⟩ := g
  intro M
  filter_upwards [gap f (L*M),h,grow_ratio 1] with k s t r
  obtain ⟨N,mn,_,up⟩ := s
  obtain ⟨P,mp,lo,_⟩ := t
  refine ⟨N,P,mn,mp,?_⟩
  rw [one_mul] at r
  have h' := (up.trans_le r).trans ((div_lt_iff₀ (by exact_mod_cast pos : (0:ℝ) < L)).mp lo)
  rw [Nat.cast_mul,mul_assoc,mul_comm (P:ℝ)] at h'
  exact_mod_cast lt_of_mul_lt_mul_left h' (by positivity)

def AllLocal (S : Finset W) (H : W → W → Prop) :=
  ∀ T ⊆ S, 3 ≤ T.card → ∀ F : W → W → Prop, ∀ [DecidableRel F],
    (∀ x ∈ T, ∀ y ∈ T, F x y → H x y) → 4*T.card ≤ twiceEdges F T + 6 →
    ((T.card ≤ 4 ∧ High T F) ∨ (5 ≤ T.card ∧ Middle T F)) ∧ Loss S H T F

variable [DecidableEq W] [DecidableRel G] [DecidableRel H]

theorem all_local (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (ha : Grown G a S) (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬ H x x)
    (inc : ∀ x ∈ S, ∀ y ∈ S, H x y → G x y)
    (az : a ≠ z) (missing : ¬ H a z) (order : FiveFourths S H)
    (ok : ∀ U ⊆ S, z ∉ U → Grown H a U → Bottleneck H U a) : AllLocal S H := by
  intro T sub size F _ rel full
  have row (x) (hx : x ∈ T) : T.filter (F x) ⊆ T.filter (H x) := by
    intro y hy
    obtain ⟨b,c⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨b,rel x hx y b c⟩
  have le (x) (hx : x ∈ T) := card_le_card (row x hx)
  have sat : 4*T.card ≤ twiceEdges H T + 6 := full.trans (Nat.add_le_add_right (sum_le_sum le) _)
  obtain ⟨away,p,_⟩ := local_structure_three sym loop ha hs hl inc az missing sub size sat
  have tree := ((rooted hs hl).mp p).1
  have total := (Cone.tree_count hs hl tree).2
  have back (x) (hx : x ∈ T) (y) (hy : y ∈ T) (e : H x y) : F x y := by
    have eq : T.filter (H x) = T.filter (F x) := by
      symm
      refine eq_of_subset_of_card_le (row _ hx) ?_
      by_contra! lt
      have strict : twiceEdges F T < twiceEdges H T := sum_lt_sum le ⟨x,hx,lt⟩
      omega
    exact (mem_filter.mp (show y ∈ T.filter (F x) by rw [← eq];exact mem_filter.mpr ⟨hy,e⟩)).2
  have eq (k : ℕ) : {n | Graph.Universal T F k n} = {n | Graph.Universal T H k n} := by
    ext N
    constructor
    · intro pu m hm w hw
      obtain ⟨c,sc,g,no⟩ := pu m hm w hw
      exact ⟨c,sc,g,fun hit => no (Hinge.transfer Subset.rfl rel hit)⟩
    intro pu m hm w hw
    obtain ⟨c,sc,g,no⟩ := pu m hm w hw
    exact ⟨c,sc,g,fun hit => no (Hinge.transfer Subset.rfl back hit)⟩
  by_cases b : 5 ≤ T.card
  · have o : Middle T F := by
      unfold Middle
      simp_rw [eq]
      exact bottleneck_order hs hl tree b p.apex (ok T sub away p)
    exact ⟨.inr ⟨b,o⟩,drop order o⟩
  have o : High T F := by
    unfold High
    simp_rw [eq]
    exact small hs hl p size (by omega)
  exact ⟨.inl ⟨by omega,o⟩,high_loss order o⟩

end Rainbow.Link84
