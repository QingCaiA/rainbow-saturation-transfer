import Rainbow.Packing
import Rainbow.DiamondBound
import Rainbow.Simultaneous
/-! Witness distribution and the least threshold for the diamond. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

open Filter

/-- The known cyclic upper estimate. -/
theorem book_upper : ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
    Graph.Universal univ (adj t) k ⌈800*scale k⌉₊ := by
  filter_upwards [upper,eventually_ge_atTop 1] with k up hk t ht n hn w hw
  have hn' : 800*scale k ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  obtain ⟨c,sc,m,h⟩ := realize hk (up n hn' w hw)
  refine ⟨c,sc,m,?_⟩
  intro r
  obtain ⟨x,y,v,xy,p⟩ := to_page r ht
  exact h 3 le_rfl (page_ring sc xy p)

theorem quotas : ∀ᶠ k : ℕ in atTop,
    StrongBudget 200000000000000 800000000000000000 0 k
      ⌊scale k / 1000000000000000000⌋₊ := by
  simpa only [Nat.cast_ofNat] using strong_budget 200000000000000 800000000000000000 0
    4000000000000000 1000000000000000000 (by decide) (by decide) (by decide) (by decide)

/-- There is one realizable distribution all of whose realizations have
a rainbow diamond. -/
theorem diamond_witness : ∀ᶠ k : ℕ in atTop,
    let n := ⌊scale k / 1000000000000000000⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c univ (adj 2) := by
  filter_upwards [quotas,eventually_ge_atTop 1] with k h hk
  let n := ⌊scale k / 1000000000000000000⌋₊
  obtain ⟨_,b,A,w,B,ws,room,bp,ba,wa,wb,large⟩ := h
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨sc,hw⟩
  by_contra bad
  have H : Caps c univ B b A :=
    ⟨sc,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  obtain ⟨P⟩ := spine_cover sc bad univ
  have bd := diamond_bound H P (crossing sc bad _) (by simpa using room)
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum, mul_sum]
    exact sum_congr rfl fun i _ => hw i
  rw [hm,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_sum] at bd
  push_cast at large bd
  linarith only [large,bd,Finset.sum_nonneg (s := B)
    (f := fun i => (w i : ℝ)) fun _ _ => Nat.cast_nonneg _]

/-- Two-sided asymptotic order of the least eventual threshold. -/
theorem diamond : ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal univ (adj 2) k n} N ∧
      scale k / 1000000000000000000 < N ∧ (N:ℝ) ≤ 801*scale k := by
  classical
  filter_upwards [book_upper,diamond_witness,scale_large.eventually (eventually_ge_atTop 1)]
    with k hu hl hs
  have up := hu 2 (by decide)
  have ex : ∃ N, Graph.Universal univ (adj 2) k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,hit⟩ := hl
    obtain ⟨c,sc,m,nc⟩ := Nat.find_spec ex _ low w ws
    exact nc (hit c ⟨sc,m⟩)
  · have hn : (Nat.find ex : ℝ) ≤ ↑⌈800*scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800*scale k)
    linarith only [hn,h,hs]
end Rainbow.Book
