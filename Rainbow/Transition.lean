import Rainbow.BookUpper

/-! One page, and strict asymptotic separation at the third page. -/
open Filter Finset
namespace Rainbow.Book

/-- The known triangle order, with the same constants as the diamond
bound here, by restriction to one page. -/
theorem one_page : ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal univ (adj 1) k n} N ∧
      scale k / 1000000000000000000 < N ∧ (N:ℝ) ≤ 801*scale k := by
  classical
  filter_upwards [book_upper,diamond_witness,scale_large.eventually (eventually_ge_atTop 1)]
    with k hu hl hs
  have up := hu 1 (by decide)
  have ex : ∃ N, Graph.Universal univ (adj 1) k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,hit⟩ := hl
    obtain ⟨c,sc,m,nc⟩ := Nat.find_spec ex _ low w ws
    obtain ⟨x,y,v,xy,p⟩ := to_page (hit c ⟨sc,m⟩) (by decide)
    exact nc (from_pack sc xy ⟨fun _ => v,fun _ => p,
      fun i j h => (h (Subsingleton.elim i j)).elim⟩)
  · have hn : (Nat.find ex : ℝ) ≤ ↑⌈800*scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800*scale k)
    linarith only [hn,h,hs]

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

/-- For each multiplier, one cutoff in k works simultaneously for
all books with at least three pages. -/
theorem separation (M : ℝ) (hM : 0 ≤ M) : ∀ᶠ k : ℕ in atTop,
    ∃ N : ℕ, IsLeast {n | Graph.Universal univ (adj 2) k n} N ∧
      ∀ t : ℕ, 3 ≤ t → ∃ L : ℕ, IsLeast {n | Graph.Universal univ (adj t) k n} L ∧
        M*L < N := by
  classical
  filter_upwards [diamond,eventually_ge_atTop 1,
    grow_ratio (M*12289*1000000000000000000)] with k h hk hr
  obtain ⟨N,mn,lo,_⟩ := h
  refine ⟨N,mn,?_⟩
  intro t ht
  have up : Graph.Universal univ (adj t) k ⌈12288*cubeScale k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,⟨sc,m⟩,_,free⟩ := all_books (n := n) hk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) hw
    exact ⟨c,sc,m,free t ht⟩
  have ex : ∃ L, Graph.Universal univ (adj t) k L := ⟨_,up⟩
  have big : 1 ≤ cubeScale k := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈12288*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12288*cubeScale k)
  have upper : (Nat.find ex:ℝ) ≤ 12289*cubeScale k := by linarith only [big,hn,h']
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  apply lt_of_le_of_lt _ lo
  rw [le_div_iff₀ (by norm_num)]
  linarith only [hr,mul_le_mul_of_nonneg_left upper hM]
end Rainbow.Book
