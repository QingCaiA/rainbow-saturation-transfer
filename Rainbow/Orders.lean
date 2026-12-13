import Rainbow.Restriction

/-! The least starting order and its strict separation from the two
neighbouring scales. -/
namespace Rainbow.Canopy
open Finset Filter SmallTrees
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {S : Finset W} {a : W} {k n : ℕ}

def FiveFourths (S : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧
      rate k < (L:ℝ)*N ∧ (N:ℝ) ≤ (multiplier+1:ℕ)*rate k

/-- The same colouring works simultaneously for all the targets, in
any one label universe. -/
theorem simultaneous (hk : 65536 ≤ k) (hn : multiplier * rate k ≤ n)
    (w : Fin k → ℕ) (hw : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
    ∀ (A : Type*) [DecidableEq A] (X : Finset A) (H : A → A → Prop) (x : A),
      (∀ i j, H i j → H j i) → (∀ i, ¬ H i i) → Grown H x X → Branching H X x → ¬ Graph.Copy c X H := by
  obtain ⟨c,sc,m,lay⟩ := construct hk hn w hw
  refine ⟨c,⟨sc,m⟩,?_⟩
  intro _ _ _ _ _
  exact obstruction_free sc lay

theorem matching (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (apex : Apex G S a) (test : Branching G S a) : FiveFourths S G := by
  classical
  obtain ⟨L,pos,low⟩ := lower sym loop tree apex
  refine ⟨L,pos,?_⟩
  filter_upwards [low,eventually_ge_atTop 65536] with k hl hk
  have up : Graph.Universal S G k ⌈multiplier*rate k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,⟨sc,m⟩,pr⟩ := simultaneous (n := n) hk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    exact ⟨c,sc,m,pr W S G a sym loop ((rooted sym loop).mpr ⟨tree,apex⟩) test⟩
  have ex : ∃ N, Graph.Universal S G k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,hl _ (Nat.find_spec ex),?_⟩
  have one : 1 ≤ rate k :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  have h : (Nat.find ex:ℝ) ≤ ↑⌈multiplier*rate k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ multiplier*rate k)
  push_cast
  linarith only [h,ht,one]

theorem scales (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, (M:ℝ)*k < rate k ∧ (M:ℝ)*rate k < cubeScale k := by
  filter_upwards [eventually_gt_atTop (M^4),eventually_gt_atTop (M^12),
    eventually_gt_atTop 0] with k a b pos
  have h : 0 ≤ rate k := Real.rpow_nonneg (by positivity) _
  constructor
  · have e : (M:ℝ)^4 < k := by exact_mod_cast a
    by_contra! n
    have p := pow_le_pow_left₀ h n 4
    rw [fourth,mul_pow] at p
    exact not_lt_of_ge p (by simpa only [← pow_succ'] using
      mul_lt_mul_of_pos_right e (show (0:ℝ) < (k:ℝ)^4 by positivity))
  have e : (M:ℝ)^12 < k := by exact_mod_cast b
  by_contra! n
  have p := pow_le_pow_left₀ (show 0 ≤ cubeScale k from Real.rpow_nonneg (by positivity) _) n 12
  rw [mul_pow,show cubeScale k ^ 12 = (k:ℝ)^16 by
    rw [show 12 = 3*4 by decide,pow_mul,cubeScale_pow,← pow_mul],
    show rate k ^ 12 = (k:ℝ)^15 by rw [show 12 = 4*3 by decide,pow_mul,fourth,← pow_mul]] at p
  linarith only [p,mul_lt_mul_of_pos_right e (show (0:ℝ) < (k:ℝ)^15 by positivity)]

theorem gap (proof : FiveFourths S G) (M : ℕ) : ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧ M*k < N ∧ (M:ℝ)*N < cubeScale k := by
  obtain ⟨L,pos,h⟩ := proof
  filter_upwards [h,scales (L*M),scales (M*(multiplier+1))] with k hk hl hu
  obtain ⟨N,mn,lo,up⟩ := hk
  refine ⟨N,mn,?_,?_⟩
  · have z := hl.1.trans lo
    rw [Nat.cast_mul,mul_assoc] at z
    exact_mod_cast (lt_of_mul_lt_mul_left z (by positivity))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left up (by positivity)) _
  rw [← mul_assoc,← Nat.cast_mul]
  exact hu.2

end Rainbow.Canopy
