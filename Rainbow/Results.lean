import Rainbow.Assembly
import Rainbow.GemLower
import Rainbow.SmallTrees
/-! One realization for all large 2-trees, by the earlier construction. -/
open Filter Finset
namespace Rainbow.Gem
open Book Cuts SmallTrees
variable {k n t : ℕ} {W : Type*}

lemma host_size (hk : 1 ≤ k) (big : 64*k ≤ t^3) :
    2*k < Fintype.card (Host t (t*t) (t^3) k) ∧
    Fintype.card (Host t (t*t) (t^3) k) ≤ 4*(t*t^3+2*t^3) := by
  obtain ⟨a,b⟩ := sizes (k := k) (show t*(t*t) = t^3 by ring)
  unfold Host
  rw [Fintype.card_sum,a,b]
  have e : t*t*(2*(t*t)) = 2*(t*t^3) := by ring
  have lo : k*t ≤ t*t^3 := by
    rw [mul_comm k t]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Local palette control for every legal vector and every sufficiently large order. -/
theorem universal_thin (hk : 4096 ≤ k) (hn : 49152*cubeScale k ≤ n)
    (w : Money k) (hw : (∑ i,w i) = n.choose 2) : Done (V := Fin n) univ w := by
  obtain ⟨t,_,big,up⟩ := Book.parameters k (by omega)
  have ht : 64 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t ≤ 63 by omega) 3
    omega
  obtain ⟨lo,cap⟩ := host_size (by omega : 1 ≤ k) big
  have bd : Fintype.card (Host t (t*t) (t^3) k) ≤ n := by
    apply le_trans cap
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast at up ⊢
    linarith only [up,hn]
  apply any_larger (by omega) lo _ bd w hw
  letI : LinearOrder (Left t (t*t) (t^3) k) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LinearOrder (Right t (t*t) k) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LinearOrder (GroupId t (t*t) k) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact base_case (by omega) ht rfl (by ring) big

/-- The same colouring works for all sizes and all targets at once. -/
theorem simultaneous (hk : 4096 ≤ k) (hn : 49152*cubeScale k ≤ n)
    (w : Money k) (hw : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ Thin c univ ∧
      (∀ m : ℕ, 5 ≤ m → ¬ Graph.Copy c univ (Gem.square m)) ∧
      (∀ (G : W → W → Prop) (S : Finset W) [DecidableEq W],
        TwoTree G S → 5 ≤ S.card → ¬ Graph.Copy c S G) := by
  obtain ⟨c,sc,m,hc⟩ := universal_thin hk hn w hw
  refine ⟨c,⟨sc,m⟩,hc,fun _ h hit => no_gem hc (square_copy h hit),?_⟩
  intro G S _ tree size hit
  exact (large_copy tree size hit).elim (no_book hc) (no_gem hc)

/-- Upper bound for the least starting order of a 2-tree. -/
theorem tree_bound [DecidableEq W] {G : W → W → Prop} {S : Finset W}
    (tree : TwoTree G S) (size : 5 ≤ S.card) (hk : 4096 ≤ k) :
    ∃ N : ℕ, IsLeast {n | Graph.Universal S G k n} N ∧
      (N:ℝ) ≤ 49153*cubeScale k := by
  classical
  have up : Graph.Universal S G k ⌈49152*cubeScale k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,⟨sc,m⟩,_,_,free⟩ := simultaneous (W := W) (n := n) hk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    exact ⟨c,sc,m,free G S tree size⟩
  have ex : ∃ N, Graph.Universal S G k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have big : 1 ≤ cubeScale k :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈49152*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 49152*cubeScale k)
  linarith only [hn,h',big]

theorem path_bound (hk : 4096 ≤ k) (m : ℕ) (hm : 5 ≤ m) :
    ∃ N : ℕ, IsLeast {n | Graph.Universal univ (Gem.square m) k n} N ∧
      (N:ℝ) ≤ 49153*cubeScale k :=
  tree_bound (square_twoTree m (by omega)) (by simpa) hk

end Rainbow.Gem
