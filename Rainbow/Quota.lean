import Rainbow.Concentration
import Rainbow.Simultaneous
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The five-fourths scale. All orders and quotas used in the obstruction
are integers. -/
open Filter Finset
namespace Rainbow.Canopy

noncomputable def rate (k : ℕ) : ℝ := (k : ℝ) ^ ((5:ℝ)/4)

theorem fourth (k : ℕ) : rate k ^ 4 = (k : ℝ)^5 := by
  unfold rate
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show (5:ℝ)/4 * (↑(4:ℕ):ℝ) = (↑(5:ℕ):ℝ) by norm_num,Real.rpow_natCast]

/-- Exact division with a one-unit bonus on a subset of the large labels. -/
private theorem fan_distribute (k n b : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) (hb : b ≤ k) :
    ∃ (w : Fin k → ℕ) (B : Finset (Fin k)),
      (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      (∀ i ∈ B, w i ≤ b) ∧ (∑ i ∈ B, w i) = (k/2)*b := by
  let p := k/2
  obtain ⟨B, _, hB⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin k))) (n := p) (by simp [p, Nat.div_le_self])
  let E := n.choose 2 - p*b
  let q := k-p
  have hq : 0 < q := by dsimp [p, q]; omega
  have hqk : k ≤ 2*q := by dsimp [p, q]; omega
  have hC : Bᶜ.card = q := by rw [card_compl, Fintype.card_fin, hB]
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq
    (s := Bᶜ) (n := E%q) (by rw [hC]; exact (Nat.mod_lt _ hq).le)
  have hE : p*b ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    rw [mul_right_comm]
    exact Nat.mul_le_mul (by dsimp [p]; omega) (by omega)
  have hsmall : b ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : E/q ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (E/q)*(2*q) := Nat.mul_le_mul_left _ hqk
      _ = 2*(q*(E/q)) := by ring
      _ ≤ 2*E := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by
        rw [← Nat.choose_two_right]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let w := fun i => if i ∈ B then b else E/q + if i ∈ S then 1 else 0
  have hsum : (∑ i ∈ B, w i) = p*b := by
    calc
      _ = ∑ _i ∈ B, b := sum_congr rfl fun i hi => by simp [w, hi]
      _ = _ := by simp [hB]
  have hrest : (∑ i ∈ Bᶜ, w i) = E := by
    calc
      _ = ∑ i ∈ Bᶜ, (E/q + if i ∈ S then 1 else 0) := by
        exact sum_congr rfl fun i hi => by simp [w, mem_compl.mp hi]
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hS]
        simp [hC, hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨w, B, ?_, ?_, ?_, hsum⟩
  · rw [← sum_add_sum_compl B, hsum, hrest]
    exact Nat.add_sub_of_le hE
  · intro i
    dsimp [w]
    split_ifs <;> omega
  · intro i hi
    simp [w, hi]

private lemma integer_scale (R k : ℕ) (hr : 2 ≤ R) (hk : R*(32*R)^4 ≤ k) :
    ∃ t : ℕ, 1 ≤ t ∧ R*t^4 ≤ k ∧ 2*k ≤ t^5 ∧
      rate k ≤ ↑((16*R)^2:ℕ)*((t^5:ℕ):ℝ) := by
  have ex : ∃ u : ℕ, k < R*(u+1)^4 := by
    refine ⟨k,?_⟩
    exact (Nat.lt_succ_self _).trans_le
      ((show k+1 ≤ (k+1)^4 by simpa using pow_le_pow_right₀ (by omega : 1 ≤ k+1) (by decide : 1 ≤ 4)).trans (Nat.le_mul_of_pos_left _ (by omega)))
  let t := Nat.find ex
  have h : k < R*(t+1)^4 := Nat.find_spec ex
  have lt : 32*R ≤ t := by
    by_contra! a
    exact not_le_of_gt h ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t+1 ≤ 32*R) 4)).trans hk)
  have pos : 1 ≤ t := by omega
  have lo : R*t^4 ≤ k := by
    have e : ¬ k < R*(t-1+1)^4 := Nat.find_min ex (show t-1 < t by omega)
    rw [Nat.sub_add_cancel pos] at e
    exact not_lt.mp e
  have hi : k ≤ (16*R)*t^4 := by
    apply h.le.trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) 4)).trans_eq
      (by ring)
  refine ⟨t,pos,lo,?_,?_⟩
  · linarith only [hi,Nat.mul_le_mul_right (t^4) lt]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [fourth]
  exact_mod_cast show k^5 ≤ ((16*R)^2*t^5)^4 from calc
    _ ≤ ((16*R)*t^4)^5 := Nat.pow_le_pow_left hi _
    _ = (16*R)^5*t^20 := by ring
    _ ≤ (16*R)^8*t^20 := Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by omega) (by decide))
    _ = _ := by ring

theorem forcing (d : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    ∃ n : ℕ, rate k ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → ∃ x y, Deep c d x (d+1) y := by
  let R := cost (d+1) + 3
  have hr : 2 ≤ R := by unfold R;omega
  refine ⟨(16*R)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (R*(32*R)^4),eventually_ge_atTop 1] with k hk pk
  obtain ⟨t,pt,lo,hi,rel⟩ := integer_scale R k hr hk
  have p : 0 < t^4 := by positivity
  have z := Nat.mul_le_mul_right (t^4) hr
  obtain ⟨w,B,ws,a,small,amt⟩ := fan_distribute k (t^5) (t^4) pk hi (by omega)
  have cap : (t^5)^2/k+1 ≤ t^6 := by
    have h : (t^5)^2/k < t^6 := by
      rw [Nat.div_lt_iff_lt_mul pk]
      linarith only [Nat.mul_le_mul_left (t^6) (z.trans lo),
        (show 0 < t^10 by positivity)]
    omega
  refine ⟨_,rel,w,ws,any_budget pk w ws,?_⟩
  rintro c ⟨sc,m⟩
  by_contra bad
  obtain ⟨P⟩ := obstruction bad
  have H : Caps c univ B (t^4) (t^6) :=
    ⟨sc,p,by rw [← pow_mul];exact pow_le_pow_right₀ pt (by decide),
      fun i => (m i).le.trans (Nat.mul_le_mul_left _ ((a i).trans cap)),
      fun i h => (m i).le.trans (Nat.mul_le_mul_left _ (small i h))⟩
  have bd := mass_limit H P (by simp) pt
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => m i
  rw [hm,amt] at bd
  unfold R at lo
  linarith only [bd,Nat.mul_le_mul_right (t^4) lo,
    Nat.mul_le_mul_right (t^4) (show k ≤ 2*(k/2)+1 by omega),
    (show t^4 ≤ t^8 from pow_le_pow_right₀ pt (by decide)), (show 0 < t^8 by positivity)]

end Rainbow.Canopy
