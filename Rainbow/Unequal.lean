import Rainbow.Rectangle
import Mathlib.Data.Finset.Max

/-! Two labels per row with unequal prescribed row sums. We can put the
smaller share entirely in columns common to all rows. -/
namespace Rainbow.Unequal
open Finset Cuts Rectangle
variable {k b : ℕ} {I : Type*} {U : Finset I} {w : Money k} {m : I → ℕ}

/-- When the number of positive quotas is tight we have to exhaust
at least one of them. The choice of the row is part of the conclusion. -/
private theorem select (ne : U.Nonempty) (hb : 0 < b)
    (width : ∀ x ∈ U, b ≤ m x ∧ m x ≤ 2*b)
    (sum : (∑ i, w i) = ∑ x ∈ U, m x) (few : (live w).card ≤ U.card) :
    ∃ x ∈ U, ∃ (i j : Fin k) (d : ℕ),
      d ≤ m x ∧ d ≤ w i ∧ m x-d ≤ spend w i d j ∧
      ((live w).card < U.card ∨ (i ∈ live w ∧ d = w i)) := by
  obtain ⟨y,hy,lo⟩ := exists_min_image U m ne
  obtain ⟨z,hz,hi⟩ := exists_max_image U m ne
  have pos := (width y hy).1
  have enough : ∃ j ∈ live w, m y ≤ w j := by
    by_contra! bad
    have a : (∑ i ∈ live w, w i) ≤ ∑ _i ∈ live w, (m y-1) :=
      sum_le_sum fun i h => by have := bad i h; omega
    have c : (∑ _x ∈ U, m y) ≤ ∑ x ∈ U, m x := sum_le_sum lo
    rw [total_live,sum_const,smul_eq_mul,sum] at a
    rw [sum_const,smul_eq_mul] at c
    have d := (c.trans a).trans (Nat.mul_le_mul_right _ few)
    exact not_le_of_gt (Nat.mul_lt_mul_of_pos_left (show m y-1 < m y by omega)
      (card_pos.mpr ne)) d
  obtain ⟨j,hj,big⟩ := enough
  rcases few.lt_or_eq with spare|tight
  · exact ⟨y,hy,j,j,m y,le_rfl,big,by simp,Or.inl spare⟩
  by_cases h : ∃ i ∈ live w, w i < m y
  · obtain ⟨i,hi',small⟩ := h
    have diff : j ≠ i := by rintro rfl; omega
    exact ⟨y,hy,i,j,w i,small.le,le_rfl,by simp [spend,diff]; omega,
      Or.inr ⟨hi',rfl⟩⟩
  push_neg at h
  have billable : ∃ i ∈ live w, w i ≤ m z := by
    by_contra! bad
    have a := sum_lt_sum_of_nonempty (s := live w) (f := fun _ => m z) (g := w)
      ⟨j,hj⟩ bad
    have c : (∑ x ∈ U, m x) ≤ ∑ _x ∈ U, m z := sum_le_sum hi
    rw [total_live,sum_const,smul_eq_mul,sum,tight] at a
    rw [sum_const,smul_eq_mul] at c
    exact not_le_of_gt a c
  obtain ⟨i,hi',small⟩ := billable
  by_cases eq : m z = w i
  · exact ⟨z,hz,i,i,w i,small,le_rfl,by rw [eq]; simp,Or.inr ⟨hi',rfl⟩⟩
  have distinct : ∃ a ∈ live w, a ≠ i := by
    by_contra! bad
    have s : live w = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi',bad⟩
    have f : m z ≤ ∑ x ∈ U, m x := single_le_sum (fun _ _ => Nat.zero_le _) hz
    rw [← sum,← total_live,s,sum_singleton] at f
    omega
  obtain ⟨a,ha,diff⟩ := distinct
  refine ⟨z,hz,i,a,w i,small,le_rfl,?_,Or.inr ⟨hi',rfl⟩⟩
  have := h i hi'
  have := h a ha
  have := (width z hz).2
  simp [spend,diff]
  omega

theorem debit [DecidableEq I] (ne : U.Nonempty) (hb : 0 < b)
    (width : ∀ x ∈ U, b ≤ m x ∧ m x ≤ 2*b)
    (sum : (∑ i, w i) = ∑ x ∈ U, m x) (few : (live w).card ≤ U.card) :
    ∃ x ∈ U, ∃ (i j : Fin k) (d : ℕ) (v : Money k),
      d ≤ b ∧ (∑ a, v a) = ∑ z ∈ U.erase x, m z ∧
      (live v).card ≤ (U.erase x).card ∧
      ∀ a, w a = v a + (if a = i then d else 0) + (if a = j then m x-d else 0) := by
  obtain ⟨x,hx,i,j,d,hd,hi,hj,remove⟩ := select ne hb width sum few
  let u := spend w i d
  let v := spend u j (m x-d)
  have val : (∑ a, v a) = ∑ z ∈ U.erase x, m z := by
    have hu : (∑ a, u a) + d = ∑ a, w a := spent hi
    have hv : (∑ a, v a) + (m x-d) = ∑ a, u a := spent hj
    have := sum_erase_add U m hx
    omega
  have short : (live v).card ≤ (U.erase x).card := by
    have sub : live v ⊆ live w := fun a ha =>
      mem_live.mpr (((mem_live.mp ha).trans_le (show v a ≤ u a from Nat.sub_le _ _)).trans_le
        (Nat.sub_le _ _))
    have := card_erase_add_one hx
    rcases remove with h|⟨mem,rfl⟩
    · have := card_le_card sub
      omega
    have less : live v ⊆ (live w).erase i := by
      intro a ha
      refine mem_erase.mpr ⟨?_,sub ha⟩
      rintro rfl
      have pos := mem_live.mp ha
      simp [v,u,spend] at pos
    have := card_le_card less
    have := card_erase_add_one mem
    omega
  have cost (a : Fin k) :
      w a = v a + (if a = i then d else 0) + (if a = j then m x-d else 0) := by
    have hu : u a + (if a = i then d else 0) = w a := refund hi a
    have hv : v a + (if a = j then m x-d else 0) = u a := refund hj a
    omega
  by_cases h : d ≤ b
  · exact ⟨x,hx,i,j,d,v,h,val,short,cost⟩
  have := (width x hx).2
  refine ⟨x,hx,j,i,m x-d,v,by omega,val,short,fun a => ?_⟩
  rw [show m x-(m x-d) = d by omega]
  have := cost a
  omega
end Rainbow.Unequal
