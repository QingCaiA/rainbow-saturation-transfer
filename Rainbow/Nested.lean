import Rainbow.PaintRows
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! Complementary right stars make the row totals equal, so the second
shares can be sorted *after* allocating arbitrary prescribed quotas. -/
noncomputable section
namespace Rainbow.Nested
open Finset Book Cuts
variable {k b : ℕ}

private lemma star {n : ℕ} (x : Fin n) :
    price (fun z : Fin n => z) x = n-1-x.val := by
  rw [star_price, ← Fin.card_Ioi x]
  congr 1
  ext
  simp

noncomputable def stripe (p s : Fin k → Fin k) (d : Fin k → ℕ) (x : Fin k) (y : Fin b) :=
  if y.val < d x then s x else p x

private lemma strip_cost (p s : Fin k → Fin k) (d : Fin k → ℕ) (x : Fin k)
    (h : d x ≤ b) (j : Fin k) :
    (∑ y : Fin b, if stripe p s d x y = j then 1 else 0) =
      (if j = s x then d x else 0) + (if j = p x then b-d x else 0) := by
  let S := univ.filter fun y : Fin b => y.val < d x
  have hs : S.card = d x := by
    rcases h.lt_or_eq with lt|eq
    · have e : S = Iio (⟨d x,lt⟩ : Fin b) := by ext; simp [S,Fin.lt_def]
      rw [e,Fin.card_Iio]
    · have e : S = univ := by ext y; simp [S,eq,y.isLt]
      simp [e,eq]
  rw [← sum_add_sum_compl S]
  have a : (∑ y ∈ S, if stripe p s d x y = j then 1 else 0) =
      ∑ _y ∈ S, if j = s x then 1 else 0 :=
    sum_congr rfl fun y hy => by simp [stripe,(mem_filter.mp hy).2,eq_comm]
  have u : (∑ y ∈ Sᶜ, if stripe p s d x y = j then 1 else 0) =
      ∑ _y ∈ Sᶜ, if j = p x then 1 else 0 := by
    apply sum_congr rfl
    intro y hy
    have no : ¬ y.val < d x := fun lt => mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,lt⟩)
    simp [stripe,no,eq_comm]
  rw [a,u]
  split_ifs <;> simp [card_compl,hs]

private lemma arrange (d : Fin k → ℕ) : ∃ e : Equiv.Perm (Fin k), Monotone (d ∘ e) := by
  let key := fun i : Fin k => d i * k + i.val
  have cmp {i j} (lt : d i < d j) : key i < key j := by
    have h := Nat.mul_le_mul_right k lt
    rw [Nat.succ_mul] at h
    dsimp [key]
    omega
  have inj : Function.Injective key := by
    intro i j h
    rcases lt_trichotomy (d i) (d j) with l|e|l
    · exact (ne_of_lt (cmp l) h).elim
    · dsimp [key] at h
      rw [e] at h
      omega
    exact (ne_of_lt (cmp l) h.symm).elim
  let S := univ.image key
  let g := S.orderIsoOfFin (show S.card = k by simp [S,card_image_of_injective _ inj])
  have ex (i : Fin k) : ∃ j, key j = (g i).val := by
    obtain ⟨j,_,h⟩ := mem_image.mp (g i).property
    exact ⟨j,h⟩
  choose f hf using ex
  have fi : Function.Injective f := by
    intro i j eq
    exact g.injective (Subtype.ext (by rw [← hf,← hf,eq]))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩),?_⟩
  intro i j le
  change d (f i) ≤ d (f j)
  by_contra! lt
  have a := cmp lt
  rw [hf,hf] at a
  exact not_lt_of_ge (show (g i).val ≤ (g j).val from g.monotone le) a

private lemma sorted (hk : 1 ≤ k) (size : k ≤ b) (w : Money k)
    (sum : (∑ i,w i) = k*(k-1+b)) :
    ∃ (p s : Fin k → Fin k) (d : Fin k → ℕ), Monotone d ∧
      ∀ j, w j = bill univ (fun _ => k-1) p j +
        ∑ x, ∑ y : Fin b, if stripe p s d x y = j then 1 else 0 := by
  obtain ⟨p,s,d,lim,eq⟩ := Unequal.assign hk (show 0 < b by omega)
    (U := (univ : Finset (Fin k))) (w := w) (fun _ => k-1) (by intros;dsimp;omega)
    (by simpa using sum) (card_le_card (subset_univ _))
  obtain ⟨e,mono⟩ := arrange d
  refine ⟨p ∘ e,s ∘ e,d ∘ e,mono,fun j => ?_⟩
  rw [eq,← (Equiv.sum_comp e _)]
  unfold bill
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have h := lim (e x) (mem_univ _)
  rw [strip_cost _ _ (d ∘ e) x h]
  simp only [Function.comp_apply]
  by_cases u : j = p (e x)
  · simp only [u,if_true]; omega
  simp only [u,Ne.symm u,if_false]; omega

private lemma partition {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    {f : A → B} (inj : Function.Injective f) (g : B → ℕ) :
    (∑ y, g y) = (∑ y, if y ∈ univ.image f then 0 else g y) + ∑ x, g (f x) := by
  let S := univ.image f
  have h : (∑ y, if y ∈ S then 0 else g y) = ∑ y ∈ Sᶜ, g y := by
    rw [← sum_add_sum_compl S]
    have a : (∑ y ∈ S, if y ∈ S then 0 else g y) = 0 :=
      sum_eq_zero fun _ hy => if_pos hy
    rw [a,zero_add]
    exact sum_congr rfl fun y hy => if_neg (mem_compl.mp hy)
  have a : (∑ y ∈ S, g y) = ∑ x, g (f x) := sum_image inj.injOn
  rw [h,← a,add_comm,sum_add_sum_compl]

/-- The two primary stars paired with row i have sizes k-1-i and i.
Every row now costs k-1+b including its crossing edges. -/
theorem allocate (hk : 1 ≤ k) (size : k ≤ b) (w : Money k)
    (sum : (∑ i,w i) = edges (k+b)) :
    ∃ (p s : Fin k → Fin k) (q : Fin b → Fin k) (d : Fin k → ℕ), Monotone d ∧
      ∀ j, mass (paint p (fun y : Fin b => y) q (stripe p s d)) univ {j} = 2*w j := by
  let f : Fin k → Fin b := fun x => ⟨b-1-x.val,by omega⟩
  have inj : Function.Injective f := by intro x y e; have := congrArg Fin.val e; dsimp [f] at this; omega
  let a := price (fun x : Fin k => x)
  let g := price (fun y : Fin b => y)
  let m := fun y => if y ∈ univ.image f then 0 else g y
  have pair (x) : a x + g (f x) = k-1 := by
    unfold a g
    rw [star,star]
    dsimp [f]
    omega
  have total : (∑ x,a x) + (∑ y,g y) = (∑ y,m y) + k*(k-1) := by
    have h : (∑ x,a x) + (∑ x,g (f x)) = k*(k-1) := by
      rw [← sum_add_distrib]; simp [pair]
    have h' : (∑ y,g y) = (∑ y,m y) + ∑ x,g (f x) := partition inj g
    omega
  have all : (∑ i,w i) = (∑ y,m y) + k*(k-1+b) := by
    unfold a g at total
    rw [total_price,total_price,Fintype.card_fin,Fintype.card_fin] at total
    rw [sum,cross,mul_add]
    omega
  have ok (Z : Finset (Fin b)) (_ : ∀ x ∈ Z, ∀ y, x < y → y ∈ Z)
      (z : Fin b) (_ : z ∈ Z) : k*m z ≤ (∑ u ∈ Z, m u) + k*(k-1+b) := by
    apply le_add_left
    apply Nat.mul_le_mul_left
    unfold m g
    rw [star]
    split <;> omega
  obtain ⟨q,v,sv,cost⟩ := pay hk m w univ (fun _ _ _ _ => mem_univ _) all ok
  obtain ⟨p,s,d,mono,eq⟩ := sorted hk size v sv
  let r : Fin b → Fin k := Function.extend f p q
  refine ⟨p,s,r,d,mono,fun j => ?_⟩
  have pm : mass (paint p (fun y : Fin b => y) r (stripe p s d)) univ {j} =
      2*bill univ a p j + 2*bill univ g r j +
        2*(∑ x, ∑ y : Fin b, if stripe p s d x y = j then 1 else 0) := by
    convert paint_mass p (fun y : Fin b => y) r (stripe p s d) j using 1
    unfold mass pairs
    congr 1
    ext e
    simp
  have bills : bill univ a p j + bill univ g r j =
      bill univ m q j + bill univ (fun _ => k-1) p j := by
    unfold bill
    rw [partition inj (fun y => if r y = j then g y else 0)]
    have out (y : Fin b) :
        (if y ∈ univ.image f then 0 else if r y = j then g y else 0) =
        if q y = j then m y else 0 := by
      by_cases h : y ∈ univ.image f
      · simp only [m,if_pos h,ite_self]
      have no : ¬ ∃ x, f x = y := by simpa using h
      simp [r,Function.extend,m,h,no]
    simp_rw [out]
    rw [add_left_comm,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    have rf : r (f x) = p x := inj.extend_apply _ _ _
    by_cases e : p x = j <;> simp [rf,e,pair]
  rw [pm,cost j,eq j]
  omega
end Rainbow.Nested
