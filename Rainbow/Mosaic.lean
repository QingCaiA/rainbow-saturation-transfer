import Rainbow.Paired

/-! Primary colours on the left are also used outside the block.
Two positions per row allow the exceptional edges to keep one colour. -/
open Finset
namespace Rainbow.Canopy
open Cuts Book
set_option linter.unusedSectionVars false
variable {k h g : ℕ} {X C : Type*}

structure Tile (c : X → X → C) (m : C) (p : X → C) where
  right : X → Prop
  ink : X → C
  rr : ∀ x y, right x → right y → c x y = m
  lr : ∀ x y, ¬ right x → right y → c x y = p x ∨ c x y = ink y
  ll : ∀ x y, ¬ right x → ¬ right y → c x y = p x ∨ c x y = p y

abbrev Slot (h : ℕ) := Fin h ⊕ (Fin h × Bool)

lemma slot_size (h : ℕ) : Fintype.card (Slot h) = 3*h := by
  simp [Slot]; omega

noncomputable def fixed (h : ℕ) := edges h + edges (2*h) + h*h

lemma whole (h : ℕ) : edges (3*h) = fixed h + h*h := by
  rw [show 3*h = h + 2*h by omega,cross]
  unfold fixed
  ring

noncomputable def extra : Slot h → ℕ :=
  Sum.elim (fun x => price (fun z : Fin h => z) x + h) (fun _ => 0)

lemma split_fixed (h : ℕ) :
    fixed h = edges (2*h) + ∑ x : Slot h, extra x := by
  simp only [extra,Slot,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,
    total_price,Fintype.card_fin,sum_const,card_univ,smul_eq_mul,sum_const_zero]
  unfold fixed
  omega

lemma extra_le (x : Slot h) : extra x ≤ 3*h := by
  rcases x with x|x
  · have a := star_price x
    have b : (univ.filter fun y => x < y).card ≤ h :=
      (card_filter_le _ _).trans (by simp)
    change price (fun z : Fin h => z) x + h ≤ _
    omega
  exact Nat.zero_le _

private lemma block (P : Slot h → Fin k) (m : Fin k) (f : Fin h → Fin h → Fin k)
    (two : ∀ y, ∃ i j, ∀ x, f y x = i ∨ f y x = j) :
    ∃ c : Slot h → Slot h → Fin k, (∀ x y, c x y = c y x) ∧ Nonempty (Tile c m P) ∧
      ∀ j, mass c univ {j} = 2*((if m = j then edges (2*h) else 0) +
        bill univ extra P j + ∑ y, ∑ x, if f y x = j then 1 else 0) := by
  choose l r hr using two
  let d (y : Fin h × Bool) := if y.2 then l y.1 else r y.1
  let p (x : Fin h) := P (.inl x)
  let a (x : Fin h) (y : Fin h × Bool) :=
    if (f y.1 x = l y.1 ↔ y.2 = true) then f y.1 x else p x
  have prop (x y) : a x y = p x ∨ a x y = d y := by
    rcases y with ⟨y,_|_⟩ <;> by_cases e : f y x = l y
    · simp [a,e]
    · right; simpa [a,d,e] using (hr y x).resolve_left e
    · simp [a,d,e]
    · simp [a,e]
  let v := fun y : Fin h × Bool => y
  let q := fun _ : Fin h × Bool => m
  letI : LinearOrder (Fin h × Bool) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let c := paint p v q a
  refine ⟨c,paint_sym _ _ _ _,⟨Sum.elim (fun _ => False) (fun _ => True),
    Sum.elim p d,?_,?_,?_⟩,?_⟩
  · rintro (x|x) (y|y) u v <;> first | exact u.elim | exact v.elim | rfl
  · rintro (x|x) (y|y) u v <;> first | exact (u trivial).elim | exact v.elim | exact prop _ _
  · rintro (x|x) (y|y) u v
    · exact (min_choice x y).imp (congrArg p) (congrArg p)
    · exact (v trivial).elim
    · exact (u trivial).elim
    exact (u trivial).elim
  intro j
  have eq : mass c univ {j} =
      2*bill univ (price (fun x : Fin h => x)) p j + 2*bill univ (price v) q j +
      2*(∑ x, ∑ y, if a x y = j then 1 else 0) := by
    convert paint_mass p v q a j using 1
    unfold mass pairs c
    congr 1
    ext e
    simp
  have pair (x y) : (∑ b : Bool, if a x (y,b) = j then 1 else 0) =
      (if f y x = j then 1 else 0) + (if p x = j then 1 else 0) := by
    rw [Fintype.sum_bool]
    by_cases e : f y x = l y
    · simp [a,e,add_comm]
    simp [a,e,Fintype.sum_bool,add_comm]
  have aeq : (∑ x, ∑ y, if a x y = j then 1 else 0) =
      (∑ y, ∑ x, if f y x = j then 1 else 0) + ∑ x, (if p x = j then h else 0) := by
    simp_rw [Fintype.sum_prod_type,pair,sum_add_distrib]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases e : p x = j <;> simp [e]
  have pb : bill univ extra P j = bill univ (price (fun x : Fin h => x)) p j +
      ∑ x, if p x = j then h else 0 := by
    simp only [bill,extra,Slot,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      ite_self,sum_const_zero,add_zero]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases e : p x = j <;> simp [← show p x = P (.inl x) from rfl,e]
  have qb : bill univ (price v) q j = if m = j then edges (2*h) else 0 := by
    by_cases e : m = j <;> simp [bill,q,e,total_price,mul_comm]
  rw [eq,pb,qb,aeq]
  ring

theorem layout (hk : 1 ≤ k) (hh : 1 ≤ h) (enough : k ≤ g*h)
    (p : Fin g × Slot h → Fin k) (m : Fin g → Fin k) (w : Money k) (total : (∑ i,w i) = g*(h*h)) :
    ∃ c : Fin g → Slot h → Slot h → Fin k,
      (∀ i x y, c i x y = c i y x) ∧ (∀ i, Nonempty (Tile (c i) (m i) (fun x => p (i,x)))) ∧
      ∀ j, (∑ i, mass (c i) univ {j}) =
        2*(bill univ (fun _ => edges (2*h)) m j + bill univ (fun x => extra x.2) p j + w j) := by
  obtain ⟨f,bills,shape⟩ := Rectangle.fill hk (A := (univ : Finset (Fin g × Fin h)))
    (B := (univ : Finset (Fin h))) (w := w) (by simpa) (by simp [total,mul_assoc])
    ((card_le_card (subset_univ _)).trans (by simpa))
  have ex (i : Fin g) := block (fun x => p (i,x)) (m i) (fun y x => f (i,y) x) fun y => by
    obtain ⟨u,v,e⟩ := shape (i,y) (mem_univ _)
    exact ⟨u,v,fun x => e x (mem_univ _)⟩
  choose c cs tile val using ex
  refine ⟨c,cs,tile,fun j => ?_⟩
  rw [← bills j,Fintype.sum_prod_type]
  simp_rw [val,card_filter]
  simp only [← mul_sum,sum_add_distrib]
  unfold bill
  rw [Fintype.sum_prod_type]

variable {I : Type*} [LinearOrder I] [Fintype I] [Fintype X] [DecidableEq X]

noncomputable def mosaic (p : I × X → C) (c : I → X → X → C) (x y : I × X) :=
  if x.1 < y.1 then p x else if y.1 < x.1 then p y else c x.1 x.2 y.2

theorem mosaic_sym (p : I × X → C) {c : I → X → X → C}
    (sc : ∀ i x y, c i x y = c i y x) (x y : I × X) :
    mosaic p c x y = mosaic p c y x := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases lt_trichotomy i j with h|rfl|h
  · simp [mosaic,h,not_lt_of_ge h.le]
  · simp [mosaic,sc]
  simp [mosaic,h,not_lt_of_ge h.le]

noncomputable def fee (x : I × X) := (univ.filter fun y : I × X => x.1 < y.1).card

theorem account (p : I × X → Fin k) (c : I → X → X → Fin k) (j : Fin k) :
    mass (mosaic p c) univ {j} = 2*bill univ fee p j + ∑ i, mass (c i) univ {j} := by
  let f (x y : I × X) := if x.1 < y.1 ∧ p x = j then 1 else 0
  let z (x y : I × X) := if x.1 = y.1 then hits j (c x.1) x.2 y.2 else 0
  have each (x y : I × X) : hits j (mosaic p c) x y = f x y + f y x + z x y := by
    rcases x with ⟨u,x⟩
    rcases y with ⟨v,y⟩
    rcases lt_trichotomy u v with a|rfl|a
    · simp [f,z,mosaic,hits,a,ne_of_lt a,not_lt_of_ge a.le]
    · simp [f,z,mosaic,hits]
    simp [f,z,mosaic,hits,a,ne_of_gt a,not_lt_of_ge a.le]
  have ft : (∑ x, ∑ y, f x y) = bill univ fee p j := by
    apply sum_congr rfl
    intro x _
    by_cases e : p x = j <;> simp [f,fee,e]
  have zt : (∑ x, ∑ y, z x y) = ∑ i, mass (c i) univ {j} := by
    simp only [Fintype.sum_prod_type,z,mass_eq]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp
  rw [mass_eq]
  simp_rw [each,sum_add_distrib]
  rw [zt,ft,sum_comm (f := fun x y => f y x),ft,two_mul]

end Rainbow.Canopy
