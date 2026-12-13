import Rainbow.Depth

/-! Packing disjoint neighbourhoods avoids paying once per scale. -/
open Finset
namespace Rainbow.Canopy
open Book
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S U T Y : Finset V} {c : V → V → C} {B : Finset C} {x z : V}
  {b A q m d s : ℕ}

variable {t : ℕ}

private def Mutual (c : V → V → C) (U : Finset V) (B : Finset C) (m : ℕ) (x y : V) :=
  c x y ∈ B ∧ m < (nbr c U {c x y} x).card ∧ m < (nbr c U {c x y} y).card

private lemma heavy (sub : U ⊆ S) (C0 : ∀ i ∈ B, mass c S {i} ≤ 2*A)
    (x : V) : count U (Mutual c U B m x) * m * m ≤ U.card * (2*A) := by
  let D := B.filter (fun i => m < (nbr c U {i} x).card)
  have cost : D.card * m ≤ U.card := by
    have f := below D m (f := fun i => (nbr c U {i} x).card)
      (fun _ h => (mem_filter.mp h).2.le)
    apply f.trans
    simp only [nbr,card_eq_sum_ones,sum_filter,mem_singleton]
    rw [sum_comm]
    have bnd (y : V) (_ : y ∈ U) :
        (∑ i ∈ D, if x ≠ y ∧ c x y = i then 1 else 0) ≤ 1 := by
      by_cases e : x = y
      · simp [e]
      simp [e]
      split <;> omega
    simpa using times U 1 bnd
  let F i := sel U (fun y => m < (nbr c U {i} y).card)
  have cap (i) (hi : i ∈ D) : (F i).card*m ≤ 2*A :=
    (below (F i) m (f := fun y => (nbr c U {i} y).card)
      fun y hy => (mem_sel.mp hy).2.le).trans
      ((total_rows sub (show F i ⊆ S from fun _ h => sub (mem_sel.mp h).1) _).trans
        (C0 _ (mem_filter.mp hi).1))
  have su : sel U (Mutual c U B m x) ⊆ D.biUnion F := by
    intro y hy
    obtain ⟨uy,b',a,g⟩ := mem_sel.mp hy
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨b',a⟩,mem_sel.mpr ⟨uy,g⟩⟩
  have h := Nat.mul_le_mul_right m ((card_le_card su).trans card_biUnion_le)
  rw [sum_mul] at h
  apply (Nat.mul_le_mul_right m (h.trans (times D _ cap))).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ cost

private lemma charge (_sc : ∀ u v, c u v = c v u) (R : V → V → Prop)
    (hit : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → c x y ∈ B → R x y ∨ R y x ∨ Mutual c T B m x y)
    (r h : ℕ) (few : ∀ x ∈ U, count U (R x) ≤ r)
    (both' : ∀ x ∈ U, count U (Mutual c T B m x) ≤ h) :
    mass c U B ≤ U.card*(2*r+h) := by
  have step (x : V) (hx : x ∈ U) : (nbr c U B x).card ≤
      count U (R x) + (count U (fun y => R y x) + count U (Mutual c T B m x)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨uy,ne,e⟩ := mem_nbr.mp hy
    rcases hit x hx y uy ne e with a|a|a
    · exact mem_union_left _ (mem_sel.mpr ⟨uy,a⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨uy,a⟩))
    exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨uy,a⟩))
  rw [mass_rows]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,sum_add_distrib,← swap_count U U R]
  linarith only [times U _ few,times U _ both']

private def Seen (c : V → V → C) (S : Finset V) (B : Finset C) (m : ℕ) (x y : V) :=
  c x y ∈ B ∧ Light c S m x y

private lemma pack (H : Caps c S B b A) (P : Barrier c q) (sub : T ⊆ S)
    (hs : A ≤ m*m) (pos : 1 ≤ m) :
    ∃ U ⊆ T, (∀ x ∈ S, count (T \ U) (Seen c S B m x) ≤ 8*(factor q*m)) ∧
      ∀ Z ⊆ S, U ⊆ Z → ∀ z : V,
        8*count U (Seen c Z Bᶜ m z) ≤ U.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∀ x ∈ S, count T (Seen c S B m x) ≤ 8*(factor q*m)
    · exact ⟨∅,empty_subset _,by simpa,by simp [count,sel]⟩
    push_neg at h
    obtain ⟨x,_,big⟩ := h
    let Y := sel T (Seen c S B m x)
    have sy : Y ⊆ T := fun _ g => (mem_sel.mp g).1
    have lt : T \ Y ⊂ T := by
      have n : 0 < Y.card := lt_of_le_of_lt (Nat.zero_le _) big
      exact Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by
        have j := card_sdiff_add_card_eq_card sy
        rw [e] at j; omega⟩
    obtain ⟨U,su,rest,low⟩ := ih _ lt (sdiff_subset.trans sub)
    refine ⟨Y ∪ U,union_subset sy (su.trans sdiff_subset),?_,?_⟩
    · rw [show T \ (Y ∪ U) = (T \ Y) \ U by ext; simp [and_assoc]]
      exact rest
    intro Z sz uz z
    have j := low Z sz (Subset.trans subset_union_right uz) z
    have lim : count Y (Seen c Z Bᶜ m z) ≤ factor q*m := by
      apply two_views (x := x) (z := z) H P sz
        ((show sel Y (Seen c Z Bᶜ m z) ⊆ Y from fun _ g => (mem_sel.mp g).1).trans
          (Subset.trans subset_union_left uz)) hs pos
      intro y hy
      obtain ⟨inY,cb,l⟩ := mem_sel.mp hy
      obtain ⟨_,b',g⟩ := mem_sel.mp inY
      exact ⟨g,l,fun e => mem_compl.mp cb (e ▸ b')⟩
    have dj : Disjoint Y U := Disjoint.mono_right su disjoint_sdiff
    change 8*(sel (Y ∪ U) (Seen c Z Bᶜ m z)).card ≤ _
    unfold count sel at *
    rw [filter_union,card_union_of_disjoint dj]
    have := card_union_le (Y.filter (Seen c Z Bᶜ m z)) (U.filter (Seen c Z Bᶜ m z))
    change 8 * (factor q*m) < Y.card at big
    omega

private lemma comparison (sc : ∀ x y, c x y = c y x) {x y : V}
    (xy : x ≠ y) (h : c x y ∈ B) :
    Seen c T B m x y ∨ Seen c T B m y x ∨ Mutual c T B m x y := by
  unfold Seen Light Mutual
  rw [sc y x]
  by_cases e : (nbr c T {c x y} x).card ≤ m
  · exact .inl ⟨h,xy,e⟩
  by_cases g : (nbr c T {c x y} y).card ≤ m
  · exact .inr (.inl ⟨h,xy.symm,g⟩)
  exact .inr (.inr ⟨h,by omega,by omega⟩)

private lemma small_union (H : Caps c S B b A) (P : Barrier c q) (su : U ⊆ S)
    (hs : 8*A ≤ m*m) (pos : 1 ≤ m)
    (low : ∀ z, 8*count U (Seen c U Bᶜ m z) ≤ U.card) :
    U.card ≤ 2*(factor q*b+1) := by
  have lim (x : V) (_ : x ∈ U) : count U (Mutual c U Bᶜ m x) ≤ U.card/4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
    have h := heavy (c := c) (B := Bᶜ) su (fun i _ => H.all i) (m := m) x
    linarith only [h,Nat.mul_le_mul_left U.card hs]
  have ub := charge (B := Bᶜ) H.sym (Seen c U Bᶜ m)
    (fun _ _ _ _ => comparison H.sym) (U.card/8) (U.card/4)
    (fun x _ => by have := low x;omega) lim
  have top : mass c U B ≤ U.card*(factor q*b) := by
    rw [mass_rows]
    exact times U _ fun x hx => (card_le_card (filter_subset_filter _ su)).trans
      (one_view H P (su hx))
  have step (x : V) (_ : x ∈ U) :
      U.card ≤ (nbr c U B x).card + (nbr c U Bᶜ x).card + 1 := by
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_insert_le x _)
    apply card_le_card
    intro y hy
    by_cases e : x = y
    · exact mem_insert.mpr (.inl e.symm)
    apply mem_insert_of_mem
    by_cases g : c x y ∈ B
    · exact mem_union_left _ (mem_nbr.mpr ⟨hy,e,g⟩)
    exact mem_union_right _ (mem_nbr.mpr ⟨hy,e,mem_compl.mpr g⟩)
  have a := below U _ step
  rw [sum_add_distrib,sum_add_distrib,← mass_rows,← mass_rows,sum_const,smul_eq_mul] at a
  rcases U.eq_empty_or_nonempty with rfl|ne
  · simp
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
  linarith only [a,ub,top,Nat.mul_le_mul_left U.card
    (show 2*(2*(U.card/8)+U.card/4) ≤ U.card by omega)]

noncomputable def cost (q : ℕ) := 64*factor q+1+4*(factor q+1)*factor q

/-- Small-class mass for the complete host, both orientations counted. -/
theorem mass_limit (H : Caps c S B (t^4) (t^6)) (P : Barrier c q)
    (size : S.card = t^5) (pt : 1 ≤ t) : mass c S B ≤ cost q*t^8 := by
  let m := 4*t^3
  have pos : 1 ≤ m := by change 0 < 4*t^3; positivity
  have hs : 8*t^6 ≤ m*m := by unfold m; linarith only [Nat.zero_le (t^6)]
  obtain ⟨U,su,rest,low⟩ := pack H P Subset.rfl (by omega : t^6 ≤ m*m) pos
  have bound := small_union H P su hs pos (low U su Subset.rfl)
  let T := S \ U
  have st : T ⊆ S := sdiff_subset
  have lim (x : V) (_ : x ∈ T) : count T (Mutual c S B m x) ≤ t^3 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
    have h := heavy (c := c) (Subset.refl S) H.small (m := m) x
    rw [size] at h
    have u : count T (Mutual c S B m x) ≤ count S (Mutual c S B m x) :=
      card_le_card fun _ hy => mem_sel.mpr ⟨st (mem_sel.mp hy).1,(mem_sel.mp hy).2⟩
    apply (Nat.mul_le_mul_right _ u).trans
    unfold m at *
    linarith only [h,Nat.zero_le (t^9)]
  have inside := charge H.sym (Seen c S B m) (fun _ _ _ _ => comparison H.sym)
    _ _ (fun x hx => rest x (st hx)) lim
  have hsub : S \ T ⊆ U := by
    intro y hy
    obtain ⟨sy,n⟩ := mem_sdiff.mp hy
    exact of_not_not (fun e => n (mem_sdiff.mpr ⟨sy,e⟩))
  have out := (times (S \ T) _ (fun x hx => one_view H P (su (hsub hx)))).trans
    (Nat.mul_le_mul_right _ ((card_le_card hsub).trans bound))
  have li := inside.trans (Nat.mul_le_mul_right _ ((card_le_card st).trans_eq size))
  apply (mass_drop H.sym B st).trans
  apply (Nat.add_le_add li (Nat.mul_le_mul_left _ out)).trans
  unfold m cost
  linarith only [Nat.mul_le_mul_left (factor q)
    (show t^4 ≤ t^8 from pow_le_pow_right₀ pt (by decide))]
end Rainbow.Canopy
