import Rainbow.Unequal

/-! Assign the same primary label to all internal positions of a row.
Only the common part of width b can need a second label. -/
namespace Rainbow.Unequal
open Finset Cuts Rectangle
variable {k b : ℕ} {I : Type*} [DecidableEq I] {U : Finset I} {w : Money k}

theorem assign (hk : 1 ≤ k) (hb : 0 < b)
    (a : I → ℕ) (h : ∀ x ∈ U, a x ≤ b)
    (sum : (∑ i, w i) = ∑ x ∈ U, (a x + b)) (few : (live w).card ≤ U.card) :
    ∃ (p s : I → Fin k) (d : I → ℕ), (∀ x ∈ U, d x ≤ b) ∧
      ∀ i, w i = ∑ x ∈ U,
        ((if i = s x then d x else 0) + (if i = p x then a x + b - d x else 0)) := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · refine ⟨fun _ => ⟨0,hk⟩,fun _ => ⟨0,hk⟩,fun _ => 0,by simp,fun i => ?_⟩
      have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [sum,sum_empty] at this
      rw [sum_empty]
      omega
    obtain ⟨x,hx,i,j,t,v,ht,hv,fv,cost⟩ := debit ne hb (m := fun x => a x + b)
      (fun x hx => by have := h x hx; dsimp; omega) sum few
    obtain ⟨p,s,d,lim,eq⟩ := ih _ (erase_ssubset hx)
      (fun z hz => h z (mem_erase.mp hz).2) hv fv
    refine ⟨Function.update p x j,Function.update s x i,Function.update d x t,?_,?_⟩
    · intro z hz
      by_cases e : z = x
      · subst z; rw [Function.update_self]; exact ht
      simpa [e] using lim z (mem_erase.mpr ⟨e,hz⟩)
    intro c
    rw [cost c,eq c,← sum_erase_add _ _ hx]
    simp only [Function.update_self,add_assoc]
    congr 1
    apply sum_congr rfl
    intro z hz
    simp only [Function.update_of_ne (mem_erase.mp hz).1]

private theorem pieces (S : Finset (Fin b)) (p s i : Fin k) :
    (∑ y : Fin b, if (if y ∈ S then s else p) = i then 1 else 0) =
      (if i = s then S.card else 0) + (if i = p then b-S.card else 0) := by
  rw [← sum_add_sum_compl S]
  have left : (∑ y ∈ S, if (if y ∈ S then s else p) = i then 1 else 0) =
      ∑ _y ∈ S, if i = s then 1 else 0 :=
    sum_congr rfl fun y hy => by simp [hy,eq_comm]
  have right : (∑ y ∈ Sᶜ, if (if y ∈ S then s else p) = i then 1 else 0) =
      ∑ _y ∈ Sᶜ, if i = p then 1 else 0 :=
    sum_congr rfl fun y hy => by simp [mem_compl.mp hy,eq_comm]
  rw [left,right]
  split_ifs <;> simp [card_compl]

theorem rows (hk : 1 ≤ k) (hb : 0 < b)
    (a : I → ℕ) (h : ∀ x ∈ U, a x ≤ b)
    (sum : (∑ i, w i) = ∑ x ∈ U, (a x + b)) (few : (live w).card ≤ U.card) :
    ∃ (p s : I → Fin k) (f : I → Fin b → Fin k),
      (∀ x y, f x y = p x ∨ f x y = s x) ∧
      ∀ i, w i = (∑ x ∈ U, if p x = i then a x else 0) +
        ∑ x ∈ U, ∑ y, if f x y = i then 1 else 0 := by
  obtain ⟨p,s,d,lim,eq⟩ := assign hk hb a h sum few
  have ex (x : I) : ∃ S : Finset (Fin b), x ∈ U → S.card = d x := by
    by_cases hx : x ∈ U
    · obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin b))) (n := d x)
        (by simpa using lim _ hx)
      exact ⟨S,fun _ => hs⟩
    exact ⟨∅,fun he => (hx he).elim⟩
  choose S hs using ex
  refine ⟨p,s,fun x y => if y ∈ S x then s x else p x,fun x y => ?_,fun i => ?_⟩
  · by_cases e : y ∈ S x <;> simp [e]
  rw [eq,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [pieces,hs x hx]
  have := lim x hx
  by_cases hp : i = p x
  · simp only [hp,if_true]; omega
  simp only [hp,Ne.symm hp,if_false]; omega
end Rainbow.Unequal
