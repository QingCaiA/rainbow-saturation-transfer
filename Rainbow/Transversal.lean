import Rainbow.Spines

/-! A local covering lemma. Each object carries two colours and a list.
On disjoint pairs, at least one list must see the other object. -/
namespace Rainbow.Hinge
open Finset
variable {V C : Type*} [DecidableEq C]

theorem cover_pairs (T : V → Prop) (f g : V → C) (r : ℕ)
    (D : V → Finset C) (short : ∀ v, T v → (D v).card ≤ r)
    (conflict : ∀ v, T v → ∀ w, T w →
      f w ∉ insert (f v) (insert (g v) (D v)) →
      g w ∉ insert (f v) (insert (g v) (D v)) → f v ∈ D w ∨ g v ∈ D w) :
    ∃ F : Finset C, F.card ≤ (r+1)*(r+2) ∧ ∀ v, T v → f v ∈ F ∨ g v ∈ F := by
  classical
  induction r generalizing T D with
  | zero =>
    by_cases ex : ∃ v, T v
    · obtain ⟨v,hv⟩ := ex
      refine ⟨insert (f v) (insert (g v) (D v)),?_,?_⟩
      · have := short _ hv
        have := card_insert_le (f v) (insert (g v) (D v))
        have := card_insert_le (g v) (D v)
        omega
      intro w hw
      by_contra! no
      have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero (short _ hw))
      have := conflict v hv w hw no.1 no.2
      simp [e] at this
    exact ⟨∅,by simp,fun w hw => (ex ⟨_,hw⟩).elim⟩
  | succ r ih =>
    by_cases ex : ∃ v, T v
    · obtain ⟨v,hv⟩ := ex
      let F := insert (f v) (insert (g v) (D v))
      let U (w : V) := T w ∧ f w ∉ F ∧ g w ∉ F
      let E (w : V) := D w \ F
      have small (w) (hw : U w) : (E w).card ≤ r := by
        have drop : E w ⊂ D w := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq => ?_⟩
          have loss {i} (h : i ∈ D w) (m : i ∈ F) : False :=
            (mem_sdiff.mp (show i ∈ E w by rwa [eq])).2 m
          rcases conflict v hv w hw.1 hw.2.1 hw.2.2 with h|h
          · exact loss h (by simp [F])
          exact loss h (by simp [F])
        exact Nat.le_of_lt_succ ((card_lt_card drop).trans_le (short w hw.1))
      have cross (x) (hx : U x) (y) (hy : U y)
          (a : f y ∉ insert (f x) (insert (g x) (E x)))
          (b : g y ∉ insert (f x) (insert (g x) (E x))) :
          f x ∈ E y ∨ g x ∈ E y := by
        have lift {i} (avoid : i ∉ F) (h : i ∉ insert (f x) (insert (g x) (E x))) :
            i ∉ insert (f x) (insert (g x) (D x)) := by
          simp only [mem_insert,not_or] at h ⊢
          exact ⟨h.1,h.2.1,fun m => h.2.2 (mem_sdiff.mpr ⟨m,avoid⟩)⟩
        exact (conflict _ hx.1 _ hy.1 (lift hy.2.1 a) (lift hy.2.2 b)).imp
          (fun h => mem_sdiff.mpr ⟨h,hx.2.1⟩) (fun h => mem_sdiff.mpr ⟨h,hx.2.2⟩)
      obtain ⟨L,sz,hit⟩ := ih U E small cross
      refine ⟨F ∪ L,?_,?_⟩
      · have bf : F.card ≤ r+3 := by
          have := short _ hv
          have := card_insert_le (f v) (insert (g v) (D v))
          have := card_insert_le (g v) (D v)
          unfold F
          omega
        exact (card_union_le ..).trans ((Nat.add_le_add bf sz).trans (by nlinarith))
      intro w hw
      by_cases a : f w ∈ F
      · exact .inl (mem_union_left _ a)
      by_cases b : g w ∈ F
      · exact .inr (mem_union_left _ b)
      exact (hit w ⟨hw,a,b⟩).imp (mem_union_right _) (mem_union_right _)
    exact ⟨∅,by simp,fun w hw => (ex ⟨_,hw⟩).elim⟩

end Rainbow.Hinge
