import Mathlib.Data.Fintype.Prod
import Rainbow.Tips

/-! A rooted edge can grow a tree with a fixed apex, keeping all future
choices available after boundedly many colours have been excluded. -/
open Finset
namespace Rainbow.Canopy
open Book
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S U T Y : Finset V} {c : V → V → C} {B : Finset C} {x z : V}
  {b A q m d s : ℕ}


noncomputable def Deep (c : V → V → C) (d : ℕ) (x : V) : ℕ → V → Prop :=
  Nat.rec (motive := fun _ => V → Prop) (fun y => x ≠ y)
    (fun _ previous y => x ≠ y ∧ ∀ F : Finset C, F.card ≤ d →
      ∃ u, previous u ∧ y ≠ u ∧ c x u ≠ c y u ∧ c x u ∉ F ∧ c y u ∉ F)

lemma descend {y : V} (p : Deep c d x (m+1) y) : Deep c d x m y := by
  induction m generalizing y with
  | zero => exact p.1
  | succ m ih =>
    refine ⟨p.1,fun F hf => ?_⟩
    obtain ⟨u,h,g⟩ := p.2 F hf
    exact ⟨u,ih h,g⟩

structure Barrier (c : V → V → C) (q : ℕ) where
  rank : V → V → Fin q
  L : V → V → Finset C
  bound : ∀ x y, (L x y).card ≤ q
  cover : ∀ x y u, x ≠ y → x ≠ u → y ≠ u → rank x y = rank x u →
    c x u ∈ L x y ∨ c y u ∈ L x y ∨ c y u = c x u

theorem obstruction (bad : ¬ ∃ x y, Deep c d x (d+1) y) :
    Nonempty (Barrier c (d+1)) := by
  have opt (x y : V) : ∃ i : Fin (d+1), (x ≠ y → Deep c d x i.val y) ∧
      ¬ Deep c d x (i.val+1) y := by
    have e : ∃ i : ℕ, ¬ Deep c d x (i+1) y := ⟨d,fun a => bad ⟨x,y,a⟩⟩
    refine ⟨⟨Nat.find e,Nat.lt_succ_of_le (Nat.find_min' e
      (show ¬ Deep c d x (d+1) y from fun a => bad ⟨x,y,a⟩))⟩,?_,Nat.find_spec e⟩
    intro ne
    change Deep c d x (Nat.find e) y
    cases h : Nat.find e with
    | zero => exact ne
    | succ n => exact of_not_not (Nat.find_min e (show n < Nat.find e by omega))
  choose r hr using opt
  have block (x y : V) : ∃ L : Finset C, L.card ≤ d+1 ∧ ∀ u, x ≠ y → x ≠ u → y ≠ u →
      r x y = r x u → c x u ∈ L ∨ c y u ∈ L ∨ c y u = c x u := by
    by_cases ne : x = y
    · exact ⟨∅,by simp,fun _ e => (e ne).elim⟩
    have h := (hr x y).2
    change ¬ (x ≠ y ∧ ∀ F : Finset C, F.card ≤ d →
      ∃ u, Deep c d x (r x y).val u ∧ y ≠ u ∧ c x u ≠ c y u ∧ c x u ∉ F ∧ c y u ∉ F) at h
    push_neg at h
    obtain ⟨F,lim,hF⟩ := h ne
    refine ⟨F,by omega,fun u _ xu yu same => ?_⟩
    by_contra! no
    exact no.2.1 (hF u (same.symm ▸ (hr x u).1 xu) yu (Ne.symm no.2.2) no.1)
  choose L hl using block
  exact ⟨r,L,fun x y => (hl x y).1,fun x y => (hl x y).2⟩

/-- A two-sided list bound with directed exceptions. -/
private lemma local_bound (H : Caps c S B b A) (sub : Y ⊆ S) (hs : A ≤ s*s)
    (D : V → Finset C) (short : ∀ y ∈ Y, (D y).card ≤ q)
    (g : V → V → Prop) (few : ∀ y ∈ Y, count Y (g y) ≤ m)
    (hit : ∀ y ∈ Y, ∀ u ∈ Y, ¬ g y u → ¬ g u y → y ≠ u ∧ c y u ∈ D y) :
    Y.card ≤ 3*q*s + 2*m := by
  let f (y u : V) := y ≠ u ∧ c y u ∈ (univ : Finset C) ∧ c y u ∈ D y ∧ c y u ∈ D u
  have step (y : V) (hy : y ∈ Y) :
      Y.card ≤ count Y (f y) + (count Y (g y) + count Y (fun u => g u y)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro u hu
    by_cases a : g y u
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hu,a⟩))
    by_cases b' : g u y
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hu,b'⟩))
    obtain ⟨ne,h⟩ := hit y hy u hu a b'
    exact mem_union_left _ (mem_sel.mpr ⟨hu,ne,mem_univ _,h,
      (H.sym y u).symm ▸ (hit u hu y hy b' a).2⟩)
  have ff : (∑ y ∈ Y, count Y (f y)) ≤ 3*Y.card*q*s :=
    both sub D (fun i _ => H.all i) short hs
  have all := below Y _ step
  rw [sum_add_distrib,sum_add_distrib,← swap_count Y Y g] at all
  rcases Y.eq_empty_or_nonempty with rfl|ne
  · simp
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
  linarith only [all,ff,times Y _ few]

private lemma fibres {I : Type*} [Fintype I] (r : V → I)
    (h : ∀ T ⊆ Y, (∀ y ∈ T, ∀ u ∈ T, r y = r u) → T.card ≤ m) :
    Y.card ≤ Fintype.card I * m := by
  have g := by_label Y univ (fun _ => True) r m (by simp) (by
    intro i _
    exact h (sel Y (fun v => True ∧ r v = i)) (fun _ e => (mem_sel.mp e).1) fun _ a _ b' => (mem_sel.mp a).2.2.trans (mem_sel.mp b').2.2.symm)
  rwa [all_count Y (by simp),card_univ] at g

private lemma banned (Y : Finset V) (x : V) (L : Finset C)
    (cap : ∀ u ∈ Y, count Y (fun v => c x v = c x u) ≤ m) :
    count Y (fun u => c x u ∈ L) ≤ L.card*m := by
  apply by_label Y L _ (c x) _ (fun _ _ a => a)
  intro i _
  by_cases e : ∃ u ∈ Y, c x u = i
  · obtain ⟨u,hu,rfl⟩ := e
    exact (smaller fun _ _ a => a.2).trans (cap u hu)
  have empty : sel Y (fun u => c x u ∈ L ∧ c x u = i) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro u hu
    exact e ⟨u,(mem_sel.mp hu).1,(mem_sel.mp hu).2.2⟩
  simp [count,empty]

def Light (c : V → V → C) (S : Finset V) (m : ℕ) (x y : V) :=
  x ≠ y ∧ (nbr c S {c x y} x).card ≤ m

private lemma light_cap (sub : Y ⊆ S) (light : ∀ y ∈ Y, Light c S m x y)
    (u : V) (hu : u ∈ Y) : count Y (fun v => c x v = c x u) ≤ m := by
  apply le_trans _ (light u hu).2
  exact card_le_card fun v hv => mem_nbr.mpr ⟨sub (mem_sel.mp hv).1,
    (light v (mem_sel.mp hv).1).1,mem_singleton.mpr (mem_sel.mp hv).2⟩

noncomputable def factor (q : ℕ) := (q+1)^2*(12*q+8)

theorem two_views (H : Caps c S B b A) (P : Barrier c q) (sub : U ⊆ S)
    (su : Y ⊆ U) (hs : A ≤ m*m) (pos : 1 ≤ m)
    (h : ∀ y ∈ Y, Light c S m x y ∧ Light c U m z y ∧ c x y ≠ c z y) :
    Y.card ≤ factor q * m := by
  have bound := fibres (Y := Y) (fun y => (P.rank x y,P.rank z y))
    (m := 3*(q+q)*m + 2*(q*m+q*m+1)) (by
      intro T st same
      let D (y : V) := P.L x y ∪ P.L z y
      let g (y u : V) := y = u ∨ c x u ∈ P.L x y ∨ c z u ∈ P.L z y
      refine local_bound H ((st.trans su).trans sub) hs D (fun y _ =>
        (card_union_le _ _).trans (Nat.add_le_add (P.bound _ _) (P.bound _ _))) g ?_ ?_
      · intro y _
        have a := banned T x (P.L x y) (light_cap ((st.trans su).trans sub)
          (fun u hu => (h u (st hu)).1))
        have b' := banned T z (P.L z y) (light_cap (st.trans su)
          (fun u hu => (h u (st hu)).2.1))
        apply le_trans (card_le_card (show sel T (g y) ⊆ insert y
          (sel T (fun u => c x u ∈ P.L x y) ∪ sel T (fun u => c z u ∈ P.L z y)) from ?_))
        · exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
            (Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ (P.bound _ _)))
              (b'.trans (Nat.mul_le_mul_right _ (P.bound _ _))))) _)
        intro u hu
        obtain ⟨tu,e|e|e⟩ := mem_sel.mp hu
        · exact mem_insert.mpr (.inl e.symm)
        · exact mem_insert_of_mem (mem_union_left _ (mem_sel.mpr ⟨tu,e⟩))
        exact mem_insert_of_mem (mem_union_right _ (mem_sel.mpr ⟨tu,e⟩))
      intro y hy u hu ng _
      obtain ⟨xy,zy,_⟩ := h y (st hy)
      obtain ⟨xu,zu,ne⟩ := h u (st hu)
      have yu : y ≠ u := fun e => ng (.inl e)
      obtain ⟨a,b'⟩ := Prod.mk.inj (same y hy u hu)
      refine ⟨yu,?_⟩
      rcases P.cover x y u xy.1 xu.1 yu a with l|l|l
      · exact (ng (.inr (.inl l))).elim
      · exact mem_union_left _ l
      rcases P.cover z y u zy.1 zu.1 yu b' with r|r|r
      · exact (ng (.inr (.inr r))).elim
      · exact mem_union_right _ r
      exact (ne (l.symm.trans r)).elim)
  rw [Fintype.card_prod,Fintype.card_fin] at bound
  apply bound.trans
  unfold factor
  linarith only [Nat.mul_le_mul_left (q*q) pos,Nat.zero_le (q^3*m),Nat.zero_le (q^2*m),
    Nat.zero_le (q*m),Nat.zero_le m]

theorem one_view (H : Caps c S B b A) (P : Barrier c q) (hx : x ∈ S) :
    (nbr c S B x).card ≤ factor q * b := by
  let Y := nbr c S B x
  have sy : Y ⊆ S := filter_subset _ _
  have lit (y) (hy : y ∈ Y) : Light c S b x y :=
    ⟨(mem_nbr.mp hy).2.1,degree_bound H.sym hx (H.small _ (mem_nbr.mp hy).2.2)⟩
  have bound := fibres (Y := Y) (P.rank x) (m := 3*q*b + 2*(q*b+b+1)) (by
    intro T st same
    let g (y u : V) := y = u ∨ c x u ∈ P.L x y ∨ c y u = c x y
    refine local_bound H (st.trans sy) (by rw [← sq]; exact H.sq) (P.L x)
      (fun y _ => P.bound _ _) g ?_ ?_
    · intro y hy
      have a := banned T x (P.L x y)
        (light_cap (st.trans sy) (fun u hu => lit u (st hu)))
      have l := degree_bound H.sym (sy (st hy)) (H.small _ (mem_nbr.mp (st hy)).2.2)
      apply le_trans (card_le_card (show sel T (g y) ⊆ insert y
        (sel T (fun u => c x u ∈ P.L x y) ∪ nbr c S {c x y} y) from ?_))
      · exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ (P.bound _ _))) l)) _)
      intro u hu
      obtain ⟨tu,e|e|e⟩ := mem_sel.mp hu
      · exact mem_insert.mpr (.inl e.symm)
      · exact mem_insert_of_mem (mem_union_left _ (mem_sel.mpr ⟨tu,e⟩))
      by_cases yu : y = u
      · exact mem_insert.mpr (.inl yu.symm)
      exact mem_insert_of_mem (mem_union_right _ (mem_nbr.mpr ⟨sy (st tu),yu,mem_singleton.mpr e⟩))
    intro y hy u hu ng gn
    have yu : y ≠ u := fun e => ng (.inl e)
    refine ⟨yu,?_⟩
    rcases P.cover x y u (lit _ (st hy)).1 (lit _ (st hu)).1 yu (same y hy u hu) with l|l|l
    · exact (ng (.inr (.inl l))).elim
    · exact l
    exact (gn (.inr (.inr ((H.sym u y).trans l)))).elim)
  rw [Fintype.card_fin] at bound
  apply bound.trans
  unfold factor
  linarith only [Nat.mul_le_mul_left q H.pos,Nat.zero_le (q^3*b),Nat.zero_le (q^2*b),
    Nat.zero_le (q*b),Nat.zero_le b]
end Rainbow.Canopy
