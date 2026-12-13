import Rainbow.Spines
/-! General estimates from a cover on each spine. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

lemma count_same (sym : ∀ x y, c x y = c y x) (T : Finset V) (x : V) :
    (∑ y ∈ T, count T (fun z => y ≠ z ∧ c x z = c y z)) =
      ∑ z ∈ T, (nbr c T {c x z} z).card := by
  rw [swap_count T T (fun y z => y ≠ z ∧ c x z = c y z)]
  apply sum_congr rfl
  intro z _
  unfold count sel
  congr 1
  ext y
  simp only [mem_filter,mem_nbr,mem_singleton]
  rw [sym y z, ne_comm (a := y) (b := z),eq_comm (a := c x z)]

lemma row_palette {F : Finset C} (cap : ∀ i ∈ F, (nbr c T {i} x).card ≤ b) :
    (nbr c T F x).card ≤ F.card*b := by
  apply le_trans _ (card_biUnion_le_card_mul F (fun i => nbr c T {i} x) b cap)
  apply card_le_card
  intro y hy
  obtain ⟨a,e,d⟩ := mem_nbr.mp hy
  exact mem_biUnion.mpr ⟨_,d,mem_nbr.mpr ⟨a,e,mem_singleton_self _⟩⟩

lemma few_light (sym : ∀ x y, c x y = c y x) (P : Cover c S q) (sub : T ⊆ S)
    (light : ∀ x ∈ T, ∀ i, (nbr c T {i} x).card ≤ s) :
    T.card ≤ 2+(2*q+1)*s := by
  rcases T.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨x,hx⟩ := ne
  have step (y : V) (hy : y ∈ T) :
      T.card ≤ 2+2*q*s + count T (fun z => y ≠ z ∧ c x z = c y z) := by
    let F := P.L x y
    have a : (nbr c T F x).card ≤ q*s := (row_palette fun i _ =>
      light x hx i).trans (Nat.mul_le_mul_right _ (P.size x (sub hx) y (sub hy)))
    have b' : (nbr c T F y).card ≤ q*s := (row_palette fun i _ =>
      light y hy i).trans (Nat.mul_le_mul_right _ (P.size x (sub hx) y (sub hy)))
    apply le_trans _ (Nat.add_le_add_right (show
        (({x,y} : Finset V) ∪ (nbr c T F x ∪ nbr c T F y)).card ≤ 2+2*q*s from
      (card_union_le _ _).trans (by
        have := card_union_le (nbr c T F x) (nbr c T F y)
        have := card_insert_le x ({y} : Finset V)
        rw [card_singleton] at this
        linarith)) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    simp only [mem_union,mem_sel]
    have goal : z ∈ ({x,y} : Finset V) ∪ (nbr c T F x ∪ nbr c T F y) ∨ (y ≠ z ∧ c x z = c y z) := by
      by_cases xz : x = z
      · exact .inl (by simp [xz])
      by_cases yz : y = z
      · exact .inl (by simp [yz])
      rcases P.hit x (sub hx) y (sub hy) z (sub hz) xz yz with e|e|e
      · exact .inr ⟨yz,e⟩
      · exact .inl (mem_union_right _ (mem_union_left _ (mem_nbr.mpr ⟨hz,xz,e⟩)))
      · exact .inl (mem_union_right _ (mem_union_right _ (mem_nbr.mpr ⟨hz,yz,e⟩)))
    simpa only [mem_union,hz,true_and] using goal
  have u := below T _ step
  rw [sum_add_distrib,sum_const,smul_eq_mul,count_same sym] at u
  have t' := times T s fun z hz => light z hz (c x z)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show T.Nonempty from ⟨x,hx⟩))
  linarith only [u,t']

/-- Lists at both ends of an edge cost little in aggregate. -/
theorem small_row [Fintype C] (H : Caps c S B b A) (P : Cover c S q) (hx : x ∈ S) :
    (nbr c S B x).card ≤ (5*q+4)*b := by
  let U := nbr c S B x
  have hU : U ⊆ S := filter_subset _ _
  let D := P.L x
  have short (y : V) (hy : y ∈ U) : (D y).card ≤ q := P.size x hx y (hU hy)
  let f (y z : V) := y ≠ z ∧ c y z ∈ (univ : Finset C) ∧ c y z ∈ D y ∧ c y z ∈ D z
  let g (y z : V) := y = z ∨ z ∈ nbr c S (D y ∩ B) x ∨ z ∈ nbr c S {c x y} y
  have gc (y : V) (hy : y ∈ U) : count U (g y) ≤ (q+1)*b+1 := by
    have lim := degree_bound H.sym (hU hy) (H.small _ (mem_nbr.mp hy).2.2)
    have low : (nbr c S (D y ∩ B) x).card ≤ q*b :=
      (row_palette fun i hi => degree_bound H.sym hx (H.small _ (mem_inter.mp hi).2)).trans
        (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans (short y hy)))
    have sub : sel U (g y) ⊆ insert y (nbr c S (D y ∩ B) x ∪ nbr c S {c x y} y) := by
      intro z hz
      obtain ⟨_,h⟩ := mem_sel.mp hz
      exact mem_insert.mpr (h.imp Eq.symm mem_union.mpr)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (by have := (card_union_le _ _).trans (Nat.add_le_add low lim)
          rw [Nat.add_mul,one_mul]; omega))
  have one (y : V) (hy : y ∈ U) (z : V) (hz : z ∈ U) (a : ¬g y z) (d : ¬g z y) :
      c y z ∈ D y := by
    obtain ⟨sz,xz,col⟩ := mem_nbr.mp hz
    have yz : y ≠ z := fun e => a (.inl e)
    rcases P.hit x hx y (hU hy) z sz xz yz with e|e|e
    · exact (d (.inr (.inr (mem_nbr.mpr ⟨hU hy,yz.symm,
        mem_singleton.mpr ((H.sym z y).trans e.symm)⟩)))).elim
    · exact (a (.inr (.inl (mem_nbr.mpr ⟨sz,xz,mem_inter.mpr ⟨e,col⟩⟩)))).elim
    · exact e
  have step (y : V) (hy : y ∈ U) :
      U.card ≤ count U (f y) + (count U (g y) + count U (fun z => g z y)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases a : g y z
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hz,a⟩))
    by_cases d : g z y
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hz,d⟩))
    exact mem_union_left _ (mem_sel.mpr ⟨hz,fun e => a (.inl e),mem_univ _,
      one y hy z hz a d, (H.sym y z).symm ▸ one z hz y hy d a⟩)
  have ff : (∑ y ∈ U, count U (f y)) ≤ 3*U.card*q*b :=
    both hU D (fun i _ => H.all i) short (by rw [← sq]; exact H.sq)
  have gg := times U _ gc
  have u := below U _ step
  rw [sum_add_distrib,sum_add_distrib,← swap_count U U g] at u
  change U.card ≤ _
  by_cases hu : U.card = 0
  · simp [hu]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hu)
  linarith only [u,ff,gg,Nat.mul_le_mul_left U.card H.pos]
end Rainbow.Book
