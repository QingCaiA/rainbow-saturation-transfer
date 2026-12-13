import Rainbow.Tips
/-! Two uses of pairwise intersection force a large monochromatic degree. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable [Fintype C] {r : V → C} {a : ℕ}

lemma not_small (H : Caps c S B b A) (hv : v ∈ S) (sub : T ⊆ S) {i : C}
    (big : b < (nbr c T {i} v).card) : i ∉ B := fun h =>
  not_le_of_gt big ((card_le_card (filter_subset_filter _ sub)).trans
    (degree_bound H.sym hv (H.small _ h)))

/-- A small edge from a large star to a locally light vertex forces the
first endpoint to use one of three colours on every further edge, unless
the second endpoint uses the star colour. -/
lemma three_choices (H : Caps c S B b A) (I : Intersect c S)
    (sub : T ⊆ S) (hw : w ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (_yw : y ≠ w) (wz : w ≠ z) (yz : y ≠ z) (small : c y w ∈ B)
    {i : C} (hi : Star c T a w i) (ab : b ≤ a)
    (dim : ∀ j, (nbr c T {j} y).card ≤ a)
    (diff : c y z ≠ i) (dy : c y z ≠ c y w) :
    c w z = c y z ∨ c w z = c y w ∨ c w z = i := by
  by_contra! no
  have nb := not_small H hw sub (i := i) (by unfold Star at hi; omega)
  let F : Finset C := {i,c y w,c y z,c w z}
  have fs : F.card ≤ 4 := by
    unfold F
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp)) _)) _)
  have few : (nbr c T F y).card ≤ 4*a :=
    (row_palette fun j _ => dim j).trans (Nat.mul_le_mul_right _ fs)
  have ns : ¬ nbr c T {i} w ⊆ insert y (nbr c T F y) := by
    intro h
    have := (card_le_card h).trans (card_insert_le _ _)
    unfold Star at hi
    have := H.pos
    omega
  obtain ⟨u,hu,nu⟩ := not_subset.mp ns
  obtain ⟨tu,wu,cu⟩ := mem_nbr.mp hu
  have yu : y ≠ u := fun e => nu (mem_insert.mpr (.inl e.symm))
  have ff : c y u ∉ F := fun h => nu (mem_insert_of_mem (mem_nbr.mpr ⟨tu,yu,h⟩))
  simp only [F,mem_insert,mem_singleton,not_or] at ff
  have ine : i ≠ c y w := by rintro rfl; contradiction
  have wui := mem_singleton.mp cu
  have g := I y hy w hw u (sub tu) z hz yu wu yz wz
    (by rw [wui]; exact ff.1) ff.2.1 (by rw [wui]; exact ine)
    no.1.symm dy no.2.1
  rw [wui] at g
  exact g.elim ff.2.2.1 (fun h => h.elim ff.2.2.2 (fun e => e.elim diff.symm no.2.2.symm))

/-- When the star at y is globally large, every qualifying small edge
xy must transmit its colour to many leaves. -/
lemma transfer (H : Caps c S B b A) (I : Intersect c S)
    (sub : T ⊆ S) (hw : w ∈ S) (hy : y ∈ S) (hx : x ∈ S)
    (yw : y ≠ w) (yx : y ≠ x) (small : c y w ∈ B)
    (other : c y x ∈ B) (ne : c y x ≠ c y w) {i j : C}
    (hi : Star c T a w i) (ab : b ≤ a)
    (dim : ∀ k, (nbr c T {k} y).card ≤ a)
    (ld : (nbr c S {i} x).card ≤ b)
    (hj : Star c S b y j) (few : (nbr c S {j} w).card ≤ b) :
    b ≤ (nbr c S {j} x).card := by
  have nb := not_small H hw sub (i := i) (by unfold Star at hi; omega)
  have nj := not_small H hy (Subset.refl S) (i := j) (by unfold Star at hj; omega)
  have ji : j ≠ i := by
    rintro rfl
    have := (card_le_card (filter_subset_filter (fun u => w ≠ u ∧ c w u ∈ ({j} : Finset C))
      sub)).trans few
    unfold Star nbr at hi
    omega
  let F : Finset C := {c y x,c y w,j}
  have fc : F.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  have fy : (nbr c S F w).card ≤ 3*b := by
    apply le_trans _ (Nat.mul_le_mul_right b fc)
    apply row_palette
    intro k hk
    simp only [F,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact degree_bound H.sym hw (H.small _ other)
    · exact degree_bound H.sym hw (H.small _ small)
    · exact few
  by_contra! low
  have fx : (nbr c S F x).card ≤ 3*b := by
    apply le_trans _ (Nat.mul_le_mul_right b fc)
    apply row_palette
    intro k hk
    simp only [F,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact degree_bound H.sym hx (H.small _ other)
    · exact degree_bound H.sym hx (H.small _ small)
    · exact low.le
  suffices sub' : nbr c S {j} y ⊆ nbr c S F w ∪ (nbr c S F x ∪ nbr c S {i} x) by
    have fi : (nbr c S {i} x).card ≤ b := ld
    have := (card_le_card sub').trans ((card_union_le _ _).trans (Nat.add_le_add fy
      ((card_union_le _ _).trans (Nat.add_le_add fx fi))))
    unfold Star at hj
    omega
  intro z hz
  obtain ⟨sz,yz,cz⟩ := mem_nbr.mp hz
  have zj := mem_singleton.mp cz
  have no : c y z ∉ B := zj.symm ▸ nj
  have wz : w ≠ z := fun e => no (e ▸ small)
  have xz : x ≠ z := fun e => no (e ▸ other)
  by_cases u : c w z ∈ F
  · exact mem_union_left _ (mem_nbr.mpr ⟨sz,wz,u⟩)
  by_cases d : c x z ∈ F
  · exact mem_union_right _ (mem_union_left _ (mem_nbr.mpr ⟨sz,xz,d⟩))
  have eq := three_choices H I sub hw hy sz yw wz yz small hi ab dim
    (fun e => ji (zj.symm.trans e)) (by intro e; exact no (e.symm ▸ small))
  simp only [F,mem_insert,mem_singleton,not_or] at u d
  rw [zj] at eq
  have wi := (eq.resolve_left u.2.2).resolve_left u.2.1
  have zw := (H.sym z w).trans wi
  have ni : c y w ≠ i := fun e => nb (e ▸ small)
  have g := I y hy z sz w hw x hx yw wz.symm yx xz.symm
    (by rw [zw]; exact ni) (fun e => no (e ▸ small)) (by rw [zw,zj]; exact ji.symm)
    (by rw [H.sym z x]; exact Ne.symm d.1) (fun e => no (e ▸ other))
    (by rw [H.sym z x,zj]; exact d.2.2)
  rw [zw,H.sym z x] at g
  exact mem_union_right _ (mem_union_right _ (mem_nbr.mpr ⟨sz,xz,mem_singleton.mpr
    (((g.resolve_left ne.symm).resolve_left (Ne.symm d.2.1)).resolve_left
      (fun e => nb (e.symm ▸ other))).symm⟩))
end Rainbow.Book
