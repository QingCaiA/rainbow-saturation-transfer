import Rainbow.GemLower

/-! Variable-width incident lists force a pencil of spines with a common page.
The pencil and its pages can be chosen after the budget is fixed. -/
open Filter Finset
namespace Rainbow.Gluing
open Book Gem
variable {V C : Type*} [DecidableEq C] {c : V → V → C} {d : ℕ} {x y z w : V}

/-- One can extend the edge with a rainbow page avoiding any d colours. -/
def Rich (c : V → V → C) (d : ℕ) (x y : V) : Prop :=
  ∀ F : Finset C, F.card ≤ d → ∃ v, Page c x y v ∧ c x v ∉ F ∧ c y v ∉ F

/-- Arbitrarily many (up to the chosen budget) different spine colours.
All the spines have z as one of their pages. -/
def Pencil (c : V → V → C) (d : ℕ) (x z : V) : Prop :=
  ∀ F : Finset C, F.card ≤ d → ∃ y, Rich c (d+2) x y ∧ Page c x y z ∧ c x y ∉ F

omit [DecidableEq C] in
theorem page_flip (sc : ∀ u v, c u v = c v u) (h : Page c x y z) :
    Page c y x z :=
  ⟨h.yv,h.xv,h.diff.symm,by rw [sc y x]; exact h.right,by rw [sc y x]; exact h.left⟩

omit [DecidableEq C] in
theorem rich_flip (sc : ∀ u v, c u v = c v u) (p : Rich c d x y) : Rich c d y x := by
  intro F hF
  obtain ⟨v,h,a,b⟩ := p F hF
  exact ⟨v,page_flip sc h,b,a⟩

theorem lists_of_failure (sc : ∀ u v, c u v = c v u)
    (bad : ¬ ∃ x z, Pencil c d x z) (S : Finset V) :
    Nonempty (Relaxed c S (d+3)) := by
  have may (x z : V) : ∃ J : Finset C, J.card ≤ d ∧
      ∀ y, Rich c (d+2) x y → Page c x y z → c x y ∈ J := by
    have h : ¬ Pencil c d x z := fun p => bad ⟨x,z,p⟩
    unfold Pencil at h
    push_neg at h
    exact h
  choose J hJ using may
  have ex (x y : V) : ∃ L : Finset C, L.card ≤ d+3 ∧
      ∀ z, x ≠ z → y ≠ z → c x z = c y z ∨ c x z ∈ L ∨ c y z ∈ L ∨
        (c x y ∈ J x z ∧ c x y ∈ J y z) := by
    by_cases p : Rich c (d+2) x y
    · refine ⟨{c x y},by simp,?_⟩
      intro z xz yz
      by_contra! no
      have h : Page c x y z := ⟨xz,yz,no.1,mt mem_singleton.mpr no.2.1,
        mt mem_singleton.mpr no.2.2.1⟩
      apply no.2.2.2 ((hJ x z).2 y p h)
      rw [sc x y]
      exact (hJ y z).2 x (rich_flip sc p) (page_flip sc h)
    unfold Rich at p
    push_neg at p
    obtain ⟨L,hL,g⟩ := p
    refine ⟨insert (c x y) L,(card_insert_le _ _).trans (by omega),?_⟩
    intro z xz yz
    by_contra! no
    have e := no.2.2.1
    have a := no.2.1
    simp only [mem_insert,not_or] at a e
    exact e.2 (g z ⟨xz,yz,no.1,a.1,e.1⟩ a.2)
  choose L hL using ex
  exact ⟨L,J,fun x _ y _ => (hL x y).1,fun x _ z _ => (hJ x z).1.trans (by omega),
    fun x _ y _ z _ => (hL x y).2 z⟩

/-- A fixed, realizable vector works for every pattern using the same d. -/
theorem forcing (d : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → ∃ x z, Pencil c d x z := by
  obtain ⟨L,hL,h⟩ := book_budget (Gem.coeff (d+3)) (by unfold Gem.coeff; omega)
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k h hk
  obtain ⟨_,b,A,w,B,ws,bp,ba,wa,wb,size,cap,room,large⟩ := h
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨sc,hw⟩
  by_contra bad
  have H : Caps c univ B b A :=
    ⟨sc,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  obtain ⟨P⟩ := lists_of_failure sc bad univ
  have bd := list_bound H P (by simpa using cap) (by simpa using size) (by simpa using room)
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum, mul_sum]
    exact sum_congr rfl fun i _ => hw i
  rw [hm] at bd
  omega
end Rainbow.Gluing
