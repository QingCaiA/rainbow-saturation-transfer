import Rainbow.Arms
import Rainbow.Transversal

/-! Collapse all exceptional rich spines into the two incident lists.
No restriction on the colour distribution enters this step. -/
namespace Rainbow.Hinge
open Finset Book Canopy Gluing
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq C] {c : V → V → C} {a z i j : V} {d q : ℕ}

private def Eligible (c : V → V → C) (d : ℕ) (a z i : V) :=
  Page c a z i ∧ Hub c d a ∧ Flexible c d a i (c z i)

private noncomputable def block (P : Barrier c q) (a z i : V) :=
  P.L a i ∪ P.L z i

private lemma see (P : Barrier c q) (p : Page c a z i) (r : Page c a z j)
    (ne : i ≠ j) (l : P.rank a i = P.rank a j) (t : P.rank z i = P.rank z j)
    (miss : c a j ∉ block P a z i) (miss' : c z j ∉ block P a z i) :
    c i j ∉ inks c a z j := by
  have h : c i j ∈ block P a z i := by
    rcases P.cover a i j p.xv r.xv ne l with e|e|e
    · exact (miss (mem_union_left _ e)).elim
    · exact mem_union_left _ e
    rcases P.cover z i j p.yv r.yv ne t with f|f|f
    · exact (miss' (mem_union_right _ f)).elim
    · exact mem_union_right _ f
    exact (r.diff (e.symm.trans f)).elim
  intro m
  simp only [inks,mem_insert,mem_singleton] at m
  exact m.elim (fun e => miss (e ▸ h)) (fun e => miss' (e ▸ h))

noncomputable def allowance (q : ℕ) := q*q*((q+q+1)*(q+q+2))

theorem flexible_cover (sc : ∀ u v, c u v = c v u) (bad : ¬ Frame c d)
    (P : Barrier c q) (a z : V) :
    ∃ L : Finset C, L.card ≤ allowance q ∧
      ∀ i, Page c a z i → (Hub c d a ∧ Flexible c d a i (c z i)) → c a i ∈ L ∨ c z i ∈ L := by
  classical
  let rank (i : V) := (P.rank a i,P.rank z i)
  let T (b : Fin q × Fin q) (i : V) := Eligible c d a z i ∧ rank i = b
  have each (b) : ∃ L : Finset C, L.card ≤ (q+q+1)*(q+q+2) ∧
      ∀ i, T b i → c a i ∈ L ∨ c z i ∈ L := by
    refine cover_pairs (T b) _ _ (q+q) (block P a z)
      (fun i _ => (card_union_le ..).trans (Nat.add_le_add (P.bound ..) (P.bound ..))) ?_
    rintro i ⟨⟨p,f⟩,hi⟩ j ⟨⟨r,g⟩,hj⟩ u v
    simp only [mem_insert,not_or] at u v
    have ne : i ≠ j := fun e => u.1 (by rw [e])
    obtain ⟨l,t⟩ := Prod.mk.inj (hi.trans hj.symm)
    by_contra! no
    apply bad
    refine join_arms f.1 p r ?_ f.2 g.2 ?_ (see P p r ne l t u.2.2 v.2.2)
    · apply disjoint_left.mpr
      intro k hk hk'
      simp only [inks,mem_insert,mem_singleton] at hk hk'
      rcases hk with rfl|rfl <;> rcases hk' with e|e
      · exact u.1 e.symm
      · exact v.1 e.symm
      · exact u.2.1 e.symm
      exact v.2.1 e.symm
    rw [sc i j]
    exact see P r p ne.symm l.symm t.symm no.1 no.2
  choose L h using each
  refine ⟨univ.biUnion L,?_,?_⟩
  · apply le_trans (card_biUnion_le_card_mul univ L _ (fun i _ => (h i).1))
    simp [allowance]
  intro i p f
  exact ((h (rank i)).2 _ ⟨⟨p,f⟩,rfl⟩).imp
    (fun e => mem_biUnion.mpr ⟨_,mem_univ _,e⟩) (fun e => mem_biUnion.mpr ⟨_,mem_univ _,e⟩)

noncomputable def width (d : ℕ) := 42 + d + 2 * allowance (d+6+1) + 1

theorem collapse [Fintype C] (sc : ∀ u v, c u v = c v u) (bad : ¬ Frame c d) (S : Finset V) :
    Nonempty (Gem.Relaxed c S (width d)) := by
  classical
  obtain ⟨P⟩ := obstruction (c := c) (d := d+6) (by
    rintro ⟨x,y,h⟩
    exact bad (deep_frame h))
  choose J hJ using incident sc d
  choose K hK using flexible_cover sc bad P
  have ls (a z : V) : ∃ L : Finset C, L.card ≤ width d ∧
      ∀ i, a ≠ i → z ≠ i → c a i = c z i ∨ c a i ∈ L ∨ c z i ∈ L ∨
        (c a z ∈ J a i ∧ c a z ∈ J z i) := by
    by_cases rich : Rich c d a z
    · refine ⟨insert (c a z) (K a z ∪ K z a),?_,?_⟩
      · apply (card_insert_le ..).trans
        have sz := (card_union_le (K a z) (K z a)).trans (Nat.add_le_add (hK a z).1 (hK z a).1)
        unfold width
        omega
      intro i ai zi
      by_cases diff : c a i = c z i
      · exact .inl diff
      by_cases l : c a i ∈ insert (c a z) (K a z ∪ K z a)
      · exact .inr (.inl l)
      by_cases r : c z i ∈ insert (c a z) (K a z ∪ K z a)
      · exact .inr (.inr (.inl r))
      simp only [mem_insert,mem_union,not_or] at l r
      have pg : Page c a z i := ⟨ai,zi,diff,l.1,r.1⟩
      refine .inr (.inr (.inr ⟨(hJ a i).2 _ rich pg (fun f =>
        ((hK a z).2 _ pg f).elim l.2.1 r.2.1),?_⟩))
      rw [sc a z]
      have rev := page_flip sc pg
      exact (hJ z i).2 _ (rich_flip sc rich) rev (fun f =>
        ((hK z a).2 _ rev f).elim r.2.2 l.2.2)
    unfold Rich at rich
    push_neg at rich
    obtain ⟨F,s,h⟩ := rich
    refine ⟨insert (c a z) F,(card_insert_le ..).trans (by unfold width; omega),?_⟩
    intro i ai zi
    by_contra! no
    simp only [mem_insert,not_or] at no
    exact no.2.2.1.2 (h i ⟨ai,zi,no.1,no.2.1.1,no.2.2.1.1⟩ no.2.1.2)
  choose L hL using ls
  exact ⟨L,J,fun x _ y _ => (hL x y).1,fun x _ i _ =>
    (hJ x i).1.trans (by unfold width;omega),fun x _ y _ v _ => (hL x y).2 v⟩

open Filter
theorem force_frame (d : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → Frame c d := by
  obtain ⟨L,hL,h⟩ := book_budget (Gem.coeff (width d)) (by unfold Gem.coeff; omega)
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k h hk
  obtain ⟨_,b,A,w,B,ws,bp,ba,wa,wb,size,cap,room,large⟩ := h
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨sc,hw⟩
  by_contra bad
  have H : Caps c univ B b A :=
    ⟨sc,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  obtain ⟨P⟩ := collapse sc bad univ
  have bd := Gem.list_bound H P (by simpa using cap) (by simpa using size) (by simpa using room)
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum, mul_sum]
    exact sum_congr rfl fun i _ => hw i
  rw [hm] at bd
  omega

end Rainbow.Hinge
