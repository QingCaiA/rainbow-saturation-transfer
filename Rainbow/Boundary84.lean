import Rainbow.Forest84

/-! The feedback hypothesis matters. Outside it, a missing edge of the
original cone yields a small linear extension. -/
namespace Rainbow.Link84
open Finset Canopy Hinge Graph Sum Filter
open scoped Classical
variable {W : Type*} {S : Finset W} {G : W → W → Prop} {x y a : W}

def extra (G : W → W → Prop) (x y : W) : W ⊕ ℕ → W ⊕ ℕ → Prop
  := Sum.elim (fun i => Sum.elim (G i) (fun n => n=0 ∧ (i=x ∨ i=y)))
    (fun m => Sum.elim (fun i => m=0 ∧ (i=x ∨ i=y))
      (fun n => (m=0 ∧ n=1) ∨ (n=0 ∧ m=1)))

lemma extra_sym (sym : ∀ x y, G x y → G y x) (x y : W) :
    ∀ i j, extra G x y i j → extra G x y j i := by
  rintro (i|i) (j|j) h
  · exact sym _ _ h
  · exact h
  · exact h
  exact Or.symm h

lemma extra_loop (loop : ∀ x, ¬ G x x) (x y : W) :
    ∀ i, ¬ extra G x y i i := by
  rintro (i|i)
  · exact loop _
  simp [extra]
  omega

variable [DecidableEq W]

theorem nonedge [DecidableRel G] (deg : AtMostTwo G S) (size : 5 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G x y := by
  obtain ⟨x,hx,low⟩ := deg _ Subset.rfl (card_pos.mp (by omega))
  by_contra! all
  have sub : S.erase x ⊆ S.filter (G x) := by
    intro y h
    obtain ⟨e,m⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨m,all x hx y m e.symm⟩
  have := card_le_card sub
  rw [card_erase_of_mem hx] at this
  omega

lemma add_deg [DecidableRel G] (loop : ∀ x, ¬ G x x) (before : DegeneracyTwo G S)
    (few : (S.filter (G x)).card ≤ 2) : DegeneracyTwo G (insert x S) := by
  obtain ⟨d,U,sub,u,hi⟩ := before
  refine ⟨?_,U,sub.trans (subset_insert ..),u,hi⟩
  intro T st ne
  by_cases hx : x ∈ T
  · refine ⟨x,hx,(card_le_card ?_).trans few⟩
    intro i h
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_insert.mp (st m)).resolve_left (fun t => loop _ (t ▸ e)),e⟩
  exact d T (fun i h => (mem_insert.mp (st h)).resolve_left (fun e => hx (e ▸ h))) ne

lemma add_conn (sym : ∀ i j, G i j → G j i) (con : Connected G S) (hy : y ∈ S)
    (e : G x y) : Connected G (insert x S) := by
  refine ⟨insert_nonempty ..,?_⟩
  intro T sub ne
  by_contra! no
  have step (i) (hi : i ∈ T) (j) (hj : j ∈ insert x S) (ij : G i j) : j ∈ T :=
    of_not_not fun n => no j hj n i hi (sym _ _ ij)
  have n : (T ∩ S).Nonempty := by
    obtain ⟨i,hi⟩ := ne
    rcases mem_insert.mp (sub.1 hi) with rfl|h
    · exact ⟨y,mem_inter.mpr ⟨step _ hi _ (mem_insert_of_mem hy) e,hy⟩⟩
    exact ⟨i,mem_inter.mpr ⟨hi,h⟩⟩
  have all : S ⊆ T := by
    by_contra h
    obtain ⟨i,hi,miss,j,hj,ij⟩ := con.2 (T ∩ S)
      ⟨inter_subset_right,fun f => h (f.trans inter_subset_left)⟩ n
    exact miss (mem_inter.mpr ⟨step j (mem_inter.mp hj).1 i (mem_insert_of_mem hi)
      (sym _ _ ij),hi⟩)
  exact sub.2 (insert_subset (step y (all hy) x (mem_insert_self ..) (sym _ _ e)) all)

lemma at_apex (sym : ∀ i j, G i j → G j i) (ap : Apex G S a) : Connected G S := by
  refine ⟨⟨_,ap.1⟩,?_⟩
  intro T sub n
  by_cases h : a ∈ T
  · obtain ⟨x,hx,no⟩ := not_subset.mp sub.2
    exact ⟨_,hx,no,_,h,sym _ _ (ap.2 _ hx (fun e => no (e ▸ h)))⟩
  obtain ⟨x,hx⟩ := n
  exact ⟨_,ap.1,h,_,hx,ap.2 _ (sub.1 hx) (fun e => h (e.symm ▸ hx))⟩

end Rainbow.Link84
