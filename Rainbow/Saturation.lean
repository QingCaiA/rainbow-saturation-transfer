import Rainbow.Graph

/-! An ordered graph argument independent of the supply of colours. -/
namespace Rainbow.Cone
open Finset Graph
variable {W : Type*} [DecidableEq W] {X : Finset W} {G M : W → W → Prop}
  {r : W → ℕ}

/-- The centre is adjacent to every other vertex of the selected set. -/
def Centre (X : Finset W) (G : W → W → Prop) (u : W) : Prop :=
  u ∈ X ∧ ∀ v ∈ X, v ≠ u → G u v

/-- Each vertex can have at most one later neighbour of each kind.
Marked sets grow along the order. A vertex with two later neighbours
cannot itself be marked by any vertex. -/
structure Pattern (X : Finset W) (G : W → W → Prop) (r : W → ℕ)
    (M : W → W → Prop) : Prop where
  nested : ∀ a b z, r a ≤ r b → M a z → M b z
  split : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r x ≤ r y → r x ≤ r z →
    G x y → G x z → y ≠ z →
      (∀ w, ¬ M w x) ∧ ((M x y ∧ ¬ M x z) ∨ (M x z ∧ ¬ M x y))

variable [DecidableRel G]

private lemma row (p : Pattern X G r M) {S : Finset W} (sub : S ⊆ X)
    (x : W) (hx : x ∈ X) (lo : ∀ y ∈ S, r x ≤ r y) :
    (S.filter (G x)).card ≤ 2 ∧
    (2 ≤ (S.filter (G x)).card → (∀ w, ¬ M w x) ∧
      ∃ u ∈ S, G x u ∧ M x u ∧ ∀ z ∈ S, G x z → M x z → z = u) := by
  let T := S.filter (G x)
  by_cases small : T.card < 2
  · exact ⟨small.le,fun h => (not_le_of_gt small h).elim⟩
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  have diff (a) (ha : a ∈ T) (b) (hb : b ∈ T) (d : a ≠ b) :=
    p.split x hx a (sub (mem_filter.mp ha).1) b (sub (mem_filter.mp hb).1)
      (lo a (mem_filter.mp ha).1) (lo b (mem_filter.mp hb).1)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 d
  obtain ⟨no,t⟩ := diff y hy z hz ne
  obtain ⟨u,hu,mu,v,hv,mv⟩ :
      ∃ u ∈ T, M x u ∧ ∃ v ∈ T, ¬ M x v := by
    rcases t with h|h
    · exact ⟨y,hy,h.1,z,hz,h.2⟩
    exact ⟨z,hz,h.1,y,hy,h.2⟩
  have uniq (a) (ha : a ∈ T) (ma : M x a) : a = u := by
    by_contra d
    exact (diff a ha u hu d).2.elim (fun h => h.2 mu) (fun h => h.2 ma)
  have two : T ⊆ {u,v} := by
    intro a ha
    by_cases ma : M x a
    · exact mem_insert.mpr (.inl (uniq a ha ma))
    have av : a = v := by
      by_contra d
      exact (diff a ha v hv d).2.elim (fun h => ma h.1) (fun h => mv h.1)
    simp [av]
  exact ⟨(card_le_card two).trans ((card_insert_le _ _).trans (by simp)),
    fun _ => ⟨no,u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,mu,
      fun a ha ga => uniq a (mem_filter.mpr ⟨ha,ga⟩)⟩⟩

private lemma pair_count (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (n : X.card = 2) :
    twiceEdges G X ≤ 2 ∧ (2 ≤ twiceEdges G X → ∀ u ∈ X, Centre X G u) := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp n
  rw [edge_insert sym loop (by simpa using ne : a ∉ ({b} : Finset W))]
  have s : twiceEdges G {b} = 0 := by unfold twiceEdges; simp only [card_filter,sum_singleton,loop,if_false]
  rw [s]
  by_cases e : G a b
  · refine ⟨by rw [card_filter,sum_singleton,if_pos e],fun _ u hu => ⟨hu,?_⟩⟩
    intro v hv d
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact (d rfl).elim
    · exact e
    · exact sym _ _ e
    · exact (d rfl).elim
  rw [card_filter,sum_singleton,if_neg e]; omega

/-- The induction remembers that no earlier row can mark a vertex
of the saturated suffix other than its centre. -/
private theorem suffix (p : Pattern X G r M)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (S : Finset W) (sub : S ⊆ X) (n : 3 ≤ S.card) :
    twiceEdges G S + 6 ≤ 4*S.card ∧
    (4*S.card ≤ twiceEdges G S + 6 → ∃ u, Centre S G u ∧
      ∀ a, (∀ y ∈ S, r a ≤ r y) → ∀ z ∈ S, M a z → z = u) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,lo⟩ := exists_min_image S r (card_pos.mp (by omega))
    let T := S.erase x
    have st : T ⊆ S := erase_subset _ _
    have nt : T.card+1 = S.card := card_erase_add_one hx
    have et : insert x T = S := insert_erase hx
    have low (y) (hy : y ∈ T) := lo y (st hy)
    have eq : twiceEdges G S = twiceEdges G T + 2*(T.filter (G x)).card := by
      rw [← edge_insert sym loop (show x ∉ T from not_mem_erase _ _),et]
    obtain ⟨bd,get⟩ := row p (st.trans sub) x (sub hx) low
    have prev : twiceEdges G T + 6 ≤ 4*T.card := by
      by_cases h : T.card = 2
      · have := (pair_count sym loop h).1
        omega
      exact (ih T (erase_ssubset hx) (st.trans sub) (by omega)).1
    refine ⟨by omega,fun full => ?_⟩
    have two : (T.filter (G x)).card = 2 := by omega
    obtain ⟨free,u,hu,xu,mu,one⟩ := get two.ge
    have suffix_centre : Centre T G u ∧ ∀ z ∈ T, M x z → z = u := by
      by_cases h : T.card = 2
      · have all := eq_of_subset_of_card_le (filter_subset (G x) T) (by omega)
        refine ⟨(pair_count sym loop h).2 (by omega) u hu,fun z hz => one z hz ?_⟩
        exact (mem_filter.mp (show z ∈ T.filter (G x) by rw [all];exact hz)).2
      obtain ⟨v,c,keep⟩ := (ih T (erase_ssubset hx) (st.trans sub) (by omega)).2 (by omega)
      rw [keep x low u hu mu]
      exact ⟨c,keep x low⟩
    refine ⟨u,⟨st hu,?_⟩,?_⟩
    · intro y hy diff
      by_cases e : y = x
      · subst y; exact sym _ _ xu
      exact suffix_centre.1.2 y (mem_erase.mpr ⟨e,hy⟩) diff
    intro a early z hz mark
    have ne : z ≠ x := fun e => free a (e ▸ mark)
    exact suffix_centre.2 z (mem_erase.mpr ⟨ne,hz⟩) (p.nested a x z (early x hx) mark)

theorem saturation (p : Pattern X G r M)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (S : Finset W) (sub : S ⊆ X) (n : 2 ≤ S.card) :
    twiceEdges G S + 6 ≤ 4*S.card ∧
    (4*S.card ≤ twiceEdges G S + 6 → ∃ u, Centre S G u) := by
  rcases n.eq_or_lt with eq|lt
  · obtain ⟨bd,cc⟩ := pair_count sym loop eq.symm
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨by omega,fun h => ⟨u,cc (by omega) u hu⟩⟩
  obtain ⟨bd,c⟩ := suffix p sym loop S sub lt
  exact ⟨bd,fun h => (c h).imp fun _ u => u.1⟩

end Rainbow.Cone
