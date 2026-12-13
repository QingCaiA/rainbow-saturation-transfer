import Rainbow.Converse84

/-! A saturated witness can miss only seven vertices, at arbitrarily large orders. -/
namespace Rainbow.Link84
open Finset Canopy Hinge Graph Gluing
open scoped Classical

def books := cut (cone (stars 0 0)) 0 1

private lemma first : Grown books 0 {0,4} :=
  .start 4 (by decide) (by simp [books,cut,cone])

private lemma attach {T : Finset ℕ} {y : ℕ} (p : Grown books 0 T) (h : 4 ∈ T)
    (ne : y ∉ T) (lo : 9 ≤ y) :
    Grown books 0 (insert y T) := by
  apply Grown.add 4 y p h (by decide) ne
  intro x hx
  have d : x ≠ y := fun e => ne (e ▸ hx)
  simp only [books,cut,cone,stars]
  split_ifs <;> omega

private lemma block (s : ℕ) :
    ∃ T ⊆ range (11+s), T.card = 4+s ∧ 4 ∈ T ∧ Grown books 0 T := by
  induction s with
  | zero =>
    have p := attach (y := 9) first (by simp) (by simp) le_rfl
    have q := attach (y := 10) p (by simp) (by simp) (by decide)
    exact ⟨_,by decide,by decide,by decide,q⟩
  | succ s ih =>
    obtain ⟨T,sub,n,h,p⟩ := ih
    have ne : 11+s ∉ T := fun e => Nat.lt_irrefl _ (mem_range.mp (sub e))
    refine ⟨insert (11+s) T,?_,?_,mem_insert_of_mem h,attach p h ne (by omega)⟩
    · rw [← Nat.add_assoc,range_add_one]
      exact insert_subset_insert _ sub
    rw [card_insert_of_not_mem ne,n]
    omega

theorem seven (s : ℕ) :
    let S := range (12+s)
    Failure S books ∧ ∃ T ⊆ S, T.card = 5+s ∧ T.card+7 = S.card ∧
      twiceEdges books T + 6 = 4*T.card ∧ Middle T books ∧ Loss S books T books := by
  dsimp only
  have f : Failure (range (12+s)) books := by
    rw [show 12+s = 11+0+0+(s+1) by omega]
    exact three_books 0 0 (s+1)
  obtain ⟨T,sub,n,_,p⟩ := block (s+1)
  rw [show 11+(s+1) = 12+s by omega] at sub
  have sy : ∀ x y, books x y → books y x := cut_sym (simple (stars 0 0)).1 0 1
  have lo (x) : ¬ books x x := fun h => h.1.1 rfl
  have cnt := (Cone.tree_count sy lo ((rooted sy lo).mp p).1).2
  obtain ⟨o,d⟩ := f.2.2.2.2 T sub (by omega) books (fun _ _ _ _ e => e) cnt.ge
  exact ⟨f,T,sub,by omega,by rw [card_range];omega,cnt,
    (o.resolve_left (fun h => by omega)).2,d⟩

end Rainbow.Link84
