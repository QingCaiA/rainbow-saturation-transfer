import Rainbow.GridCosts
/-! A symmetric comparison of two selected small edges. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable [Fintype C] {r : V → C} {a : ℕ}
variable {E : Finset (V × V)} {F : Frame c S T B b A a s} {d : ℕ} {e f : V × V}

lemma union_cost {I : Type*} (U : Finset I) (p q' : I → Prop) :
    count U (fun f => p f ∨ q' f) ≤ count U p + count U q' := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro f hf
  obtain ⟨a',b'⟩ := mem_sel.mp hf
  exact mem_union.mpr (b'.imp (fun h => mem_sel.mpr ⟨a',h⟩) (fun h => mem_sel.mpr ⟨a',h⟩))

def Clash (c : V → V → C) (r : V → C) (E : Finset (V × V)) (b A : ℕ) (e f : V × V) :=
  c e.2 f.1 ≠ r f.1 ∨ r f.1 = r e.1 ∨ c e.2 f.2 = r f.1 ∨
  c f.2 f.1 = c e.2 e.1 ∨ f.2 = e.2 ∨
  (Grid.Thin E b A f.2 ∧ f.2 ≠ e.2 ∧ c e.2 f.2 = c e.2 e.1) ∨
  (¬ Grid.Thin E b A e.2 ∧ e.2 ≠ f.2 ∧ c e.2 f.2 = c f.2 f.1)

namespace Grid
variable (G : Grid F W r E d)
include G

lemma cost (he : e ∈ E) : count E (Clash c r E b A e) ≤ 10000*a*d := by
  have last : count E (fun f => ¬ Thin E b A e.2 ∧ e.2 ≠ f.2 ∧ c e.2 f.2 = c f.2 f.1) ≤
      20000000*a*s + 76*A := by
    by_cases h : Thin E b A e.2
    · simp [count,sel,h]
    · exact (smaller fun _ _ k => k.2).trans (G.thick_cost he h)
  have p := G.deviation he
  have u := G.red_again (r e.1)
  have v := G.spine_red e.2
  have w := G.repeat_color (c e.2 e.1)
  have z := G.columns (G.right he)
  have t := G.thin_cost he
  unfold Clash
  apply le_trans ((union_cost _ _ _).trans (Nat.add_le_add p
    ((union_cost _ _ _).trans (Nat.add_le_add u
      ((union_cost _ _ _).trans (Nat.add_le_add v
        ((union_cost _ _ _).trans (Nat.add_le_add w
          ((union_cost _ _ _).trans (Nat.add_le_add z
            ((union_cost _ _ _).trans (Nat.add_le_add t last))))))))))))
  linarith only [F.budget,F.ab,Nat.mul_le_mul_left a G.wide,
    Nat.mul_le_mul_left a F.sp,Nat.zero_le (a*s)]

lemma disjoint_sides (he : e ∈ E) (hf : f ∈ E) : e.2 ≠ f.1 := by
  intro h
  have a' := G.light he (r f.1)
  rw [h] at a'
  have g := G.big _ (G.good f hf).1
  unfold Star at g
  omega

omit G in
lemma free_tip (F : Frame c S T B b A a s)
    (ef : ¬ Clash c r E b A e f) (fe : ¬ Clash c r E b A f e) :
    c e.2 e.1 ≠ c e.2 f.2 ∧ c e.2 f.1 = r f.1 ∧ c e.2 f.2 ≠ r f.1 ∧
    c f.2 f.1 ≠ c e.2 e.1 ∧ r f.1 ≠ r e.1 := by
  simp only [Clash,not_or,not_not] at ef fe
  refine ⟨?_,ef.1,ef.2.2.1,ef.2.2.2.1,ef.2.1⟩
  intro eq
  by_cases h : Thin E b A f.2
  · exact ef.2.2.2.2.2.1 ⟨h,ef.2.2.2.2.1,eq.symm⟩
  exact fe.2.2.2.2.2.2 ⟨h,ef.2.2.2.2.1,(F.H.sym _ _).trans eq.symm⟩

lemma compare_edges (he : e ∈ E) (hf : f ∈ E) :
    Clash c r E b A e f ∨ Clash c r E b A f e := by
  by_contra! bad
  obtain ⟨ne,vr,sp,dc,rr⟩ := free_tip F bad.1 bad.2
  obtain ⟨nf,wr,sq,_,_⟩ := free_tip F bad.2 bad.1
  rw [F.H.sym f.2 e.2] at nf sq
  have gn := G.color he
  have hn := G.color hf
  have ge := G.red he
  have gr := G.red hf
  have u := F.I e.2 (F.sub (G.right he)) f.2 (F.sub (G.right hf))
    e.1 (F.sub (G.left he)) f.1 (F.sub (G.left hf))
    (G.apart he).symm (G.disjoint_sides hf he) (G.disjoint_sides he hf) (G.apart hf).symm
    (by rw [wr]; intro l; exact ge (l ▸ gn)) ne (by rw [wr]; exact sq.symm)
    (by rw [vr]; intro l; exact gr (l.symm ▸ hn)) (by rw [vr]; exact sp.symm) nf
  rw [vr,wr] at u
  rcases u with h|h|h|h
  · exact gr (h ▸ gn)
  · exact dc h.symm
  · exact rr h.symm
  · exact ge (h.symm ▸ hn)

/-- Count both orientations of a pair of selected incidences. -/
theorem impossible : False := by
  let R := Clash c r E b A
  have h (e : V × V) (he : e ∈ E) : E.card ≤ count E (R e) + count E (fun f => R f e) :=
    split_count _ _ fun _ hf => G.compare_edges he hf
  have u := below E _ h
  rw [sum_add_distrib,← swap_count E E R] at u
  have p : 0 < a*d := Nat.mul_pos F.pos (lt_of_lt_of_le
    (Nat.mul_pos (by decide) F.sp) G.wide)
  have ep : 0 < E.card := lt_of_lt_of_le (by linarith only [p] : 0 < 1000000*a*d) G.size
  have up : E.card ≤ 2*(10000*a*d) := by
    apply Nat.le_of_mul_le_mul_left _ ep
    have g : (∑ i ∈ E, count E (R i)) ≤ E.card*(10000*a*d) :=
      times E _ fun i hi => G.cost hi
    linarith only [g,u]
  linarith only [G.size,up,p]
end Grid

theorem delete_step (F : Frame c S T B b A a s) :
    ∃ v ∈ T, (nbr c T B v).card ≤ 20000000000*s := by
  by_contra! high
  obtain ⟨_,_,_,_,G⟩ := select_grid F high
  exact G.impossible

end Rainbow.Book
