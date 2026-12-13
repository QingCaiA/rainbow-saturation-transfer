import Rainbow.SpineDegree
/-! Large stars restrict the colours seen by external vertices. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

variable {r : V → C} {a : ℕ}

def Star (c : V → V → C) (T : Finset V) (a : ℕ) (v : V) (i : C) :=
  10*a < (nbr c T {i} v).card

noncomputable def Bright (c : V → V → C) (T : Finset V) (a : ℕ) :=
  sel T fun v => ∃ i, Star c T a v i

lemma bright_size (sym : ∀ x y, c x y = c y x) (P : Cover c S q) (sub : T ⊆ S)
    (a : ℕ) : T.card ≤ (Bright c T a).card + (2+(2*q+1)*(10*a)) := by
  have h : T \ Bright c T a ⊆ T := sdiff_subset
  have e := few_light sym P (h.trans sub) (s := 10*a) (by
    intro x hx i
    apply le_trans (card_le_card (filter_subset_filter _ h))
    exact le_of_not_gt (fun u => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨h hx,i,u⟩)))
  have := card_le_card_sdiff_add_card (s := T) (t := Bright c T a)
  omega

lemma cap_many (H : Caps c S B b A) (sub : T ⊆ S) (sub' : W ⊆ S) (i : C)
    (h : ∀ v ∈ W, m ≤ (nbr c T {i} v).card) : W.card*m ≤ 2*A :=
  (below W _ h).trans ((total_rows sub sub' _).trans (H.all i))

lemma star_fiber (H : Caps c S B b A) (sub : T ⊆ S) (sub' : W ⊆ S)
    (large : ∀ v ∈ W, Star c T a v (r v)) (pa : 0 < a) (ha : A ≤ a*s) (i : C) :
    count W (fun v => r v = i) ≤ s := by
  let U := sel W fun v => r v = i
  have u : U ⊆ S := fun _ h => sub' (mem_sel.mp h).1
  have d := cap_many H sub u i (m := 2*a) (by
    intro v hv
    obtain ⟨hw,eq⟩ := mem_sel.mp hv
    rw [← eq]
    have h := large v hw
    unfold Star at h
    omega)
  change U.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ pa
  linarith only [d,ha]

noncomputable def lists (P : Cover c S q) (T : Finset V) (a : ℕ) (x : V) :=
  popular T (P.L x) a

lemma short_lists (P : Cover c S q) (sub : T ⊆ S) (hx : x ∈ S) (hT : T.card ≤ m*a)
    (pa : 0 < a) : (lists P T a x).card ≤ m*q := by
  have e := pop_bound T (P.L x) a (fun y hy => P.size x hx y (sub hy))
  unfold lists
  apply Nat.le_of_mul_le_mul_right _ pa
  linarith only [e,Nat.mul_le_mul_right q hT,Nat.zero_le (popular T (P.L x) a).card]

/-- Tips outside a column list can only be supported by a few star colours
on each spine. The column vertex may be outside T. -/
lemma unlisted (H : Caps c S B b A) (P : Cover c S q)
    (sub : T ⊆ S) (sw : W ⊆ S) (hx : x ∈ S)
    (large : ∀ v ∈ W, Star c T a v (r v))
    (pa : 0 < a) (ha : A ≤ a*s)
    (rare : ∀ v ∈ W, x ≠ v ∧ c x v ≠ r v ∧ c x v ∉ lists P T a x) :
    W.card*(6*a) ≤ T.card*(q*s) := by
  have step (v : V) (hv : v ∈ W) : 6*a ≤ count T (fun z => r v ∈ P.L x z) := by
    obtain ⟨vx,ne,no⟩ := rare v hv
    have few : count T (fun z => c x v ∈ P.L x z) ≤ a :=
      le_of_not_gt (mt mem_pop.mpr no)
    let U := nbr c T {r v} v
    have h : U ⊆ (sel T (fun z => c x v ∈ P.L x z) ∪
        sel T (fun z => r v ∈ P.L x z)) := by
      intro z hz
      obtain ⟨tz,vz,eq⟩ := mem_nbr.mp hz
      have e := (H.sym z v).trans (mem_singleton.mp eq)
      have g := P.hit x hx z (sub tz) v (sw hv) vx vz.symm
      rw [e] at g
      exact (mem_union.mpr
        ((g.resolve_left ne).imp (fun u => mem_sel.mpr ⟨tz,u⟩) (fun u => mem_sel.mpr ⟨tz,u⟩)))
    have h' : U.card ≤ count T (fun z => c x v ∈ P.L x z) +
        count T (fun z => r v ∈ P.L x z) + 1 :=
      (card_le_card h).trans ((card_union_le _ _).trans (Nat.le_succ _))
    have big : 10*a < U.card := large v hv
    omega
  apply le_trans (below W _ step)
  rw [swap_count W T (fun v z => r v ∈ P.L x z)]
  apply times
  intro z hz
  apply le_trans _ (Nat.mul_le_mul_right s (P.size x hx z (sub hz)))
  apply by_label W (P.L x z) _ r _ (fun _ _ u => u)
  intro i _
  exact (smaller (fun _ _ u => u.2)).trans (star_fiber H sub sw large pa ha i)

end Rainbow.Book
