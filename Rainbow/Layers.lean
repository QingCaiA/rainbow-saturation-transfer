import Rainbow.Payment
import Rainbow.Quota

/-! A description preserved by relabelling and by adjoining a monochromatic
star. The same description works at every larger order. -/
open Finset
namespace Rainbow.Canopy
open Cuts Realization
set_option linter.unusedSectionVars false
variable {V W C : Type*} {c : V → V → C} {S : Finset V}

structure Layers (c : V → V → C) (S : Finset V) where
  level : V → ℕ
  primary : V → C
  mark : ℕ → C
  right : V → Prop
  ink : V → C
  outer : ∀ x ∈ S, ∀ y ∈ S, level x < level y → c x y = primary x
  inner : ∀ x ∈ S, ∀ y ∈ S, level x = level y →
    (right x → right y → c x y = mark (level x)) ∧
    (¬ right x → right y → c x y = primary x ∨ c x y = ink y) ∧
    (¬ right x → ¬ right y → c x y = primary x ∨ c x y = primary y)

abbrev Layered (c : V → V → C) (S : Finset V) := Nonempty (Layers c S)

lemma map_layers {f : W → W → C} {T : Finset W}
    (s : Layered c S) (p : W → V) (maps : ∀ x ∈ T, p x ∈ S)
    (_inj : Set.InjOn p ↑T) (eq : ∀ x ∈ T, ∀ y ∈ T, f x y = c (p x) (p y)) :
    Layered f T := by
  obtain ⟨l⟩ := s
  refine ⟨l.level ∘ p,l.primary ∘ p,l.mark,l.right ∘ p,l.ink ∘ p,?_,?_⟩
  · intro x hx y hy h
    rw [eq _ hx _ hy]
    exact l.outer _ (maps _ hx) _ (maps _ hy) h
  intro x hx y hy h
  rw [eq _ hx _ hy]
  exact l.inner _ (maps _ hx) _ (maps _ hy) h

lemma grow_layers [DecidableEq V] {f : V → V → C} {x : V} {i : C}
    (s : Layered c (S.erase x)) (_sc : ∀ u v, f u v = f v u)
    (inside : ∀ y ∈ S.erase x, ∀ z ∈ S.erase x, f y z = c y z)
    (star : ∀ y ∈ S, f x y = i) : Layered f S := by
  obtain ⟨l⟩ := s
  let r (y : V) := if y = x then 0 else l.level y + 1
  let m (n : ℕ) (a : C) (b : ℕ → C) := Nat.casesOn (motive := fun _ => C) n a b
  refine ⟨r,Function.update l.primary x i,(fun n => m n i l.mark),l.right,l.ink,?_,?_⟩
  · intro y hy z hz h
    by_cases e : y = x
    · subst y;rw [Function.update_self];exact star _ hz
    by_cases g : z = x
    · simp [g,r] at h
    rw [inside _ (mem_erase.mpr ⟨e,hy⟩) _ (mem_erase.mpr ⟨g,hz⟩),Function.update_of_ne e]
    exact l.outer _ (mem_erase.mpr ⟨e,hy⟩) _ (mem_erase.mpr ⟨g,hz⟩) (by simpa [r,e,g] using h)
  intro y hy z hz h
  by_cases e : y = x
  · subst y
    have e' : z = x := by by_contra g; simp [r,g] at h
    subst z
    simp [star _ hy,m,r]
  by_cases g : z = x
  · simp [r,e,g] at h
  rw [inside _ (mem_erase.mpr ⟨e,hy⟩) _ (mem_erase.mpr ⟨g,hz⟩)]
  simpa [r,e,g,m] using l.inner _ (mem_erase.mpr ⟨e,hy⟩) _ (mem_erase.mpr ⟨g,hz⟩)
    (by simpa [r,e,g] using h)

variable {k n t : ℕ} {X : Type*} [DecidableEq V] {w : Money k}

def Done {V : Type*} [DecidableEq V] (S : Finset V) (w : Money k) :=
  ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
    (∀ j, mass c S {j} = 2*w j) ∧ Layered c S

private theorem rename_layers [Fintype X] [DecidableEq X] (pos : 0 < Fintype.card X)
    (card : S.card = Fintype.card X) (ok : Done (V := X) univ w) : Done S w := by
  let e : ↥S ≃ X := Fintype.equivOfCardEq (by simpa)
  obtain ⟨c,sc,h,sh⟩ := ok
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp pos
  let p (x : V) := if hx : x ∈ S then e ⟨x,hx⟩ else a
  have read (x : V) (hx : x ∈ S) : p x = e ⟨x,hx⟩ := by simp [p,hx]
  have inj : Set.InjOn p ↑S := by
    intro x hx y hy eq
    rw [read x hx,read y hy] at eq
    exact congrArg Subtype.val (e.injective eq)
  let f (x y : V) := c (p x) (p y)
  refine ⟨f,fun _ _ => sc _ _,?_,map_layers sh p (fun _ _ => mem_univ _) inj
    (fun _ _ _ _ => rfl)⟩
  intro j
  rw [← h j,Book.mass_eq]
  have eq : mass f S {j} = ∑ x ∈ S, ∑ y ∈ S, Book.hits j f x y := by
    simp only [mass,pairs,card_filter,sum_product,mem_singleton,Book.hits]
  rw [eq,← Finset.sum_attach,← Fintype.sum_equiv e
    (fun x => ∑ y, Book.hits j c (e x) y) (fun x => ∑ y, Book.hits j c x y) (fun _ => rfl)]
  apply sum_congr rfl
  intro x _
  rw [← Finset.sum_attach]
  apply Fintype.sum_equiv e
  intro y
  simp only [Book.hits,f,read _ x.property,read _ y.property,ne_eq,e.injective.eq_iff,
    Subtype.val_inj]

private lemma grow_order {x : V} (hx : x ∈ S) (sn : (S.erase x).card = n)
    {i : Fin k} (hi : n ≤ w i) (old : Done (S.erase x) (spend w i n)) : Done S w := by
  obtain ⟨c,sc,counts,sh⟩ := old
  let T := S.erase x
  let d := fun _ _ : V => i
  let g := glue T c d i
  have xy (z : V) : g x z = i := by simp [g,T,glue,d]
  have inside {y z : V} (hy : y ∈ T) (hz : z ∈ T) : g y z = c y z := by simp [g,glue,hy,hz]
  have sym : ∀ u v, g u v = g v u := glue_sym sc (fun _ _ => rfl) T i
  refine ⟨g,sym,?_,grow_layers sh sym (fun _ hy _ hz => inside hy hz) (fun y _ => xy y)⟩
  intro j
  have a := glue_mass (A := T) (B := {x}) (by simp [T]) c d i j
  have he : T ∪ {x} = S := by
    have h : T ∪ {x} = insert x T := by ext y; simp [or_comm]
    rw [h]; exact insert_erase hx
  have he' : mass d {x} {j} = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    rintro ⟨u,v⟩ h
    obtain ⟨a',b',ne,_⟩ := mem_pairs.mp h
    exact ne ((mem_singleton.mp a').trans (mem_singleton.mp b').symm)
  change mass (glue T c d i) S {j} = _
  rw [he,he',card_singleton,mul_one,show T.card = n from sn,counts] at a
  have := refund hi j
  omega

private theorem on_set [Fintype X] [DecidableEq X] (pos : 0 < Fintype.card X)
    (big : 2*k < Fintype.card X)
    (base : ∀ w : Money k, (∑ i,w i) = edges (Fintype.card X) → Done (V := X) univ w)
    (hn : Fintype.card X ≤ n) (sn : S.card = n) (ws : (∑ i,w i) = edges n) : Done S w := by
  induction n, hn using Nat.le_induction generalizing S w with
  | base => exact rename_layers pos sn (base w ws)
  | succ n hn ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have m : 2*k < n := by omega
    rw [stepEdges] at ws
    have z : k*n < ∑ i, w i := by nlinarith [twice n]
    obtain ⟨i,hi⟩ := afford z
    have e : (S.erase x).card = n := by have := card_erase_add_one hx; omega
    have l' : n ≤ w i := by omega
    exact grow_order hx e l' (ih e (by have := spent l'; omega))

/-- A construction at one sufficiently large order works for every larger order. -/
theorem any_larger {X : Type*} [Fintype X] [DecidableEq X] (hk : 1 ≤ k)
    (big : 2*k < Fintype.card X)
    (base : ∀ w : Money k, (∑ i,w i) = edges (Fintype.card X) → Done (V := X) univ w)
    (hn : Fintype.card X ≤ n) (w : Money k) (hw : (∑ i,w i) = n.choose 2) :
    Done (V := Fin n) univ w := by
  have pos := lt_trans (Nat.mul_pos (by decide : 0 < 2) hk) big
  exact on_set pos big base hn (by simp) hw



private lemma order_base (hk : 1 ≤ k) (ht : 16 ≤ t) (big : 64*k ≤ t^4)
    (w : Money k) (sum : (∑ j,w j) = edges (Fintype.card (Space (t^2) (t^3)))) :
    Done (V := Space (t^2) (t^3)) univ w := by
  obtain ⟨m,p,c,sc,shape,bills⟩ := base hk ht big w sum
  let tile (i) := Classical.choice (shape i)
  let M (n : ℕ) := if h : n < t^2 then m ⟨n,h⟩ else ⟨0,hk⟩
  refine ⟨mosaic p c,mosaic_sym p sc,bills,⟨fun x => x.1.val,p,M,
    (fun x => (tile x.1).right x.2),(fun x => (tile x.1).ink x.2),?_,?_⟩⟩
  · intro x _ y _ h
    exact if_pos (show x.1 < y.1 from h)
  rintro ⟨i,x⟩ _ ⟨j,y⟩ _ e
  obtain rfl : i = j := Fin.ext e
  simpa [M,mosaic] using And.intro ((tile i).rr x y)
    (And.intro ((tile i).lr x y) ((tile i).ll x y))

noncomputable def multiplier : ℕ := 3*1024^2

private lemma parameter (k : ℕ) (hk : 65536 ≤ k) :
    ∃ t : ℕ, 16 ≤ t ∧ 64*k ≤ t^4 ∧
      (Fintype.card (Space (t^2) (t^3)):ℝ) ≤ multiplier * rate k := by
  have ex : ∃ t : ℕ, 64*k ≤ t^4 :=
    ⟨64*k,by simpa using pow_le_pow_right₀ (by omega : 1 ≤ 64*k) (by decide : 1 ≤ 4)⟩
  let t := Nat.find ex
  have lo : 64*k ≤ t^4 := Nat.find_spec ex
  have ht : 16 ≤ t := by
    by_contra! h
    have up := Nat.pow_le_pow_left (show t ≤ 15 by omega) 4
    norm_num at up
    omega
  have hprev : (t-1)^4 < 64*k := lt_of_not_ge (Nat.find_min ex (show t-1 < t by omega))
  have up : t^4 ≤ 1024*k := by
    have := Nat.pow_le_pow_left (show t ≤ 2*(t-1) by omega) 4
    rw [mul_pow] at this
    omega
  refine ⟨t,ht,lo,?_⟩
  have a : 0 ≤ rate k := Real.rpow_nonneg (by positivity) _
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,fourth,space_size]
  exact_mod_cast show (t^2*(3*t^3))^4 ≤ multiplier^4*k^5 from calc
    _ = 3^4*(t^4)^5 := by ring
    _ ≤ 3^4*(1024*k)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ ≤ _ := by unfold multiplier; linarith only [Nat.zero_le (k^5)]

theorem construct (hk : 65536 ≤ k) (hn : multiplier * rate k ≤ n)
    (w : Money k) (hw : (∑ i,w i) = n.choose 2) : Done (V := Fin n) univ w := by
  obtain ⟨t,ht,big,up⟩ := parameter k hk
  have size : 2*k < Fintype.card (Space (t^2) (t^3)) := by
    rw [space_size]
    linarith only [Nat.mul_le_mul_right (t^4) ht,big,hk]
  exact any_larger (by omega) size (order_base (by omega) ht big)
    (Nat.cast_le.mp (up.trans hn)) w hw

end Rainbow.Canopy
