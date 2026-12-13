import Rainbow.Saturation
import Rainbow.Nested
import Rainbow.Ordered

/-! A single realization imposes the nested marks on every rainbow copy. -/
namespace Rainbow.Cone
open Finset Graph Book Nested Filter
variable {k b n : ℕ} {W : Type*} [DecidableEq W] {X : Finset W} {G : W → W → Prop}

private noncomputable def rank : Fin k ⊕ Fin b → ℕ :=
  Sum.elim Fin.val (fun j => k + j.val)

private def mark (d : Fin k → ℕ) (x y : Fin k ⊕ Fin b) : Prop :=
  Sum.elim (fun _ => False) (fun j => Sum.elim (fun i => j.val < d i) (fun _ => True) x) y

private lemma increasing {d : Fin k → ℕ} (mono : Monotone d) (a z y : Fin k ⊕ Fin b)
    (le : rank a ≤ rank z) (h : mark d a y) : mark d z y := by
  cases y with
  | inl j => exact h
  | inr j =>
    cases z with
    | inr v => trivial
    | inl v =>
      cases a with
      | inl i => exact lt_of_lt_of_le (show j.val < d i from h) (mono (show i ≤ v from le))
      | inr u => simp [rank] at le; omega

omit [DecidableEq W] in
theorem pattern_of_copy {d : Fin k → ℕ} {p s : Fin k → Fin k} {q : Fin b → Fin k}
    (mono : Monotone d)
    (cp : Graph.Copy (paint p (fun y : Fin b => y) q (stripe p s d)) X G) :
    ∃ r M, Pattern X G r M := by
  obtain ⟨f,_,rain⟩ := cp
  let c := paint p (fun y : Fin b => y) q (stripe p s d)
  refine ⟨rank ∘ f,fun x y => mark d (f x) (f y),⟨fun a z y => increasing mono _ _ _,?_⟩⟩
  intro x hx y hy z hz ly lz xy xz ne
  have diff : c (f x) (f y) ≠ c (f x) (f z) := by
    intro e
    rcases rain x hx y hy xy x hx z hz xz e with h|h
    · exact ne h.2
    exact ne (h.2.trans h.1)
  simp only [Function.comp_apply] at ly lz
  cases e : f x with
  | inr j =>
    have same (v : Fin k ⊕ Fin b) (le : rank (Sum.inr j : Fin k ⊕ Fin b) ≤ rank v) :
        c (.inr j) v = q j := by
      cases v with
      | inl i => simp [rank] at le; omega
      | inr u =>
        have h : j ≤ u := Nat.le_of_add_le_add_left le
        simp [c,paint,min_eq_left h]
    rw [e] at diff ly lz
    exact (diff ((same _ ly).trans (same _ lz).symm)).elim
  | inl i =>
    classical
    have read (v : Fin k ⊕ Fin b) (le : rank (Sum.inl i : Fin k ⊕ Fin b) ≤ rank v) :
        c (.inl i) v = if mark d (.inl i) v then s i else p i := by
      cases v with
      | inl j =>
        have h : i ≤ j := le
        simp [c,paint,min_eq_left h,mark]
      | inr u => simp [c,paint,mark,stripe]
    rw [e] at diff ly lz
    rw [read _ ly,read _ lz] at diff
    refine ⟨fun _ h => h,?_⟩
    by_cases h : mark d (.inl i) (f y) <;> by_cases l : mark d (.inl i) (f z) <;>
      simp [h,l] at diff ⊢

/-- The realization precedes the quantification over target graphs. -/
theorem simultaneous (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (w : Fin k → ℕ) (sum : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (A : Type*) [DecidableEq A] (S : Finset A) (H : A → A → Prop),
        Graph.Copy c S H → ∃ r M, Pattern S H r M := by
  let b := n-k
  have eb : k+b = n := by unfold b; omega
  obtain ⟨p,s,q,d,mono,eq⟩ := allocate (b := b) hk (by omega) w (by rw [eb]; exact sum)
  let e : Fin n ≃ Fin k ⊕ Fin b := Fintype.equivOfCardEq (by simp [eb])
  let c := paint p (fun y : Fin b => y) q (stripe p s d)
  refine ⟨fun x y => c (e x) (e y),⟨fun x y => paint_sym _ _ _ _ _ _,
    fun i => (Unequal.transport e c i).trans (eq i)⟩,?_⟩
  rintro Z _ Y H ⟨g,inj,rain⟩
  exact pattern_of_copy (p := p) (s := s) (q := q) mono
    ⟨e ∘ g,fun _ hx _ hy h => inj hx hy (e.injective h),rain⟩

def Linear (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal X G k n} N ∧ k ≤ D*N ∧ N ≤ 2*k

theorem exclude (bad : ¬ ∃ r M, Pattern X G r M) (hk : 1 ≤ k) :
    Graph.Universal X G k (2*k) := by
  intro n hn w sum
  obtain ⟨c,⟨sc,m⟩,prop⟩ := simultaneous hk hn w sum
  exact ⟨c,sc,m,fun cp => bad (prop W X G cp)⟩

theorem threshold (loop : ∀ x, ¬ G x x) (bad : ¬ ∃ r M, Pattern X G r M) :
    Linear X G := by
  classical
  obtain ⟨D,pos,low⟩ := linear_lower X G loop
  refine ⟨D,pos,?_⟩
  filter_upwards [low,eventually_ge_atTop 1] with k lo hk
  have up := exclude bad hk
  have ex : ∃ n, Graph.Universal X G k n := ⟨_,up⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,lo _ (Nat.find_spec ex),Nat.find_min' ex up⟩

theorem noncone [DecidableRel G] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) {S : Finset W} (sub : S ⊆ X) (size : 2 ≤ S.card)
    (dense : 4*S.card ≤ twiceEdges G S + 6) (no : ¬ ∃ u, Centre S G u) :
    Linear X G := by
  apply threshold loop
  rintro ⟨_,_,p⟩
  exact no ((saturation p sym loop S sub size).2 dense)

end Rainbow.Cone
