import Rainbow.PaintRows
import Rainbow.Criteria
import Rainbow.LinearLower
import Rainbow.Simultaneous

/-! Pull the ordered clique construction back along a rainbow copy. -/
namespace Rainbow.Graph
open Finset Filter Book

variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {X T L : Finset W}

theorem OrderedSplit.split (p : OrderedSplit X G) : Split X G := by
  obtain ⟨U,sub,l,r,step⟩ := p
  refine ⟨U,sub,l,r,?_⟩
  intro x hx a ha b hb d hd
  obtain ⟨z,hz,_,lim⟩ := step {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)
  rw [mem_singleton.mp hz] at lim
  exact lim a (mem_union_right _ ha) b (mem_union_right _ hb) d (mem_union_right _ hd)

private def Thin (G : W → W → Prop) (L : Finset W) : Prop :=
  ∀ T ⊆ L, T.Nonempty → ∃ x ∈ T, ∀ a ∈ T, ∀ b ∈ T, G x a → G x b → a = b

private lemma acyclic (sym : ∀ x y, G x y → G y x) (h : Thin G L) : ¬ HasCycle G L := by
  rintro ⟨l,f,p⟩
  obtain ⟨x,hx,one⟩ := h _ p.sub
    ⟨f 0,mem_image_of_mem _ (mem_range.mpr (by have := p.1; omega))⟩
  obtain ⟨a,b,d,ea,eb⟩ := p.two hx
  obtain ⟨ha,_,ga⟩ := p.arc ea
  obtain ⟨_,hb,gb⟩ := p.arc eb
  exact d (one a ha b hb (sym _ _ ga) gb)

variable {k b n : ℕ}

theorem ordered_of_copy {p s : Fin k → Fin k} {q : Fin b → Fin k}
    {f : Fin k → Fin b → Fin k} (cols : ∀ x y, f x y = p x ∨ f x y = s x)
    (sym : ∀ x y, G x y → G y x)
    (cp : Copy (paint p (fun y : Fin b => y) q f) X G) : OrderedSplit X G := by
  classical
  obtain ⟨g,_,rain⟩ := cp
  let d x y := paint p (fun y : Fin b => y) q f (g x) (g y)
  have clash {x a z : W} (hx : x ∈ X) (ha : a ∈ X) (hz : z ∈ X)
      (xa : G x a) (xz : G x z) (eq : d x a = d x z) : a = z := by
    rcases rain x hx a ha xa x hx z hz xz eq with h|h
    · exact h.2
    exact h.2.trans h.1
  let U := X.filter (fun x => ∃ i, g x = Sum.inl i)
  have sub : U ⊆ X := filter_subset _ _
  let rank := fun x => Sum.elim (fun i : Fin k => i.val) (fun j : Fin b => j.val) (g x)
  have left (x : W) (hx : x ∈ U) : ∃ i, g x = Sum.inl i := (mem_filter.mp hx).2
  have right (x : W) (hx : x ∈ X \ U) : ∃ j, g x = Sum.inr j := by
    obtain ⟨h,nl⟩ := mem_sdiff.mp hx
    cases e : g x with
    | inl i => exact (nl (mem_filter.mpr ⟨h,i,e⟩)).elim
    | inr j => exact ⟨j,rfl⟩
  have first (T : Finset W) (st : T ⊆ U) (ne : T.Nonempty) :
      ∃ x ∈ T, ∃ i, (∀ y ∈ T, d x y = p i) ∧
        ∀ y ∈ T ∪ (X \ U), d x y = p i ∨ d x y = s i := by
    obtain ⟨x,hx,small⟩ := exists_min_image T rank ne
    obtain ⟨i,ei⟩ := left x (st hx)
    have same (y : W) (hy : y ∈ T) : d x y = p i := by
      obtain ⟨j,ej⟩ := left y (st hy)
      have le : i ≤ j := by
        have h := small y hy
        simp [rank,ei,ej] at h
        exact h
      simp [d,paint,ei,ej,min_eq_left le]
    refine ⟨x,hx,i,same,fun y hy => ?_⟩
    rcases mem_union.mp hy with h|h
    · exact Or.inl (same y h)
    obtain ⟨j,ej⟩ := right y h
    simpa [d,paint,ei,ej] using cols i j
  have one (T : Finset W) (st : T ⊆ U) (x : W) (hx : x ∈ T) (i : Fin k)
      (same : ∀ y ∈ T, d x y = p i) :
      ∀ a ∈ T, ∀ z ∈ T, G x a → G x z → a = z :=
    fun a ha z hz xa xz => clash (sub (st hx)) (sub (st ha)) (sub (st hz)) xa xz
      ((same a ha).trans (same z hz).symm)
  refine ⟨U,sub,acyclic sym ?_,acyclic sym ?_,?_⟩
  · intro T st ne
    obtain ⟨x,hx,i,same,_⟩ := first T st ne
    exact ⟨x,hx,one T st x hx i same⟩
  · intro T st ne
    obtain ⟨x,hx,small⟩ := exists_min_image T rank ne
    obtain ⟨i,ei⟩ := right x (st hx)
    have same (y : W) (hy : y ∈ T) : d x y = q i := by
      obtain ⟨j,ej⟩ := right y (st hy)
      have le : i ≤ j := by
        have h := small y hy
        simp [rank,ei,ej] at h
        exact h
      simp [d,paint,ei,ej,min_eq_left le]
    have m : T ⊆ X := st.trans sdiff_subset
    exact ⟨x,hx,fun a ha z hz xa xz => clash (m hx) (m ha) (m hz) xa xz
      ((same a ha).trans (same z hz).symm)⟩
  · intro T st ne
    obtain ⟨x,hx,i,same,two⟩ := first T st ne
    refine ⟨x,hx,one T st x hx i same,?_⟩
    intro a ha y hy z hz xa xy xz
    have m : T ∪ (X \ U) ⊆ X := union_subset (st.trans sub) sdiff_subset
    have eq : d x a = d x y ∨ d x a = d x z ∨ d x y = d x z := by
      rcases two a ha with h|h <;> rcases two y hy with j|j <;>
        rcases two z hz with u|u <;> simp [h,j,u]
    exact eq.imp (clash (sub (st hx)) (m ha) (m hy) xa xy)
      (Or.imp (clash (sub (st hx)) (m ha) (m hz) xa xz)
        (clash (sub (st hx)) (m hy) (m hz) xy xz))

/-- One colouring simultaneously restricts all rainbow subgraphs. -/
theorem simultaneous_ordered (hk : 1 ≤ k) (hn : 2*k ≤ n+1) (hn' : 2 ≤ n)
    (w : Fin k → ℕ) (sum : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (U : Type*) [DecidableEq U] (Y : Finset U) (H : U → U → Prop),
      (∀ x y, H x y → H y x) → Copy c Y H → OrderedSplit Y H := by
  let b := n-k
  have eb : k+b = n := by unfold b; omega
  obtain ⟨p,s,q,f,two,eq⟩ := Unequal.construct (b := b) hk (by omega) (by omega) w
    (by rw [eb]; exact sum)
  let e : Fin n ≃ Fin k ⊕ Fin b := Fintype.equivOfCardEq (by simp [eb])
  let c := paint p (fun y : Fin b => y) q f
  refine ⟨fun x y => c (e x) (e y),⟨fun x y => paint_sym _ _ _ _ _ _,
    fun i => (Unequal.transport e c i).trans (eq i)⟩,?_⟩
  rintro Z _ Y H sym ⟨g,inj,rain⟩
  exact ordered_of_copy (q := q) two sym ⟨e ∘ g,fun _ hx _ hy h =>
    inj hx hy (e.injective h),rain⟩

theorem ordered_upper (sym : ∀ x y, G x y → G y x) (bad : ¬ OrderedSplit X G)
    (hk : 1 ≤ k) : Universal X G k (max 2 (2*k-1)) := by
  intro n hn w sum
  obtain ⟨c,⟨sc,m⟩,prop⟩ := simultaneous_ordered hk (by omega : 2*k ≤ n+1) (by omega) w sum
  exact ⟨c,sc,m,fun cp => bad (prop W X G sym cp)⟩

theorem ordered_threshold (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (bad : ¬ OrderedSplit X G) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal X G k n} N ∧ k ≤ D*N ∧ N ≤ 2*k-1 := by
  classical
  obtain ⟨D,pos,lower⟩ := linear_lower X G loop
  refine ⟨D,pos,?_⟩
  filter_upwards [lower,eventually_ge_atTop 2] with k lo hk
  have top := ordered_upper sym bad (show 1 ≤ k by omega)
  have ex : ∃ n, Universal X G k n := ⟨_,top⟩
  have up := Nat.find_min' ex top
  exact ⟨Nat.find ex,Nat.isLeast_find ex,lo _ (Nat.find_spec ex),by omega⟩
end Rainbow.Graph
