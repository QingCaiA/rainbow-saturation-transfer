import Rainbow.Blocks

/-! Remove all fixed constants from the three asymptotic tests. -/
namespace Rainbow.Hinge
open Canopy Gluing Filter SmallTrees
variable {W : Type*} {S : Finset W} {G : W → W → Prop} {f g : ℕ → ℝ}

def Order (S : Finset W) (G : W → W → Prop) (f : ℕ → ℝ) :=
  ∃ L U : ℕ, 0 < L ∧ 0 < U ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧
      f k ≤ (L:ℝ)*N ∧ (N:ℝ) ≤ (U:ℝ)*f k

private lemma incompatible (h : ∀ M : ℕ, ∀ᶠ k : ℕ in atTop, (M:ℝ)*f k < g k)
    (l : Order S G f) (r : Order S G g) : False := by
  obtain ⟨_,U,_,_,lo⟩ := l
  obtain ⟨L,_,_,_,hi⟩ := r
  obtain ⟨k,⟨N,hn,_,a⟩,⟨M,hm,b,_⟩,c⟩ := (lo.and (hi.and (h (L*U)))).exists
  have eq := hn.unique hm
  subst M
  rw [Nat.cast_mul,mul_assoc] at c
  exact not_le_of_gt c (b.trans (mul_le_mul_of_nonneg_left a (by positivity)))

private lemma lin (h : LinearOrderGrowth S G) : Order S G Nat.cast := by
  obtain ⟨C,pos,p⟩ := h
  refine ⟨C,C,pos,pos,?_⟩
  filter_upwards [p] with k hk
  obtain ⟨N,m,l,u⟩ := hk
  exact ⟨N,m,by exact_mod_cast l,by exact_mod_cast u⟩

private lemma mid (h : Middle S G) : Order S G cubeScale := by
  obtain ⟨C,pos,p⟩ := h
  refine ⟨C,49153,pos,by decide,?_⟩
  filter_upwards [p] with k hk
  obtain ⟨N,m,l,u⟩ := hk
  have a := (div_lt_iff₀ (by exact_mod_cast pos : (0:ℝ) < C)).mp l
  exact ⟨N,m,by rw [mul_comm];exact a.le,by simpa using u⟩

private lemma fifth (h : FiveFourths S G) : Order S G rate := by
  obtain ⟨C,pos,p⟩ := h
  refine ⟨C,multiplier+1,pos,by omega,?_⟩
  filter_upwards [p] with k hk
  obtain ⟨N,m,l,u⟩ := hk
  exact ⟨N,m,l.le,u⟩

def Laws (G : W → W → Prop) (S : Finset W) :=
  (Order S G Nat.cast ↔ ¬ ∃ a, Apex G S a) ∧
  (Order S G rate ↔ ∃ a, Apex G S a ∧ ¬ Bottleneck G S a) ∧
  (Order S G cubeScale ↔ ∃ a, Apex G S a ∧ Bottleneck G S a)

theorem laws (sym : ∀ x y, G x y → G y x) (D : Decision G S) : Laws G S := by
  classical
  have lm : Order S G Nat.cast → Order S G rate → False :=
    incompatible (fun M => (scales M).mono (fun _ h => h.1))
  have mu : Order S G rate → Order S G cubeScale → False :=
    incompatible (fun M => (scales M).mono (fun _ h => h.2))
  have lu : Order S G Nat.cast → Order S G cubeScale → False := by
    apply incompatible
    intro M
    filter_upwards [scales M,scales 1] with k m t
    exact m.1.trans (by simpa using t.2)
  have both (a) (ap : Apex G S a) : (Bottleneck G S a → Order S G cubeScale) ∧
      (¬ Bottleneck G S a → Order S G rate) := by
    obtain ⟨u,m,_⟩ := D.2.1 a ap
    exact ⟨fun h => mid (u.mpr h),fun h => fifth (m.mpr
      (of_not_not fun n => h (bottleneck sym n)))⟩
  have linear (no : ¬ ∃ a, Apex G S a) := lin (D.1.mpr no)
  refine ⟨⟨?_,linear⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro o ⟨a,ap⟩
    by_cases h : Bottleneck G S a
    · exact lu o ((both _ ap).1 h)
    exact lm o ((both _ ap).2 h)
  · intro o
    obtain ⟨a,ap⟩ := of_not_not (fun no => lm (linear no) o)
    exact ⟨a,ap,fun h => mu o ((both _ ap).1 h)⟩
  · rintro ⟨a,ap,n⟩
    exact (both _ ap).2 n
  · intro o
    obtain ⟨a,ap⟩ := of_not_not (fun no => lu (linear no) o)
    exact ⟨a,ap,of_not_not fun n => mu ((both _ ap).2 n) o⟩
  rintro ⟨a,ap,h⟩
  exact (both _ ap).1 h

variable [DecidableEq W]

theorem two_tree_laws (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (size : 5 ≤ S.card) : Laws G S :=
  laws sym (two_trees sym loop tree size)

theorem maximum_laws [DecidableRel G] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : AtMostTwo G S) (size : 5 ≤ S.card)
    (sat : 4*S.card ≤ Graph.twiceEdges G S + 6) : Laws G S :=
  laws sym (maximum_edges sym loop deg size sat)

end Rainbow.Hinge
