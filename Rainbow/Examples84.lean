import Rainbow.Witness84

/-! Two families obtained by removing the edge 01 from a cone.
The parent maps are used only on the indicated finite initial intervals. -/
namespace Rainbow.Link84
open Finset Canopy Hinge

/-- Centres 2,3,4 each receive two initial leaves. Further leaves are
assigned in three consecutive runs of lengths s, t and u. -/
noncomputable def stars (s t i : ℕ) :=
  if i ≤ 4 then 1
  else if i ≤ 6 ∨ (11 ≤ i ∧ i < 11+s) then 2
  else if i ≤ 8 ∨ (11+s ≤ i ∧ i < 11+s+t) then 3
  else 4

/-- Off 0 and 1 the initial paths are 8-4-2-5-9 and 10-6-3-7-11.
Further leaves join 4. -/
noncomputable def paths (i : ℕ) :=
  if i ≤ 3 then 1 else if i ≤ 7 then i/2 else if i ≤ 11 then i-4 else 4

theorem stars_witness (s t u : ℕ) :
    Grown (cone (stars s t)) 0 (range (11+s+t+u)) ∧
    Test (cut (cone (stars s t)) 0 1) (range (11+s+t+u)) 0 1 := by
  constructor
  · rw [show 11+s+t+u = (10+s+t+u)+1 by omega]
    apply grow (by omega)
    intro i hi _
    unfold stars
    split_ifs <;> omega
  left
  refine ⟨2,5,6,3,7,8,4,9,10,by decide,?_⟩
  simp [Pair,Spoke,cut,cone,stars]
  omega

theorem paths_witness (s : ℕ) :
    Grown (cone paths) 0 (range (12+s)) ∧
    Test (cut (cone paths) 0 1) (range (12+s)) 0 1 := by
  constructor
  · rw [show 12+s = (11+s)+1 by omega]
    apply grow (by omega)
    intro i hi _
    unfold paths
    split_ifs <;> omega
  right
  refine ⟨2,4,5,8,9,3,6,7,10,11,by decide,?_⟩
  simp [Long,Pair,Spoke,cut,cone,paths]
  omega

private lemma cut_symmetric (p : ℕ → ℕ) (x y : ℕ) (xy : cut (cone p) 0 1 x y) :
    cut (cone p) 0 1 y x := by
  exact ⟨(simple p).1 x y xy.1, fun h => xy.2 (h.elim
    (fun e => .inr ⟨e.2,e.1⟩) (fun e => .inl ⟨e.2,e.1⟩))⟩

private lemma internal {p : ℕ → ℕ} {T : Finset ℕ} {m x y z : ℕ}
    (cap : ∀ i, p i ≤ m) (_hx : BaseVertex T 0 x) (hy : BaseVertex T 0 y)
    (hz : BaseVertex T 0 z) (xy : cut (cone p) 0 1 x y)
    (xz : cut (cone p) 0 1 x z) (ne : y ≠ z) : x ≤ m := by
  have := cap y
  have := cap z
  simp only [BaseVertex,cut,cone] at hy hz xy xz
  omega

theorem stars_local (s t : ℕ) {T : Finset ℕ} (h : 1 ∉ T)
    (_g : Grown (cut (cone (stars s t)) 0 1) 0 T) :
    Bottleneck (cut (cone (stars s t)) 0 1) T 0 := by
  left
  rintro ⟨x,y,z,w,p⟩
  have cap (i) : stars s t i ≤ 4 := by unfold stars; split_ifs <;> omega
  have d := p.distinct
  simp at d
  have a := internal cap p.second p.first p.third (cut_symmetric _ _ _ p.e) p.f d.1.2.1
  have b := internal cap p.third p.second p.last (cut_symmetric _ _ _ p.f) p.g d.2.1.2
  have ny : y ≠ 1 := fun eq => h (eq ▸ p.second.1)
  have nz : z ≠ 1 := fun eq => h (eq ▸ p.third.1)
  have e := p.f
  simp only [cut,cone,stars,if_pos a,if_pos b] at e
  have := p.second.2
  have := p.third.2
  omega

/- If all base vertices of degree at least two are among b,i,j, and
each of i,j has at most one neighbour other than the other, any P4
avoiding ij would have both internal vertices equal to b. -/
private lemma common_edge {G : ℕ → ℕ → Prop} {T : Finset ℕ} {b i j : ℕ}
    (sym : ∀ x y, G x y → G y x)
    (high : ∀ x y z, BaseVertex T 0 x → BaseVertex T 0 y → BaseVertex T 0 z →
      G x y → G x z → y ≠ z → x = b ∨ x = i ∨ x = j)
    (li : Low G T 0 i j) (lj : Low G T 0 j i) : Bottleneck G T 0 := by
  apply bottleneck sym
  intro bad
  obtain ⟨x,y,z,w,p,e,f,g⟩ := bad i j li lj
  have forced (v u t) (hv : BaseVertex T 0 v) (hu : BaseVertex T 0 u)
      (ht : BaseVertex T 0 t) (vu : G v u) (vt : G v t) (ne : u ≠ t)
      (l : Miss i j u v) (r : Miss i j v t) : v = b := by
    rcases high _ _ _ hv hu ht vu vt ne with hit|rfl|rfl
    · exact hit
    · exact (ne (li hv u t hu ht vu vt (fun a => l (.inr ⟨rfl,a.symm⟩))
        (fun a => r (.inl ⟨rfl,a.symm⟩)))).elim
    exact (ne (lj hv u t hu ht vu vt (fun a => l (.inl ⟨a.symm,rfl⟩))
      (fun a => r (.inr ⟨a.symm,rfl⟩)))).elim
  have d := p.distinct
  simp at d
  exact d.2.1.1 ((forced y x z p.second p.first p.third (sym _ _ p.e) p.f d.1.2.1 e f).trans
    (forced z y w p.third p.second p.last (sym _ _ p.f) p.g d.2.1.2 f g).symm)

private def firstBlock (x : ℕ) : Prop := x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 8 ∨ x = 9 ∨ 12 ≤ x

private lemma short_side {T : Finset ℕ} (h : 1 ∉ T) (i j d : ℕ)
    (pairs : (i=2 ∧ j=5 ∧ d=4) ∨ (i=5 ∧ j=2 ∧ d=9) ∨
      (i=3 ∧ j=7 ∧ d=6) ∨ (i=7 ∧ j=3 ∧ d=11)) :
    Low (cut (cone paths) 0 1) T 0 i j := by
  have only (x) (hx : BaseVertex T 0 x) (e : cut (cone paths) 0 1 i x)
      (a : x ≠ j) : x = d := by
    have : x ≠ 1 := fun eq => h (eq ▸ hx.1)
    have nz := hx.2
    have ni : i ≠ 0 := by omega
    rcases e.1.2.resolve_left ni with zero|g|g
    · exact (nz zero.symm).elim
    · unfold paths at g
      split_ifs at g <;> omega
    unfold paths at g
    split_ifs at g <;> omega
  intro _ x y hx hy e f a b
  exact (only x hx e a).trans (only y hy f b).symm

theorem paths_local {T : Finset ℕ} (h : 1 ∉ T) (g : Grown (cut (cone paths) 0 1) 0 T) :
    Bottleneck (cut (cone paths) 0 1) T 0 := by
  have ne (x) (hx : x ∈ T) : x ≠ 1 := fun e => h (e ▸ hx)
  have edge (x) (hx : x ∈ T) (y) (hy : y ∈ T) (nx : 0 ≠ x) (ny : 0 ≠ y)
      (e : cut (cone paths) 0 1 x y) : firstBlock x = firstBlock y := by
    have := ne x hx
    have := ne y hy
    apply propext
    unfold firstBlock
    simp only [cut,cone,paths] at e
    split_ifs at e <;> omega
  obtain ⟨v,_,_,same⟩ := g.constant firstBlock edge
  have cap (i) : paths i ≤ 7 := by unfold paths; split_ifs <;> omega
  by_cases hv : firstBlock v
  · refine common_edge (b := 4) (i := 2) (j := 5) (cut_symmetric _) ?_
      (short_side h _ _ 4 (by simp)) (short_side h _ _ 9 (by simp))
    intro x y z hx hy hz e f d
    have := internal cap hx hy hz e f d
    have side : firstBlock x := (same x hx.1 hx.2).mpr hv
    unfold firstBlock at side
    omega
  refine common_edge (b := 6) (i := 3) (j := 7) (cut_symmetric _) ?_
    (short_side h _ _ 6 (by simp)) (short_side h _ _ 11 (by simp))
  intro x y z hx hy hz e f d
  have := internal cap hx hy hz e f d
  have side : ¬ firstBlock x := fun hm => hv ((same x hx.1 hx.2).mp hm)
  unfold firstBlock at side
  have := ne x hx.1
  have := hx.2
  omega

end Rainbow.Link84
