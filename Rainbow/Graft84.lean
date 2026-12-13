import Rainbow.Large84

/-! The same seven new vertices work for every tree cone on at least
four vertices. Vertex 0 on the right is the missing spoke. -/
namespace Rainbow.Link84
open Finset Graph Canopy Hinge Sum
open scoped Classical
variable {W : Type*} [DecidableEq W] {S : Finset W} {G : W → W → Prop}
  {a b u v : W}

theorem wedge [DecidableRel G] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (h : Grown G a S) (big : 4 ≤ S.card) :
    ∃ b u v, [b,u,v].Nodup ∧ BaseVertex S a b ∧ BaseVertex S a u ∧
      BaseVertex S a v ∧ G b u ∧ G b v := by
  let U := S.erase a
  have eq : insert a U = S := insert_erase h.apex.1
  have size : U.card + 1 = S.card := card_erase_add_one h.apex.1
  have bd := (Cone.tree_count sym loop ((rooted sym loop).mp h).1).2
  have t := edge_insert sym loop (show a ∉ U from not_mem_erase _ _)
  rw [eq] at t
  have upper := card_filter_le U (G a)
  obtain ⟨b,hb,n⟩ : ∃ b ∈ U, 1 < (U.filter (G b)).card := by
    by_contra! no
    have s : twiceEdges G U ≤ ∑ _x ∈ U, (1 : ℕ) := sum_le_sum no
    simp only [sum_const,smul_eq_mul,mul_one] at s
    omega
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp n
  obtain ⟨mu,bu⟩ := mem_filter.mp hu
  obtain ⟨mv,bv⟩ := mem_filter.mp hv
  have base (x) (hx : x ∈ U) : BaseVertex S a x :=
    ⟨(mem_erase.mp hx).2,(mem_erase.mp hx).1.symm⟩
  have nu : b ≠ u := fun e => loop u (e ▸ bu)
  have nv : b ≠ v := fun e => loop v (e ▸ bv)
  exact ⟨b,u,v,by simp [nu,nv,ne],base b hb,base u mu,base v mv,bu,bv⟩

noncomputable def sites (S : Finset W) (n : ℕ) : Finset (W ⊕ ℕ) :=
  S.image inl ∪ (range n).image inr

noncomputable def pred7 (i : ℕ) : ℕ :=
  if i=1 ∨ i=4 then 0 else if i ≤ 3 then 1 else 4

def graft (G : W → W → Prop) (a b : W) : W ⊕ ℕ → W ⊕ ℕ → Prop
  := Sum.elim (fun x => Sum.elim (G x) (fun j => x=a ∨ (x=b ∧ j=0)))
    (fun i => Sum.elim (fun x => x=a ∨ (x=b ∧ i=0))
      (fun j => (i < j ∧ pred7 j = i) ∨ (j < i ∧ pred7 i = j)))

def plusSeven (G : W → W → Prop) (a b : W) :=
  cut (graft G a b) (inl a) (inr 0)

omit [DecidableEq W] in
lemma graft_sym (sym : ∀ x y, G x y → G y x) (a b : W) :
    ∀ x y, graft G a b x y → graft G a b y x := by
  rintro (x|i) (y|j) e
  · exact sym x y e
  · exact e
  · exact e
  exact Or.symm e

omit [DecidableEq W] in
lemma graft_loop (loop : ∀ x, ¬ G x x) (a b : W) :
    ∀ x, ¬ graft G a b x x := by
  rintro (x|i)
  · exact loop x
  simp [graft]

lemma site_card (S : Finset W) (n) : (sites S n).card = S.card + n := by
  have d : Disjoint (S.image (inl : W → W ⊕ ℕ)) ((range n).image inr) := by
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp
  rw [sites,card_union_of_disjoint d,card_image_of_injective _ inl_injective,
    card_image_of_injective _ inr_injective,card_range]

theorem grow_seven (h : Grown G a S) (hb : BaseVertex S a b) (n : ℕ) :
    Grown (graft G a b) (inl a) (sites S n) := by
  induction n with
  | zero =>
    simp only [sites,range_zero,image_empty,union_empty]
    exact rename_grown h inl (fun _ _ _ _ e => inl.inj e) (fun _ _ _ _ => Iff.rfl)
  | succ n ih =>
    have eq : sites S (n+1) = insert (inr n) (sites S n) := by
      simp only [sites,range_add_one,image_insert,union_insert]
    have fresh : (inr n : W ⊕ ℕ) ∉ sites S n := by simp [sites]
    rw [eq]
    by_cases z : n = 0
    · subst n
      refine .add (inl b) _ ih (by simp [sites,hb.1]) (fun e => hb.2 (inl.inj e)) fresh ?_
      rintro (x|i) hx
      · simp [graft]
      simp [sites] at hx
    have lt : pred7 n < n := by unfold pred7; split_ifs <;> omega
    refine .add (inr (pred7 n)) _ ih (by simp [sites,lt]) (by simp) fresh ?_
    rintro (x|i) hx
    · simp [graft,z]
    have u : i < n := by simpa [sites] using hx
    simp [graft,u,not_lt_of_ge u.le,eq_comm]

end Rainbow.Link84
