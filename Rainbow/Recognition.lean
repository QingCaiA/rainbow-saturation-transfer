import Rainbow.TwoEnds
import Rainbow.Families

/-! From labelled trees to the two-ended construction. -/
namespace Rainbow.Hinge
open Finset SmallTrees Canopy Gluing Filter
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {S X : Finset W} {G : W → W → Prop}
  {a b i j e : W} {E : Finset (W × W)} {R : Finset W}

private lemma fill (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Pattern a R X E)
    (sub : X ⊆ S) (old : ∀ x ∈ X, ∀ y ∈ X, G x y → draw E x y)
    (rest : ∀ x ∈ S, x ∉ X → ∃ b ∈ R, ∀ y ∈ S, G x y → y=a ∨ y=b) :
    ∃ D, Pattern a R S D ∧ Fits S G S D := by
  have step (T : Finset W) (st : T ⊆ S) (dis : Disjoint T X) :
      ∃ D, Pattern a R (T ∪ X) D ∧ ∀ x ∈ T ∪ X, ∀ y ∈ T ∪ X, G x y → draw D x y := by
    induction T using Finset.induction_on with
    | empty => rw [empty_union];exact ⟨E,p,old⟩
    | @insert u T fresh ih =>
      have su : T ⊆ S := (subset_insert ..).trans st
      have no : u ∉ X := disjoint_left.mp dis (mem_insert_self ..)
      obtain ⟨D,prev,cover⟩ := ih su (Disjoint.mono_left (subset_insert ..) dis)
      rw [insert_union]
      obtain ⟨b,mark,adj⟩ := rest _ (st (mem_insert_self ..)) no
      have new (x) (hx : x ∈ T ∪ X) (ux : G u x) :
          (x,u) ∈ insert (a,u) (insert (b,u) D) := by
        rcases adj x (union_subset su sub hx) ux with rfl|rfl <;> simp
      refine ⟨_, .page prev mark (by simp [fresh,no]),?_⟩
      intro x hx y hy e
      rcases mem_insert.mp hx with rfl|x' <;> rcases mem_insert.mp hy with rfl|y'
      · exact (loop _ e).elim
      · exact .inr (new _ y' e)
      · exact .inl (new _ x' (sym _ _ e))
      exact (cover x x' y y' e).imp (fun h => mem_insert_of_mem (mem_insert_of_mem h))
        (fun h => mem_insert_of_mem (mem_insert_of_mem h))
  obtain ⟨D,plan,h⟩ := step (S \ X) sdiff_subset sdiff_disjoint
  rw [sdiff_union_of_subset sub] at plan h
  exact ⟨D,plan,id,fun _ _ _ _ e => e,fun _ h => h,h⟩


theorem recognize (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (ap : Apex G S a) (h : Handle G S a) :
    ∃ R E, Pattern a R S E ∧ Fits S G S E := by
  obtain ⟨b,i,j,e,p,be,l,r,rest⟩ := h
  have nd := p.distinct
  have dist : [a,b,i,j,e].Nodup :=
    List.nodup_cons.mpr ⟨by simp [p.first.2,p.second.2,p.third.2,p.last.2],nd⟩
  simp at nd
  obtain ⟨⟨bi,bj,bne⟩,⟨ij,ie⟩,je⟩ := nd
  have bj' : ¬ G b j := fun t => bne (r p.third b e p.first p.last (sym _ _ t) p.g bi (Ne.symm ie))
  have ie' : ¬ G i e := fun t => bne (l p.second b e p.first p.last (sym _ _ p.e) t bj (Ne.symm je))
  refine ⟨_,fill sym loop (.seed b i j e dist) (insert_subset ap.1 (insert_subset p.first.1
    (insert_subset p.second.1 (insert_subset p.third.1 (singleton_subset_iff.mpr p.last.1))))) ?_ ?_⟩
  · intro x hx y hy edge
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;> first
      | exact (loop _ edge).elim
      | exact (be edge).elim
      | exact (be (sym _ _ edge)).elim
      | exact (bj' edge).elim
      | exact (bj' (sym _ _ edge)).elim
      | exact (ie' edge).elim
      | exact (ie' (sym _ _ edge)).elim
      | simp [draw]
  intro x hx no
  simp at no
  obtain ⟨v,hv,_,only⟩ := rest x ⟨hx,Ne.symm no.1⟩ no.2.1 no.2.2.1 no.2.2.2.1 no.2.2.2.2
  refine ⟨v,by simpa only [mem_insert,mem_singleton] using hv,fun y hy xy => ?_⟩
  exact or_iff_not_imp_left.mpr (fun ne => only y ⟨hy,Ne.symm ne⟩ xy)

theorem handle_order (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (size : 5 ≤ S.card) (ap : Apex G S a)
    (h : Handle G S a) : Middle S G := by
  obtain ⟨R,E,plan,fit⟩ := recognize sym loop ap h
  obtain ⟨L,pos,low⟩ := simultaneous (A := W) (B := W) (S.card + E.card)
  refine ⟨L,pos,?_⟩
  filter_upwards [low,eventually_ge_atTop 4096] with k hl hk
  obtain ⟨N,mn,up⟩ := Gem.tree_bound tree size hk
  refine ⟨N,mn,?_,up⟩
  have nn : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  apply (Nat.floor_lt (by positivity)).mp
  by_contra! t
  obtain ⟨w,hw,_,hit⟩ := hl
  obtain ⟨c,sc,m,free⟩ := mn.1 _ t w hw
  exact free (hit c ⟨sc,m⟩ a R S E plan le_rfl S G fit)

theorem bottleneck_order (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (size : 5 ≤ S.card) (ap : Apex G S a)
    (h : Bottleneck G S a) : Middle S G := by
  rcases reduce_shape sym loop ((rooted sym loop).mpr ⟨tree,ap⟩) h with r|r|r
  · exact short_order sym loop tree size ap (.inl r)
  · exact short_order sym loop tree size ap (.inr r)
  exact handle_order sym loop tree size ap r

end Rainbow.Hinge
