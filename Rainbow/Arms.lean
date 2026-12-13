import Rainbow.Plan
import Rainbow.Depth

/-! Two free ends on a cone over a four-vertex path. -/
namespace Rainbow.Hinge
open Finset Book Canopy Gluing
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq C] {c : V → V → C} {a i j b z : V} {d : ℕ}

/-- The end spokes can each take further pages with budget d. -/
def Frame (c : V → V → C) (d : ℕ) : Prop :=
  ∃ a b i j e, Hub c d a ∧ Rich c d a b ∧ Rich c d a e ∧
    [c a e,c j e,c a b,c i b,c a i,c a j,c i j].Nodup

def Arm (c : V → V → C) (d : ℕ) (a i : V) (F : Finset C) : Prop :=
  ∃ b, Rich c d a b ∧ c a b ≠ c i b ∧ c a b ∉ F ∧ c i b ∉ F

/-- For a page i on az we may reserve the single colour zi. -/
def Flexible (c : V → V → C) (d : ℕ) (a i : V) (p : C) : Prop :=
  ∀ F : Finset C, F.card ≤ 6 → p ∉ F → Arm c d a i F

/-- All failures on a fixed incidence cost at most 42 spine colours. -/
theorem incidence (sc : ∀ x y, c x y = c y x) (d : ℕ) (a i : V) :
    ∃ J : Finset C, J.card ≤ 42 ∧
      ∀ z, Rich c d a z → Page c a z i →
        ¬ Flexible c d a i (c z i) → c a z ∈ J := by
  classical
  by_cases h : ∃ F : Finset C, F.card ≤ 6 ∧ ¬ Arm c d a i F
  · obtain ⟨F,hF,blocked⟩ := h
    have pick (p : C) : ∃ L : Finset C, L.card ≤ 6 ∧
        (¬ Flexible c d a i p → p ∉ L ∧ ¬ Arm c d a i L) := by
      by_cases good : Flexible c d a i p
      · exact ⟨∅,by simp,fun no => (no good).elim⟩
      unfold Flexible at good
      push_neg at good
      obtain ⟨L,sz,avoid,no⟩ := good
      exact ⟨L,sz,fun _ => ⟨avoid,no⟩⟩
    choose L hL using pick
    refine ⟨F ∪ F.biUnion L,?_,?_⟩
    · have bound := card_biUnion_le_card_mul F L 6 (fun p _ => (hL p).1)
      exact (card_union_le ..).trans (by omega)
    intro z rich pg bad
    have hit (U : Finset C) (fail : ¬ Arm c d a i U) (avoid : c z i ∉ U) :
        c a z ∈ U := by
      by_contra miss
      apply fail
      refine ⟨z,rich,?_,miss,?_⟩
      · rw [sc i z]
        exact pg.right.symm
      rwa [sc i z]
    by_cases e : c z i ∈ F
    · obtain ⟨av,fail⟩ := (hL _).2 bad
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,e,hit _ fail av⟩)
    exact mem_union_left _ (hit F blocked e)
  refine ⟨∅,by simp,fun z _ _ no => ?_⟩
  exact (no (fun L hl _ => of_not_not fun fail => h ⟨L,hl,fail⟩)).elim

theorem incident (sc : ∀ x y, c x y = c y x) (d : ℕ) (a i : V) :
    ∃ J : Finset C, J.card ≤ 42+d ∧
      ∀ z, Rich c d a z → Page c a z i →
        ¬ (Hub c d a ∧ Flexible c d a i (c z i)) → c a z ∈ J := by
  by_cases hub : Hub c d a
  · obtain ⟨J,sz,h⟩ := incidence sc d a i
    exact ⟨J,by omega,fun z r g no => h z r g (fun f => no ⟨hub,f⟩)⟩
  unfold Hub at hub
  push_neg at hub
  obtain ⟨J,sz,h⟩ := hub
  exact ⟨J,by omega,fun z r _ _ => of_not_not fun ne => h z ne r⟩

private lemma finish (hub : Hub c d a) (h : [c a i,c a j,c i j].Nodup)
    (r : Rich c d a b) (dif : c a b ≠ c i b)
    (u : c a b ∉ ({c a i,c a j,c i j} : Finset C))
    (v : c i b ∉ ({c a i,c a j,c i j} : Finset C))
    (arm : Arm c d a j {c a b,c i b,c a i,c a j,c i j}) : Frame c d := by
  obtain ⟨e,s,t,l,m⟩ := arm
  refine ⟨a,b,i,j,e,hub,r,s,?_⟩
  simp at h u v l m ⊢
  exact ⟨⟨t,l⟩,m,⟨dif,u⟩,v,h⟩

theorem join_arms (hub : Hub c d a) (p : Page c a z i) (q : Page c a z j)
    (dis : Disjoint (inks c a z i) (inks c a z j))
    (f : Flexible c d a i (c z i)) (g : Flexible c d a j (c z j))
    (avoid : c i j ∉ inks c a z i) (avoid' : c i j ∉ inks c a z j) : Frame c d := by
  have dis' : c a i ≠ c a j ∧ c a i ≠ c z j ∧ c z i ≠ c a j ∧ c z i ≠ c z j := by
    simpa [inks,Finset.disjoint_left,and_assoc] using dis
  simp [inks] at avoid avoid'
  obtain ⟨u,v,w,t⟩ := dis'
  obtain ⟨b,r,dif,l,m⟩ := f {c a i,c a j,c i j,c z j}
    (by apply le_trans (card_insert_le ..);apply Nat.add_le_add_right;apply le_trans (card_insert_le ..)
        apply Nat.add_le_add_right;exact (card_insert_le ..).trans (by simp))
    (by simp [p.diff.symm,w,Ne.symm avoid.2,t])
  simp at l m
  refine finish (a := a) (i := i) (j := j) hub
    (by simp [u,Ne.symm avoid.1,Ne.symm avoid'.1]) r dif
    (by simp [l.1,l.2.1,l.2.2.1]) (by simp [m.1,m.2.1,m.2.2.1]) (g _ ?_ ?_)
  · have t' (x y z v w : C) :
        ({x,y,z,v,w} : Finset C).card ≤ 6 := by
      have := card_insert_le x ({y,z,v,w} : Finset C)
      have := card_insert_le y ({z,v,w} : Finset C)
      have := card_insert_le z ({v,w} : Finset C)
      have := card_insert_le v ({w} : Finset C)
      rw [card_singleton] at this
      omega
    exact t' ..
  simp [Ne.symm l.2.2.2,Ne.symm m.2.2.2,v.symm,q.diff.symm,Ne.symm avoid'.2]

private lemma deep_rich (h : Deep c (d+6) a 1 b) : Rich c d a b := by
  intro F size
  obtain ⟨v,hv,bv,diff,u,w⟩ := h.2 (insert (c a b) F) ((card_insert_le ..).trans (by omega))
  simp at u w
  exact ⟨v,⟨hv,bv,diff,u.1,w.1⟩,u.2,w.2⟩

private lemma deep_arm (h : Deep c (d+6) a 2 i) (F : Finset C) (hf : F.card ≤ 6) :
    Arm c d a i F := by
  obtain ⟨b,hb,_,dif,l,r⟩ := h.2 F (by omega)
  exact ⟨b,deep_rich hb,dif,l,r⟩

theorem deep_frame [Fintype C] (h : Deep c (d+6) a (d+6+1) i) : Frame c d := by
  classical
  have cut (m : ℕ) (le : 3 ≤ m) (x : Deep c (d+6) a m i) : Deep c (d+6) a 3 i := by
    induction m,le using Nat.le_induction with
    | base => exact x
    | succ m _ ih => exact ih (descend x)
  have t := cut _ (by omega) h
  obtain ⟨j,hj,_,dif,l,m⟩ := t.2 {c a i} (by simp)
  simp at l m
  obtain ⟨b,r,di,u,v⟩ := deep_arm (descend t) {c a i,c a j,c i j}
    ((card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) _))
  have hub : Hub c d a := by
    intro F sz
    obtain ⟨w,hw,_,_,l',_⟩ := (descend t).2 F (by omega)
    exact ⟨w,l',deep_rich hw⟩
  refine finish (a := a) (i := i) (j := j) hub (by simp [dif,Ne.symm l,Ne.symm m])
    r di u v (deep_arm hj _ ?_)
  have := card_insert_le (c a b) ({c i b,c a i,c a j,c i j} : Finset C)
  have := card_insert_le (c i b) ({c a i,c a j,c i j} : Finset C)
  have := card_insert_le (c a i) ({c a j,c i j} : Finset C)
  have := card_insert_le (c a j) ({c i j} : Finset C)
  rw [card_singleton] at this
  omega

end Rainbow.Hinge
