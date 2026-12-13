import Rainbow.Transfer84

/-! Transport the small tree result to an arbitrary selected set. -/
namespace Rainbow.Link84
open Finset Filter Canopy Hinge Graph Gluing
variable {W V : Type*} [DecidableEq W] {S T : Finset W} {G H : W → W → Prop} {a z : W}

theorem rename_grown [DecidableEq V] {R : V → V → Prop}
    (h : Grown G a S) (f : W → V) (one : Set.InjOn f ↑S)
    (eq : ∀ x ∈ S, ∀ y ∈ S, R (f x) (f y) ↔ G x y) : Grown R (f a) (S.image f) := by
  induction h with
  | start b ne ab =>
    rw [image_insert,image_singleton]
    exact .start _ (fun e => ne (one (by simp) (by simp) e))
      ((eq _ (by simp) _ (by simp)).mpr ab)
  | @add X b u old hb ne fresh join ih =>
    have up (x) (hx : x ∈ X) : x ∈ insert u X := mem_insert_of_mem hx
    have p := ih (fun _ h _ h' => one (up _ h) (up _ h'))
      (fun _ h _ h' => eq _ (up _ h) _ (up _ h'))
    rw [image_insert]
    have hu := mem_insert_self u X
    refine .add (f b) (f u) p (mem_image_of_mem _ hb)
      (fun e => ne (one (up _ old.apex.1) (up _ hb) e)) ?_ ?_
    · rintro e
      obtain ⟨x,hx,t⟩ := mem_image.mp e
      exact fresh (one (up _ hx) hu t ▸ hx)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [eq _ (up _ hx) _ hu,join _ hx]
    exact ⟨fun h => h.imp (congrArg f) (congrArg f),
      fun h => h.imp (one (up _ hx) (up _ old.apex.1)) (one (up _ hx) (up _ hb))⟩

theorem small (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬ H x x)
    (grown : Grown H a T) (lo : 3 ≤ T.card) (hi : T.card ≤ 4) : High T H := by
  classical
  let f (x : W) : ↥T := if h : x ∈ T then ⟨x,h⟩ else ⟨a,grown.apex.1⟩
  let R (x y : ↥T) := H x y
  have val (x) (hx : x ∈ T) : (f x).val = x := by simp [f,hx]
  have one : Set.InjOn f ↑T := fun x hx y hy e =>
    (val x hx).symm.trans ((congrArg Subtype.val e).trans (val y hy))
  have rel (x) (hx : x ∈ T) (y) (hy : y ∈ T) : R (f x) (f y) ↔ H x y := by
    simp only [R,val x hx,val y hy]
  have h := rename_grown grown f one rel
  have all : T.image f = univ := eq_univ_iff_forall.mpr fun x =>
    mem_image.mpr ⟨x,x.property,Subtype.ext (val _ x.property)⟩
  rw [all] at h
  have rs : ∀ x y, R x y → R y x := fun x y => hs _ _
  have rl : ∀ x, ¬ R x x := fun x => hl _
  have n : Fintype.card ↥T = T.card := Fintype.card_coe _
  have good : High univ R := by
    rcases Hinge.classification rs rl ((rooted rs rl).mp h).1 with h'|h'|h'
    · omega
    · exact h'.2.2
    omega
  have iff (k : ℕ) : {N | Graph.Universal T H k N} = {N | Graph.Universal univ R k N} := by
    ext N
    constructor
    · intro p m hm w hw
      obtain ⟨c,sc,g,no⟩ := p m hm w hw
      refine ⟨c,sc,g,?_⟩
      rintro ⟨u,i,j⟩
      apply no
      refine ⟨u ∘ f,fun _ hx _ hy e => one hx hy (i (mem_univ _) (mem_univ _) e),?_⟩
      intro x hx y hy xy v hv t ht vt e
      exact (j _ (mem_univ _) _ (mem_univ _) ((rel _ hx _ hy).mpr xy)
        _ (mem_univ _) _ (mem_univ _) ((rel _ hv _ ht).mpr vt) e).imp
        (fun h' => ⟨one hx hv h'.1,one hy ht h'.2⟩) (fun h' => ⟨one hx ht h'.1,one hy hv h'.2⟩)
    intro p m hm w hw
    obtain ⟨c,sc,g,no⟩ := p m hm w hw
    refine ⟨c,sc,g,?_⟩
    rintro ⟨u,i,j⟩
    apply no
    refine ⟨fun x => u x.val,fun x _ y _ e => Subtype.ext (i x.property y.property e),?_⟩
    intro x _ y _ xy v _ t _ vt e
    exact (j _ x.property _ y.property xy _ v.property _ t.property vt e).imp
      (fun h' => ⟨Subtype.ext h'.1,Subtype.ext h'.2⟩) (fun h' => ⟨Subtype.ext h'.1,Subtype.ext h'.2⟩)
  unfold High
  simp_rw [iff]
  exact good

end Rainbow.Link84
