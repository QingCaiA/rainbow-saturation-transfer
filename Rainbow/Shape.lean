import Rainbow.Classification

/-! A structural reduction: an exceptional base tree is a star,
a star with one subdivided edge, or a four-vertex path with leaves
attached at its two ends only. -/
namespace Rainbow.Canopy
open SmallTrees Finset Filter
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {S : Finset W} {G : W → W → Prop} {a i j b d : W}

private lemma connected (p : Grown G a S) (P : W → Prop)
    (hi : BaseVertex S a i) (init : P i)
    (sym : ∀ x y, G x y → G y x)
    (step : ∀ x y, BaseVertex S a x → BaseVertex S a y → G x y → P x → P y)
    (z : W) (hz : BaseVertex S a z) : P z := by
  have eq (x) (hx : x ∈ S) (y) (hy : y ∈ S) (nx : a ≠ x) (ny : a ≠ y)
      (e : G x y) : P x = P y :=
    propext ⟨step x y ⟨hx,nx⟩ ⟨hy,ny⟩ e,step y x ⟨hy,ny⟩ ⟨hx,nx⟩ (sym _ _ e)⟩
  obtain ⟨_,_,_,h⟩ := p.constant P eq
  rw [h z hz.1 hz.2,← h i hi.1 hi.2]
  exact init

def StarBase (G : W → W → Prop) (S : Finset W) (a : W) :=
  ∃ b, BaseVertex S a b ∧ ∀ x y, BaseVertex S a x → BaseVertex S a y → G x y → x=b ∨ y=b

def TurnBase (G : W → W → Prop) (S : Finset W) (a : W) :=
  ∃ b i j, BaseVertex S a b ∧ BaseVertex S a i ∧ BaseVertex S a j ∧
    [a,b,i,j].Nodup ∧ G b i ∧ G i j ∧ ¬ G b j ∧
    ∀ x y, BaseVertex S a x → BaseVertex S a y → G x y →
      x=b ∨ y=b ∨ (x=i ∧ y=j) ∨ (x=j ∧ y=i)

def Handle (G : W → W → Prop) (S : Finset W) (a : W) :=
  ∃ b i j d, Four G S a b i j d ∧ ¬ G b d ∧ Low G S a i j ∧ Low G S a j i ∧
    ∀ x, BaseVertex S a x → x ≠ b → x ≠ i → x ≠ j → x ≠ d →
      ∃ y, (y=b ∨ y=d) ∧ G y x ∧ ∀ z, BaseVertex S a z → G x z → z=y

private lemma star (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (none : ¬ ∃ u v w t, Four G S a u v w t) :
    StarBase G S a := by
  induction p with
  | start b ne e =>
    refine ⟨b,⟨by simp,ne⟩,fun x _ hx _ _ => .inl ?_⟩
    exact mem_singleton.mp ((mem_insert.mp hx.1).resolve_left (Ne.symm hx.2))
  | @add S b u p hb ne fresh adj ih =>
    have nx (v) (hv : v ∈ S) : v ≠ u := fun e => fresh (e ▸ hv)
    have up {v} (hv : BaseVertex S a v) : BaseVertex (insert u S) a v :=
      ⟨mem_insert_of_mem hv.1,hv.2⟩
    obtain ⟨c,hc,all⟩ := ih (by
      rintro ⟨i,j,k,l,h⟩
      exact none ⟨i,j,k,l,up h.first,up h.second,up h.third,up h.last,h.distinct,h.e,h.f,h.g⟩)
    have hu : BaseVertex (insert u S) a u := ⟨mem_insert_self ..,nx _ p.apex.1⟩
    have bb : BaseVertex S a b := ⟨hb,ne⟩
    have bu := (adj b hb).mpr (.inr rfl)
    have near (v) (hv : BaseVertex S a v) : v=c ∨ G c v := by
      apply connected p (fun v => v=c ∨ G c v) hc (.inl rfl) sym _ v hv
      intro x y hx hy xy _
      rcases all x y hx hy xy with rfl|e
      · exact .inr xy
      exact .inl e
    have only (v) (hv : BaseVertex S a v) (nb : v ≠ b) (bc : b ≠ c) : v = c := by
      by_contra h
      have vc := sym _ _ ((near v hv).resolve_left h)
      have cb := (near b bb).resolve_left bc
      have nd : [v,c,b,u].Nodup := by
        simp [h,nb,nx _ hv.1,nx _ hc.1,nx _ hb,Ne.symm bc]
      exact none ⟨v,c,b,u,up hv,up hc,up bb,hu,nd,vc,cb,bu⟩
    refine ⟨b,up bb,fun x y hx hy xy => ?_⟩
    rcases mem_insert.mp hx.1 with rfl|sx <;> rcases mem_insert.mp hy.1 with rfl|sy
    · exact (loop _ xy).elim
    · exact .inr (((adj _ sy).mp (sym _ _ xy)).resolve_left (Ne.symm hy.2))
    · exact .inl (((adj _ sx).mp xy).resolve_left (Ne.symm hx.2))
    by_cases bc : b = c
    · rw [bc]
      exact all x y ⟨sx,hx.2⟩ ⟨sy,hy.2⟩ xy
    by_contra! h
    have e1 := only x ⟨sx,hx.2⟩ h.1 bc
    have e2 := only y ⟨sy,hy.2⟩ h.2 bc
    rw [e1,e2] at xy
    exact loop c xy

private lemma no_triangle (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (hi : BaseVertex S a i) (hj : BaseVertex S a j)
    (hb : BaseVertex S a b) (ij : G i j) (jb : G j b) (bi : G b i) : False := by
  induction p with
  | start x _ _ =>
    have eq (y) (hy : BaseVertex {a,x} a y) : y=x :=
      mem_singleton.mp ((mem_insert.mp hy.1).resolve_left (Ne.symm hy.2))
    rw [eq _ hi,eq _ hj] at ij
    exact loop x ij
  | @add S z u _ _ _ fresh adj ih =>
    have force (x) (hx : BaseVertex (insert u S) a x) (e : G x u) : x = z := by
      have sx := (mem_insert.mp hx.1).resolve_left (show x ≠ u from fun h => loop u (h ▸ e))
      exact ((adj _ sx).mp e).resolve_left (Ne.symm hx.2)
    rcases mem_insert.mp hi.1 with rfl|si
    · rw [force _ hj (sym _ _ ij),force _ hb bi] at jb
      exact loop z jb
    rcases mem_insert.mp hj.1 with rfl|sj
    · rw [force _ hi ij,force _ hb (sym _ _ jb)] at bi
      exact loop z bi
    rcases mem_insert.mp hb.1 with rfl|sb
    · rw [force _ hi (sym _ _ bi),force _ hj jb] at ij
      exact loop z ij
    exact ih ⟨si,hi.2⟩ ⟨sj,hj.2⟩ ⟨sb,hb.2⟩

private def Stop (G : W → W → Prop) (S : Finset W) (a i j : W) :=
  ∀ u v w t, Four G S a u v w t → ¬ (Miss i j u v ∧ Miss i j v w ∧ Miss i j w t)

private lemma flip (h : Stop G S a i j) : Stop G S a j i := by
  have e (u v) (g : Miss j i u v) : Miss i j u v := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact g (by simp)
  exact fun _ _ _ _ p t => h _ _ _ _ p ⟨e _ _ t.1,e _ _ t.2.1,e _ _ t.2.2⟩

private def Wing (G : W → W → Prop) (S : Finset W) (a i j b : W) :=
  BaseVertex S a b ∧ b ≠ j ∧ G i b

private lemma tip (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (hi : BaseVertex S a i) (_hj : BaseVertex S a j) (_ij : G i j)
    (l : Low G S a i j) (_r : Low G S a j i) (stop : Stop G S a i j)
    (side : Wing G S a i j b) {x : W} (hx : BaseVertex S a x)
    (bx : G b x) (xi : x ≠ i) (xj : x ≠ j) :
    ∀ z, BaseVertex S a z → G x z → z=b := by
  obtain ⟨hb,bj,ib⟩ := side
  have ib' : i ≠ b := fun e => loop b (e ▸ ib)
  have bx' : b ≠ x := fun e => loop x (e ▸ bx)
  intro z hz xz
  by_contra zb
  have zi : z ≠ i := by
    rintro rfl
    exact bx' (l hi b x hb hx ib (sym _ _ xz) bj xj)
  have xz' : x ≠ z := fun e => loop z (e ▸ xz)
  have nd : [i,b,x,z].Nodup := by simp [ib',Ne.symm xi,Ne.symm zi,bx',Ne.symm zb,xz']
  have p : Four G S a i b x z := ⟨hi,hb,hx,hz,nd,ib,bx,xz⟩
  apply stop _ _ _ _ p
  unfold Miss
  simp [ib',Ne.symm bj,Ne.symm xi,Ne.symm zi]


private def Outside (G : W → W → Prop) (S : Finset W) (a i j x : W) :=
  ∃ b, Wing G S a i j b ∧ (x=b ∨ G b x)

private lemma span (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (hi : BaseVertex S a i) (hj : BaseVertex S a j) (ij : G i j)
    (l : Low G S a i j) (r : Low G S a j i) (stop : Stop G S a i j)
    (x) (hx : BaseVertex S a x) (xi : x ≠ i) (xj : x ≠ j) :
    Outside G S a i j x ∨ Outside G S a j i x := by
  let P (v) := v=i ∨ v=j ∨ Outside G S a i j v ∨ Outside G S a j i v
  have step (u v) (hu : BaseVertex S a u) (hv : BaseVertex S a v) (uv : G u v)
      (z : P u) : P v := by
    by_cases vi : v = i
    · exact .inl vi
    by_cases vj : v = j
    · exact .inr (.inl vj)
    by_cases ui : u = i
    · subst u
      exact .inr (.inr (.inl ⟨v,⟨hv,vj,uv⟩,.inl rfl⟩))
    by_cases uj : u = j
    · subst u
      exact .inr (.inr (.inr ⟨v,⟨hv,vi,uv⟩,.inl rfl⟩))
    right; right
    rcases (z.resolve_left ui).resolve_left uj with ⟨b,hb,e|e⟩|⟨b,hb,e|e⟩
    · subst u; exact .inl ⟨b,hb,.inr uv⟩
    · exact .inl ⟨b,hb,.inl (tip sym loop hi hj ij l r stop hb hu e ui uj v hv uv)⟩
    · subst u; exact .inr ⟨b,hb,.inr uv⟩
    exact .inr ⟨b,hb,.inl (tip sym loop hj hi (sym _ _ ij) r l (flip stop) hb hu e uj ui v hv uv)⟩
  have h : P x := connected p P hi (.inl rfl) sym step _ hx
  exact (h.resolve_left xi).resolve_left xj

private lemma leaf_end (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (hi : BaseVertex S a i) (hj : BaseVertex S a j) (ij : G i j)
    (l : Low G S a i j) (r : Low G S a j i) (stop : Stop G S a i j)
    (empty : ¬ ∃ d, Wing G S a j i d) : StarBase G S a ∨ TurnBase G S a := by
  have only (x) (hx : BaseVertex S a x) (jx : G j x) : x=i :=
    of_not_not fun n => empty ⟨x,hx,n,jx⟩
  by_cases ex : ∃ b, Wing G S a i j b
  · obtain ⟨b,hb⟩ := ex
    have ib : i ≠ b := fun e => loop b (e ▸ hb.2.2)
    have ne : i ≠ j := fun e => loop j (e ▸ ij)
    have d : [a,b,i,j].Nodup := by
      simp [hb.1.2,hi.2,hj.2,Ne.symm ib,hb.2.1,ne]
    refine .inr ⟨b,i,j,hb.1,hi,hj,d,sym _ _ hb.2.2,ij,
      fun e => ib (only _ hb.1 (sym _ _ e)).symm,?_⟩
    intro x y hx hy xy
    by_cases xi : x=i
    · subst x
      by_cases yj : y=j
      · exact .inr (.inr (.inl ⟨rfl,yj⟩))
      exact .inr (.inl (l hi y b hy hb.1 xy hb.2.2 yj hb.2.1))
    by_cases xj : x=j
    · subst x
      exact .inr (.inr (.inr ⟨rfl,only _ hy xy⟩))
    rcases span sym loop p hi hj ij l r stop _ hx xi xj with ⟨v,hv,g⟩|⟨v,hv,_⟩
    · have vb := l hi v b hv.1 hb.1 hv.2.2 hb.2.2 hv.2.1 hb.2.1
      subst v
      exact g.imp_right fun e => .inl (tip sym loop hi hj ij l r stop hb hx e xi xj _ hy xy)
    exact (empty ⟨v,hv⟩).elim
  refine .inl ⟨i,hi,fun x y hx hy xy => ?_⟩
  by_cases xi : x=i
  · exact .inl xi
  by_cases xj : x=j
  · subst x;exact .inr (only _ hy xy)
  rcases span sym loop p hi hj ij l r stop _ hx xi xj with ⟨v,hv,_⟩|⟨v,hv,_⟩
  · exact (ex ⟨v,hv⟩).elim
  exact (empty ⟨v,hv⟩).elim

theorem reduce_shape (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (n : Bottleneck G S a) :
    StarBase G S a ∨ TurnBase G S a ∨ Handle G S a := by
  rcases n with n|⟨i,j,hi,hj,ij,l,r,stop⟩
  · exact .inl (star sym loop p n)
  have small (h : StarBase G S a ∨ TurnBase G S a) :
      StarBase G S a ∨ TurnBase G S a ∨ Handle G S a := h.imp_right Or.inl
  by_cases e : ∃ b, Wing G S a i j b
  · by_cases f : ∃ d, Wing G S a j i d
    · obtain ⟨b,hb⟩ := e
      obtain ⟨d,hd⟩ := f
      have ib : i ≠ b := fun e => loop b (e ▸ hb.2.2)
      have jd : j ≠ d := fun e => loop d (e ▸ hd.2.2)
      have ne : i ≠ j := fun e => loop j (e ▸ ij)
      have bd : b ≠ d := by
        rintro rfl
        exact no_triangle sym loop p hi hj hb.1 ij hd.2.2 (sym _ _ hb.2.2)
      have distinct : [b,i,j,d].Nodup := by
        simp [Ne.symm ib,hb.2.1,bd,ne,Ne.symm hd.2.1,jd]
      have path : Four G S a b i j d :=
        ⟨hb.1,hi,hj,hd.1,distinct,sym _ _ hb.2.2,ij,hd.2.2⟩
      refine .inr (.inr ⟨b,i,j,d,path,?_,l,r,?_⟩)
      · intro edge
        exact hb.2.1 (tip sym loop hi hj ij l r stop hb hd.1 edge hd.2.1 jd.symm
          _ hj (sym _ _ hd.2.2) |>.symm)
      intro x hx xb xi xj xd
      rcases span sym loop p hi hj ij l r stop _ hx xi xj with ⟨u,hu,g⟩|⟨u,hu,g⟩
      · have ub := l hi u b hu.1 hb.1 hu.2.2 hb.2.2 hu.2.1 hb.2.1
        subst u
        have bx := g.resolve_left xb
        exact ⟨b,.inl rfl,bx,tip sym loop hi hj ij l r stop hb hx bx xi xj⟩
      have ud := r hj u d hu.1 hd.1 hu.2.2 hd.2.2 hu.2.1 hd.2.1
      subst u
      have dx := g.resolve_left xd
      exact ⟨d,.inr rfl,dx,tip sym loop hj hi (sym _ _ ij) r l (flip stop) hd hx dx xj xi⟩
    exact small (leaf_end sym loop p hi hj ij l r stop f)
  exact small (leaf_end sym loop p hj hi (sym _ _ ij) r l (flip stop) e)

end Rainbow.Canopy
