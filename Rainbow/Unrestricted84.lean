import Rainbow.Boundary84

/-! The unrestricted analogue is a short consequence of the old
non-cone upper bound. Only two fresh vertices are needed. -/
namespace Rainbow.Link84
open Finset Graph Canopy Hinge Sum Filter
open scoped Classical
universe u
variable {W : Type u} {S : Finset W} {G : W → W → Prop} {x y a : W}

def Unrestricted (S : Finset W) (G : W → W → Prop) :=
  ∀ (V : Type u) (U : Finset V) (H : V → V → Prop) (f : W → V),
    (∀ i j, H i j → H j i) → (∀ i, ¬ H i i) →
    Set.InjOn f ↑S → (∀ i ∈ S, f i ∈ U) →
    (∀ i ∈ S, ∀ j ∈ S, G i j → H (f i) (f j)) → Preserved S G U H

def LinearExtension [DecidableEq W] (S : Finset W) (G : W → W → Prop) (x y : W) :=
  let R := extra G x y
  let U := sites S 2
  (∀ i j, R i j → R j i) ∧ (∀ i, ¬ R i i) ∧
  U.card = S.card+2 ∧ (∀ i ∈ S, inl i ∈ U) ∧ (∀ i j, R (inl i) (inl j) ↔ G i j) ∧
  Connected R U ∧ DegeneracyTwo R U ∧ twiceEdges R U + 8 = 4*U.card ∧
  Cone.Linear U R ∧ Strict U R S G

variable [DecidableEq W]

theorem plus_two (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : Grown G a S) (big : 5 ≤ S.card) (hx : x ∈ S) (hy : y ∈ S)
    (ne : x ≠ y) (no : ¬ G x y) : LinearExtension S G x y := by
  classical
  let R := extra G x y
  let A := sites S 0
  let B := sites S 1
  let U := sites S 2
  let p : W ⊕ ℕ := inr 0
  let q : W ⊕ ℕ := inr 1
  have sy : ∀ i j, R i j → R j i := extra_sym sym x y
  have lo : ∀ i, ¬ R i i := extra_loop loop x y
  have AB : insert p A = B := by
    change insert p A = sites S (0+1)
    simp only [A,p,sites,range_add_one,image_insert,union_insert]
  have BU : insert q B = U := by
    change insert q B = sites S (1+1)
    simp only [B,q,sites,range_add_one,image_insert,union_insert]
  have nA : A.card = S.card := by simp [A,site_card]
  have nB : B.card = S.card+1 := site_card S 1
  have nU : U.card = S.card+2 := site_card S 2
  have old : Grown R (inl a) A := by
    simp only [A,sites,range_zero,image_empty,union_empty]
    exact rename_grown h inl (fun _ _ _ _ e => inl.inj e) (fun _ _ _ _ => Iff.rfl)
  have tree := ((rooted sy lo).mp old).1
  have c := (Cone.tree_count sy lo tree).2
  have jp : p ∉ A := by simp [A,p,sites]
  have jq : q ∉ B := by simp [B,q,sites]
  have ap : A.filter (R p) = {inl x,inl y} := by
    ext i
    cases i with
    | inr i => simp [A,sites]
    | inl i =>
      simp only [mem_filter,R,p,extra,A,sites,range_zero,image_empty,union_empty,mem_insert,
        mem_singleton,inl.injEq]
      constructor
      · exact fun h => h.2.2
      rintro (rfl|rfl) <;> simp [hx,hy]
  have bq : B.filter (R q) = {p} := by
    ext i
    rcases i with i|i <;> simp [R,p,q,B,sites,extra]
  have ca : (A.filter (R p)).card = 2 := by rw [ap,card_pair (fun e => ne (inl.inj e))]
  have cb : (B.filter (R q)).card = 1 := by rw [bq,card_singleton]
  have e := edge_insert sy lo jp
  have f := edge_insert sy lo jq
  rw [AB,ca] at e
  rw [BU,cb] at f
  have deg := degeneracy sy lo tree (by omega)
  have d := add_deg lo deg ca.le
  rw [AB] at d
  have t := add_deg lo d (show (B.filter (R q)).card ≤ 2 by omega)
  rw [BU] at t
  have cm := add_conn sy (at_apex sy old.apex) (show inl x ∈ A by simp [A,sites,hx])
    (show R p (inl x) from ⟨rfl,.inl rfl⟩)
  rw [AB] at cm
  have cu := add_conn sy cm (show p ∈ B by simp [B,sites,p]) (show R q p from .inr ⟨rfl,rfl⟩)
  rw [BU] at cu
  have mx (i) (hi : i ∈ S) : inl i ∈ B := by simp [B,sites,hi]
  have xp : a ≠ x := fun z => no (z ▸ h.apex.2 y hy (z.symm ▸ ne))
  have yp : a ≠ y := by
    rintro rfl
    exact no (sym _ _ (h.apex.2 x hx ne.symm))
  have bad : ¬ ∃ v, Cone.Centre B R v := by
    rintro ⟨i,hi,all⟩
    have pb : p ∈ B := by simp [B,p,sites]
    by_cases ip : i = p
    · subst i
      exact (all _ (mx a h.apex.1) (by simp [p])).2.elim xp yp
    have set : i ∈ A := (mem_insert.mp (show i ∈ insert p A by rw [AB];exact hi)).resolve_left ip
    have mem : i ∈ A.filter (R p) := mem_filter.mpr ⟨set,sy _ _ (all p pb (Ne.symm ip))⟩
    rw [ap,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact no (all _ (mx y hy) (fun e => ne (inl.inj e.symm)))
    exact no (sym _ _ (all _ (mx x hx) (fun e => ne (inl.inj e))))
  have lin : Cone.Linear U R := Cone.noncone sy lo (by rw [← BU]; exact subset_insert ..)
    (by omega) (by omega) bad
  refine ⟨sy,lo,nU,fun i hi => by simp [sites,hi],fun _ _ => Iff.rfl,cu,t,(show twiceEdges R U + 8 = 4*U.card by omega),lin,?_⟩
  intro M
  obtain ⟨D,_,pr⟩ := lin
  have tr := ((rooted sym loop).mp h).1
  filter_upwards [pr,above_linear sym loop tr h.apex (M*2),eventually_ge_atTop 4096]
    with k p' gap hk
  obtain ⟨N,m,_,up⟩ := p'
  obtain ⟨P,mp,_⟩ := Gem.tree_bound tr big hk
  exact ⟨N,P,m,mp,(Nat.mul_le_mul_left M up).trans_lt (by rw [← mul_assoc];exact gap P mp.1)⟩

theorem unrestricted_law [DecidableRel G]
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (deg : AtMostTwo G S) (big : 5 ≤ S.card) (sat : 4*S.card ≤ twiceEdges G S + 6) :
    (Unrestricted S G ↔ Hinge.Order S G Nat.cast) ∧
    (Unrestricted S G ↔ ¬ ∃ a, Apex G S a) ∧
    ((∃ a, Apex G S a) → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G x y ∧ LinearExtension S G x y) := by
  have eq := (maximum_laws sym loop deg big sat).1
  have build (h : ∃ a, Apex G S a) : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G x y ∧
      LinearExtension S G x y := by
    obtain ⟨a,ap⟩ := h
    obtain ⟨x,hx,y,hy,d,n⟩ := nonedge deg big
    exact ⟨x,hx,y,hy,d,n,plus_two sym loop
      (exact_completion sym loop deg ap (by omega) sat) big hx hy d n⟩
  have bad (p : Unrestricted S G) : ¬ ∃ a, Apex G S a := by
    intro h
    obtain ⟨x,_,y,_,_,_,sy,lo,_,maps,inc,_,_,_,_,drop'⟩ := build h
    exact not_preserved drop' (p _ _ _ inl sy lo (fun _ _ _ _ e => inl.inj e)
      maps (fun i _ j _ => (inc i j).mpr))
  have iff : Unrestricted S G ↔ Hinge.Order S G Nat.cast :=
    ⟨fun h => eq.mpr (bad h),fun o _ _ _ f _ hl one m i => linear_transfer f one m i hl o⟩
  exact ⟨iff,iff.trans eq,build⟩

end Rainbow.Link84
