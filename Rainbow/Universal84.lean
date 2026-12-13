import Rainbow.Inherited84

/-! A fixed extension of every saturated graph of the four-thirds order.
The original graph is induced, and all its vertices are retained. -/
namespace Rainbow.Link84
open Graph Finset Filter Canopy Hinge Gluing Sum
open scoped Classical
variable {W V : Type*} [DecidableEq W] {S : Finset W} {G : W → W → Prop}
  {a b u v : W} {T : Finset V} {H : V → V → Prop}

omit [DecidableEq W] in
lemma induced (G : W → W → Prop) (a b x y : W) :
    plusSeven G a b (inl x) (inl y) ↔ G x y := by
  simp [plusSeven,cut,graft]

lemma trigger (h : Grown G a S) (hb : BaseVertex S a b) (hu : BaseVertex S a u)
    (hv : BaseVertex S a v) (bu : G b u) (bv : G b v) (d : [b,u,v].Nodup) :
    Test (plusSeven G a b) (sites S 7) (inl a) (inr 0) := by
  left
  refine ⟨inl b,inl u,inl v,inr 1,inr 2,inr 3,inr 4,inr 5,inr 6,?_,?_,?_,?_⟩
  · simpa using d
  · have w (x) (hx : BaseVertex S a x) :
        Spoke (plusSeven G a b) (sites S 7) (inl a) (inl x) :=
      ⟨by simp [sites,hx.1],(induced ..).mpr (h.apex.2 _ hx.1 hx.2)⟩
    exact ⟨w _ hb,w _ hu,w _ hv,by simp [plusSeven,cut,graft,Ne.symm hb.2],
      (induced ..).mpr bu,(induced ..).mpr bv⟩
  · simp [Pair,Spoke,sites,plusSeven,cut,graft,pred7]
  simp [Pair,Spoke,sites,plusSeven,cut,graft,pred7]

def Strict (T : Finset V) (H : V → V → Prop) (S : Finset W) (G : W → W → Prop) :=
  ∀ M : ℕ, ∀ᶠ k : ℕ in atTop, ∃ N P : ℕ, IsLeast {n | Graph.Universal T H k n} N ∧
    IsLeast {n | Graph.Universal S G k n} P ∧ M*N < P

omit [DecidableEq W] in
theorem strict (f : FiveFourths T H) (g : Middle S G) : Strict T H S G := by
  obtain ⟨L,pos,h⟩ := g
  intro M
  filter_upwards [gap f (L*M),h] with k s t
  obtain ⟨N,mn,_,up⟩ := s
  obtain ⟨P,mp,lo,_⟩ := t
  refine ⟨N,P,mn,mp,?_⟩
  have h' := up.trans ((div_lt_iff₀ (by exact_mod_cast pos : (0:ℝ) < L)).mp lo)
  rw [Nat.cast_mul,mul_assoc,mul_comm (P:ℝ)] at h'
  exact_mod_cast lt_of_mul_lt_mul_left h' (by positivity)

def Extension (S : Finset W) (G : W → W → Prop) (a b : W) :=
  let J := plusSeven G a b
  let U := sites S 7
  (∀ x y, J x y → J y x) ∧ (∀ x, ¬ J x x) ∧
  U.card = S.card + 7 ∧ (∀ x ∈ S, inl x ∈ U) ∧
  (∀ x y, J (inl x) (inl y) ↔ G x y) ∧ Failure U J

theorem extend_at (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (h : Grown G a S) (ok : Bottleneck G S a) (hb : BaseVertex S a b)
    (hu : BaseVertex S a u) (hv : BaseVertex S a v)
    (bu : G b u) (bv : G b v) (d : [b,u,v].Nodup) : Extension S G a b := by
  refine ⟨cut_sym (graft_sym sym a b) _ _,fun x e => graft_loop loop a b x e.1,
    site_card S 7,fun x hx => by simp [sites,hx],induced G a b,?_⟩
  exact failure (graft_sym sym a b) (graft_loop loop a b) (grow_seven h hb 7)
    (by simp [sites]) (by simp) (by rw [site_card];omega) (trigger h hb hu hv bu bv d)
    (fun _ sub no _ => inherit_test sym b sub no ok)

variable [DecidableRel G]

theorem every_cone (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (h : Grown G a S) (big : 4 ≤ S.card) (ok : Bottleneck G S a) :
    ∃ b, BaseVertex S a b ∧ Extension S G a b := by
  obtain ⟨b,u,v,d,hb,hu,hv,bu,bv⟩ := wedge sym loop h big
  exact ⟨b,hb,extend_at sym loop h ok hb hu hv bu bv d⟩

theorem every_middle (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : AtMostTwo G S) (big : 5 ≤ S.card)
    (sat : 4*S.card ≤ twiceEdges G S + 6) (order : Hinge.Order S G cubeScale) :
    ∃ a b, Apex G S a ∧ BaseVertex S a b ∧ Extension S G a b ∧
      Strict (sites S 7) (plusSeven G a b) S G := by
  obtain ⟨a,ap,ok⟩ := (maximum_laws sym loop deg big sat).2.2.mp order
  have h := exact_completion sym loop deg ap (by omega) sat
  have o := bottleneck_order sym loop ((rooted sym loop).mp h).1 big ap ok
  obtain ⟨b,hb,e⟩ := every_cone sym loop h (by omega) ok
  exact ⟨a,b,ap,hb,e,strict e.2.2.2.2.2.2.2.2.1 o⟩

end Rainbow.Link84
