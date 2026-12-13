import Rainbow.Late84

/-! At an early centre, the connector must pay if the local colours are used up. -/
namespace Rainbow.Link84.View
open Canopy
open scoped Classical
variable {W C : Type*} {G : W → W → Prop} {S : Finset W} {c : W → W → C}
  {a z x y u v i j p q : W} (l : View G S a z c)
include l

lemma before (hx : Spoke G S a x) (zx : G z x) (e : l.level x < l.level a) :
    l.level z ≤ l.level x := by
  by_contra! h
  exact fork l.rainbow hx.1 l.root l.tip (l.sym _ _ hx.2) (l.sym _ _ zx) l.apart
    ((l.outer _ hx.1 _ l.root e).trans (l.outer _ hx.1 _ l.tip h).symm)

lemma cross (hx : Spoke G S a x) (hy : Spoke G S a y) (xy : G x y)
    (e : l.level x < l.level a) (n : ¬ l.right y) :
    l.right x ∧ c x y = l.ink x := by
  have eq := l.same hx hy xy e
  have sh := l.inner _ hy.1 _ hx.1 eq
  have f := l.free hy hx (l.sym _ _ xy)
  rw [l.sc a x,l.sc a y,l.outer _ hx.1 _ l.root e,l.outer _ hy.1 _ l.root (eq.trans_lt e)] at f
  by_cases r : l.right x
  · exact ⟨r,(l.sc x y).trans ((sh.2.1 n r).resolve_left f.1)⟩
  exact ((sh.2.2 n r).elim f.1 f.2).elim

lemma used (hx : Spoke G S a x) (hy : Spoke G S a y) (xy : G x y)
    (e : l.level x < l.level a) (r : l.right x) :
    c x y = l.ink x ∨ c x y = l.mark (l.level x) := by
  by_cases t : l.right y
  · exact .inr ((l.inner _ hx.1 _ hy.1 (l.same hx hy xy e).symm).1 r t)
  exact .inl (l.cross hx hy xy e t).2

lemma charge (h : Pair G S a z x u v) (ne : u ≠ v)
    (e : l.level x < l.level a) :
    c z x = l.primary z ∨ (¬ l.right x ∧ c z x = l.ink z) := by
  obtain ⟨hx,hu,hv,zx,xu,xv⟩ := h
  rcases (l.before hx zx e).lt_or_eq with t|t
  · exact .inl (l.outer _ l.tip _ hx.1 t)
  have sh := l.inner _ l.tip _ hx.1 t
  have cost : c z x ≠ l.primary x := by
    rw [l.sc z x,← l.outer _ hx.1 _ l.root e]
    exact fork l.rainbow hx.1 l.tip l.root (l.sym _ _ zx) (l.sym _ _ hx.2) l.apart.symm
  by_cases r : l.right x
  · left
    by_contra bad
    have alt : c z x = l.ink x ∨ c z x = l.mark (l.level x) := by
      by_cases s : l.right z
      · exact .inr ((sh.1 s r).trans (congrArg _ t))
      exact .inl ((sh.2.1 s r).resolve_left bad)
    have nu : z ≠ u := fun h => l.missing (h.symm ▸ hu.2)
    have nv : z ≠ v := fun h => l.missing (h.symm ▸ hv.2)
    rw [l.sc z x] at alt
    have zu := fork l.rainbow hx.1 l.tip hu.1 (l.sym _ _ zx) xu nu
    have zv := fork l.rainbow hx.1 l.tip hv.1 (l.sym _ _ zx) xv nv
    have uv := fork l.rainbow hx.1 hu.1 hv.1 xu xv ne
    rcases alt with g|g <;> rcases l.used hx hu xu e r with b|b <;>
      rcases l.used hx hv xv e r with d|d <;> first
        | exact zu (g.trans b.symm)
        | exact zv (g.trans d.symm)
        | exact uv (b.trans d.symm)
  by_cases s : l.right z
  · right
    refine ⟨r,?_⟩
    rw [l.sc z x] at cost ⊢
    exact ((l.inner _ hx.1 _ l.tip t.symm).2.1 r s).resolve_left cost
  exact .inl ((sh.2.2 s r).resolve_right cost)

lemma outer_mark (hx : Spoke G S a x) (hu : Spoke G S a u) (hp : Spoke G S a p)
    (xu : G x u) (up : G u p) (ne : x ≠ p)
    (e : l.level x < l.level a) (n : ¬ l.right x) :
    c u p = l.mark (l.level x) := by
  have t := l.same hx hu xu e
  have f := t.trans_lt e
  have h := l.cross hu hx (l.sym _ _ xu) f n
  have rp : l.right p := by
    by_contra b
    exact fork l.rainbow hu.1 hx.1 hp.1 (l.sym _ _ xu) up ne
      (h.2.trans (l.cross hu hp up f b).2.symm)
  exact ((l.inner _ hu.1 _ hp.1 (l.same hu hp up f).symm).1 h.1 rp).trans (congrArg _ t)

lemma long_charge (h : Long G S a z x u v p q) (nd : [x,u,v,p,q].Nodup)
    (e : l.level x < l.level a) : c z x = l.primary z := by
  simp at nd
  obtain ⟨r,hp,hq,up,vq⟩ := h
  rcases l.charge r nd.2.1.1 e with g|⟨n,_⟩
  · exact g
  obtain ⟨hx,hu,hv,_,xu,xv⟩ := r
  have b := l.outer_mark hx hu hp xu up nd.1.2.2.1 e n
  have d := l.outer_mark hx hv hq xv vq nd.1.2.2.2 e n
  exact ((l.rainbow _ hu.1 _ hp.1 up _ hv.1 _ hq.1 vq (b.trans d.symm)).elim
    (fun h => nd.2.1.1 h.1) (fun h => nd.2.1.2.2 h.1)).elim

/-- A single early neighbour bounds all other attachment colours. -/
theorem budget (b : l.level z < l.level a) (r : Pair G S a z x u v) (ne : u ≠ v) :
    c z x = l.primary z ∨ (¬ l.right x ∧ c z x = l.ink z) := by
  rcases lt_or_ge (l.level x) (l.level a) with e|e
  · exact l.charge r ne e
  exact .inl (l.outer _ l.tip _ r.1.1 (b.trans_le e))

end Rainbow.Link84.View
