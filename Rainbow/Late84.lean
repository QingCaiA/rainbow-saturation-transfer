import Rainbow.Witness84

/-! Local restrictions at an arbitrary vertex. No global cone assumption. -/
namespace Rainbow.Link84
open Canopy
set_option linter.unusedSectionVars false
variable {W C : Type*} {G : W → W → Prop} {S : Finset W} {c : W → W → C}
  {a z x y u v i j : W}

structure View (G : W → W → Prop) (S : Finset W) (a z : W) (c : W → W → C)
    extends Layers c S where
  rainbow : RainbowOn c G S
  sym : ∀ x y, G x y → G y x
  loop : ∀ x, ¬ G x x
  sc : ∀ x y, c x y = c y x
  root : a ∈ S
  tip : z ∈ S
  missing : ¬ G a z
  apart : a ≠ z

namespace View
variable (l : View G S a z c)
include l

lemma free (hx : Spoke G S a x) (hy : Spoke G S a y) (xy : G x y) :
    c x y ≠ c a x ∧ c x y ≠ c a y := by
  have nx : x ≠ a := fun e => l.loop a (e ▸ hx.2)
  have ny : y ≠ a := fun e => l.loop a (e ▸ hy.2)
  exact ⟨fun h => (l.rainbow _ hx.1 _ hy.1 xy _ l.root _ hx.1 hx.2 h).elim
    (fun r => nx r.1) (fun r => ny r.2),
    fun h => (l.rainbow _ hx.1 _ hy.1 xy _ l.root _ hy.1 hy.2 h).elim
    (fun r => nx r.1) (fun r => ny r.2)⟩

lemma same (hx : Spoke G S a x) (hy : Spoke G S a y) (xy : G x y)
    (e : l.level x < l.level a) : l.level y = l.level x := by
  have f := l.free hx hy xy
  rcases lt_trichotomy (l.level y) (l.level x) with h|h|h
  · exact (f.2 (by rw [l.sc x y,l.sc a y,l.outer _ hy.1 _ hx.1 h,
      l.outer _ hy.1 _ l.root (h.trans e)])).elim
  · exact h
  exact (f.1 (by rw [l.sc a x,l.outer _ hx.1 _ hy.1 h,l.outer _ hx.1 _ l.root e])).elim

lemma later (hx : Spoke G S a x) (hy : Spoke G S a y) (xy : G x y)
    (h : l.level a ≤ l.level x) : l.level a ≤ l.level y := by
  by_contra! e
  have := l.same hy hx (l.sym _ _ xy) e
  omega

lemma late_palette : ∃ d m : C,
    ∀ x y, Spoke G S a x → Spoke G S a y → G x y → l.level a ≤ l.level x →
      c a x ≠ d → c a y ≠ d → c x y = m := by
  classical
  by_cases right : l.right a
  · obtain ⟨b,hb⟩ : ∃ b, ∀ x, Spoke G S a x → c a x = l.ink a → x = b := by
      by_cases h : ∃ b, Spoke G S a b ∧ c a b = l.ink a
      · obtain ⟨b,g,e⟩ := h
        exact ⟨b,fun x hx u => of_not_not fun n =>
          fork l.rainbow l.root hx.1 g.1 hx.2 g.2 n (u.trans e.symm)⟩
      exact ⟨a,fun x hx u => (h ⟨x,hx,u⟩).elim⟩
    refine ⟨l.mark (l.level a),l.primary b,?_⟩
    have left (x) (hx : Spoke G S a x) (eq : l.level x = l.level a)
        (n : c a x ≠ l.mark (l.level a)) : ¬ l.right x :=
      fun r => n ((l.inner _ l.root _ hx.1 eq.symm).1 right r)
    have paid (x) (hx : Spoke G S a x) (eq : l.level x = l.level a)
        (n : c a x ≠ l.mark (l.level a)) (k : C) (ne : k ≠ c a x) (e : k = l.primary x) :
        k = l.primary b := by
      have h := (l.inner _ hx.1 _ l.root eq).2.1 (left x hx eq n) right
      rw [l.sc] at h
      exact e.trans (congrArg _ (hb x hx (h.resolve_left (fun u => ne (e.trans u.symm)))))
    intro x y hx hy xy ex nx ny
    have ey := l.later hx hy xy ex
    obtain ⟨p,q⟩ := l.free hx hy xy
    rcases ex.eq_or_lt with ex|ex <;> rcases ey.eq_or_lt with ey|ey
    · exact ((l.inner _ hx.1 _ hy.1 (ex.symm.trans ey)).2.2 (left _ hx ex.symm nx)
        (left _ hy ey.symm ny)).elim (paid _ hx ex.symm nx _ p) (paid _ hy ey.symm ny _ q)
    · exact paid _ hx ex.symm nx _ p (l.outer _ hx.1 _ hy.1 (ex.symm.trans_lt ey))
    · exact paid _ hy ey.symm ny _ q ((l.sc _ _).trans (l.outer _ hy.1 _ hx.1 (ey.symm.trans_lt ex)))
    exact (fork l.rainbow l.root hx.1 hy.1 hx.2 hy.2 (fun e => l.loop y (e ▸ xy))
      ((l.outer _ l.root _ hx.1 ex).trans (l.outer _ l.root _ hy.1 ey).symm)).elim
  refine ⟨l.primary a,l.mark (l.level a),?_⟩
  have loc (x) (hx : Spoke G S a x) (ex : l.level a ≤ l.level x)
      (n : c a x ≠ l.primary a) : l.level a = l.level x :=
    ex.eq_or_lt.resolve_right (fun lt => n (l.outer _ l.root _ hx.1 lt))
  have force (x y) (hx : Spoke G S a x) (hy : Spoke G S a y) (xy : G x y)
      (ex : l.level a = l.level x) (ey : l.level a = l.level y)
      (nx : c a x ≠ l.primary a) (ny : c a y ≠ l.primary a) : l.right x := by
    have f := l.free hx hy xy
    by_contra n
    rw [((l.inner _ l.root _ hx.1 ex).2.2 right n).resolve_left nx] at f
    have sh := l.inner _ hx.1 _ hy.1 (ex.symm.trans ey)
    by_cases r : l.right y
    · rw [((l.inner _ l.root _ hy.1 ey).2.1 right r).resolve_left ny] at f
      exact (sh.2.1 n r).elim f.1 f.2
    rw [((l.inner _ l.root _ hy.1 ey).2.2 right r).resolve_left ny] at f
    exact (sh.2.2 n r).elim f.1 f.2
  intro x y hx hy xy ex nx ny
  have u := loc _ hx ex nx
  have v := loc _ hy (l.later hx hy xy ex) ny
  exact ((l.inner _ hx.1 _ hy.1 (u.symm.trans v)).1
    (force _ _ hx hy xy u v nx ny) (force _ _ hy hx (l.sym _ _ xy) v u ny nx)).trans
      (congrArg _ u.symm)

theorem one_late (p : Pair G S a z x u v) (q : Pair G S a z y i j)
    (n : [x,u,v,y,i,j].Nodup) : l.level x < l.level a ∨ l.level y < l.level a := by
  classical
  obtain ⟨d,m,h⟩ := l.late_palette
  have hit (x u v) (r : Pair G S a z x u v) (e : u ≠ v) (le : l.level a ≤ l.level x) :
      ∃ w ∈ [x,u,v], Spoke G S a w ∧ c a w = d := by
    obtain ⟨hx,hu,hv,_,xu,xv⟩ := r
    by_contra! no
    exact fork l.rainbow hx.1 hu.1 hv.1 xu xv e
      ((h _ _ hx hu xu le (no x (by simp) hx) (no u (by simp) hu)).trans
       (h _ _ hx hv xv le (no x (by simp) hx) (no v (by simp) hv)).symm)
  by_contra! bad
  simp at n
  obtain ⟨w,hw,sw,ew⟩ := hit x u v p n.2.1.1 bad.1
  obtain ⟨t,ht,st,et⟩ := hit y i j q n.2.2.2.2 bad.2
  have ne : w ≠ t := by
    simp at hw ht
    rcases hw with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> tauto
  exact fork l.rainbow l.root sw.1 st.1 sw.2 st.2 ne (ew.trans et.symm)

end View
end Rainbow.Link84
