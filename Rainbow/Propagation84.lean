import Rainbow.Early84

/-! Two occupied attachment positions impose a further condition on
edges between different connectors. -/
namespace Rainbow.Link84
open Canopy
open scoped Classical
variable {W C : Type*} {G : W → W → Prop} {S : Finset W} {c : W → W → C}
  {a z x y u v i j w : W}

def Heavy (G : W → W → Prop) (S : Finset W) (a z : W) :=
  z ∈ S ∧ a ≠ z ∧ ¬ G a z ∧ ∃ x u v y i j,
    [x,u,v,y,i,j].Nodup ∧ Pair G S a z x u v ∧ Pair G S a z y i j

def Conflict (G : W → W → Prop) (S : Finset W) (a : W) :=
  ∃ z x y, Heavy G S a z ∧ Heavy G S a x ∧ Heavy G S a y ∧ x ≠ y ∧ G z x ∧ G z y

namespace View
variable (l : View G S a z c)
include l

lemma early_tip (p : Pair G S a z x u v) (q : Pair G S a z y i j)
    (n : [x,u,v,y,i,j].Nodup) : l.level z < l.level a := by
  rcases l.one_late p q n with h|h
  · exact (l.before p.1 p.2.2.2.1 h).trans_lt h
  exact (l.before q.1 q.2.2.2.1 h).trans_lt h

lemma right_of_second (p : Pair G S a z x u v) (b : l.level z < l.level a)
    (n : u ≠ v) (miss : c z x ≠ l.primary z) : l.right z := by
  have nx := ((l.budget b p n).resolve_left miss).1
  have t : l.level z = l.level x := by
    rcases lt_or_ge (l.level x) (l.level a) with h|h
    · exact (l.before p.1 p.2.2.2.1 h).lt_or_eq.resolve_left
        (fun g => miss (l.outer _ l.tip _ p.1.1 g))
    exact (miss (l.outer _ l.tip _ p.1.1 (b.trans_le h))).elim
  by_contra bad
  have cost := ((l.inner _ l.tip _ p.1.1 t).2.2 bad nx).resolve_left miss
  rw [l.sc z x,← l.outer _ p.1.1 _ l.root (t.symm.trans_lt b)] at cost
  exact fork l.rainbow p.1.1 l.tip l.root (l.sym _ _ p.2.2.2.1) (l.sym _ _ p.1.2)
    l.apart.symm cost

lemma full (h : Heavy G S a z) : l.right z ∧ l.level z < l.level a ∧
    ∀ w ∈ S, ¬ G a w → G z w → c z w ≠ l.primary z ∧ c z w ≠ l.ink z := by
  obtain ⟨_,_,_,x,u,v,y,i,j,n,p,q⟩ := h
  have b := l.early_tip p q n
  simp at n
  have diff := fork l.rainbow l.tip p.1.1 q.1.1 p.2.2.2.1 q.2.2.2.1 n.1.2.2.1
  have s := l.budget b p n.2.1.1
  have t := l.budget b q n.2.2.2.2
  have r : l.right z := by
    by_cases e : c z x = l.primary z
    · exact l.right_of_second q b n.2.2.2.2 (fun a' => diff (e.trans a'.symm))
    exact l.right_of_second p b n.2.1.1 e
  refine ⟨r,b,?_⟩
  intro w hw aw zw
  have d := fork l.rainbow l.tip hw p.1.1 zw p.2.2.2.1 (fun e => aw (e.symm ▸ p.1.2))
  have f := fork l.rainbow l.tip hw q.1.1 zw q.2.2.2.1 (fun e => aw (e.symm ▸ q.1.2))
  rcases s with s|⟨_,s⟩ <;> rcases t with t|⟨_,t⟩
  · exact (diff (s.trans t.symm)).elim
  · exact ⟨fun e => d (e.trans s.symm),fun e => f (e.trans t.symm)⟩
  · exact ⟨fun e => f (e.trans t.symm),fun e => d (e.trans s.symm)⟩
  exact (diff (s.trans t.symm)).elim

lemma heavy_edge (h : Heavy G S a z) (j : Heavy G S a w) (e : G z w) :
    c z w = l.mark (l.level z) := by
  let k : View G S a w c :=
    ⟨l.toLayers,l.rainbow,l.sym,l.loop,l.sc,l.root,j.1,j.2.2.1,j.2.1⟩
  obtain ⟨r,_,g⟩ := l.full h
  obtain ⟨s,_,t⟩ := k.full j
  rcases lt_trichotomy (l.level z) (l.level w) with lt|eq|lt
  · exact ((g w j.1 j.2.2.1 e).1 (l.outer _ l.tip _ j.1 lt)).elim
  · exact (l.inner _ l.tip _ j.1 eq).1 r s
  exact ((t z h.1 h.2.2.1 (l.sym _ _ e)).1 (l.outer _ j.1 _ l.tip lt)).elim

theorem no_test (t : Test G S a z) : False := by
  rcases t with ⟨x,u,v,y,i,j,w,b,d,n,p,q,r⟩|⟨x,u,v,p,q,y,i,j,r,s,n,h,k⟩
  · have nd : [x,u,v,y,i,j].Nodup := by
      exact n.take (i := 6)
    have heavy : Heavy G S a z := ⟨l.tip,l.apart,l.missing,_,_,_,_,_,_,nd,p,q⟩
    have early := (l.full heavy).2.1
    have ne : b ≠ d := by simp at n; exact n.2.2.2.2.2.2.2
    have e : w ≠ x ∧ w ≠ y := by
      simp at n
      exact ⟨Ne.symm n.1.2.2.2.2.2.1,Ne.symm n.2.2.2.1.2.2.1⟩
    simp at nd
    have f := fork l.rainbow l.tip r.1.1 p.1.1 r.2.2.2.1 p.2.2.2.1 e.1
    have g := fork l.rainbow l.tip r.1.1 q.1.1 r.2.2.2.1 q.2.2.2.1 e.2
    have z' := fork l.rainbow l.tip p.1.1 q.1.1 p.2.2.2.1 q.2.2.2.1 nd.1.2.2.1
    rcases l.budget early r ne with a'|⟨_,a'⟩ <;>
      rcases l.budget early p nd.2.1.1 with b'|⟨_,b'⟩ <;>
      rcases l.budget early q nd.2.2.2.2 with c'|⟨_,c'⟩ <;> first
        | exact f (a'.trans b'.symm)
        | exact g (a'.trans c'.symm)
        | exact z' (b'.trans c'.symm)
  have left : [x,u,v,p,q].Nodup := by exact n.take (i := 5)
  have right : [y,i,j,r,s].Nodup := by exact n.drop (i := 5)
  have nd : [x,u,v,y,i,j].Nodup := by
    simp at n ⊢
    exact ⟨⟨n.1.1,n.1.2.1,n.1.2.2.2.2.1,n.1.2.2.2.2.2.1,n.1.2.2.2.2.2.2.1⟩,
      ⟨n.2.1.1,n.2.1.2.2.2.1,n.2.1.2.2.2.2.1,n.2.1.2.2.2.2.2.1⟩,
      ⟨n.2.2.1.2.2.1,n.2.2.1.2.2.2.1,n.2.2.1.2.2.2.2.1⟩,
      ⟨n.2.2.2.2.2.1.1,n.2.2.2.2.2.1.2.1⟩,n.2.2.2.2.2.2.1.1⟩
  have b := l.early_tip h.1 k.1 nd
  have pay (x u v p q) (f : Long G S a z x u v p q) (d : [x,u,v,p,q].Nodup) :
      c z x = l.primary z := by
    rcases lt_or_ge (l.level x) (l.level a) with e|e
    · exact l.long_charge f d e
    exact l.outer _ l.tip _ f.1.1.1 (b.trans_le e)
  simp at nd
  exact fork l.rainbow l.tip h.1.1.1 k.1.1.1 h.1.2.2.2.1 k.1.2.2.2.1 nd.1.2.2.1
    ((pay _ _ _ _ _ h left).trans (pay _ _ _ _ _ k right).symm)

end View
end Rainbow.Link84
