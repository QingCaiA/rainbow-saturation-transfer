import Rainbow.SmallTrees
import Rainbow.Quota

/-! Re-rooting a 2-tree at a universal vertex. No preferred starting
edge or construction order is assumed in the threshold theorem. -/
namespace Rainbow.Canopy
open Finset SmallTrees Filter
open scoped Classical
set_option linter.unusedSectionVars false
variable {W V C : Type*} [DecidableEq W] {G : W → W → Prop} {S : Finset W} {a b u : W}

def Apex (G : W → W → Prop) (S : Finset W) (a : W) :=
  a ∈ S ∧ ∀ v ∈ S, a ≠ v → G a v

inductive Grown (G : W → W → Prop) (a : W) : Finset W → Prop
  | start (b : W) (ne : a ≠ b) (e : G a b) : Grown G a {a,b}
  | add {S} (b u : W) (prev : Grown G a S) (mem : b ∈ S) (ne : a ≠ b) (fresh : u ∉ S)
      (join : ∀ v ∈ S, G v u ↔ v = a ∨ v = b) : Grown G a (insert u S)

lemma Grown.apex (p : Grown G a S) : Apex G S a := by
  induction p with
  | start b ne e =>
    refine ⟨by simp,fun v hv d => ?_⟩
    rcases mem_insert.mp hv with rfl|h
    · contradiction
    rwa [mem_singleton.mp h]
  | add b u _ _ _ _ join ih =>
    refine ⟨mem_insert_of_mem ih.1,fun v hv d => ?_⟩
    rcases mem_insert.mp hv with rfl|h
    · exact (join _ ih.1).mpr (.inl rfl)
    exact ih.2 _ h d

theorem rooted (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x) :
    Grown G a S ↔ TwoTree G S ∧ Apex G S a := by
  constructor
  · intro p
    refine ⟨?_,p.apex⟩
    induction p with
    | start b ne e =>
      refine .edge a b ne ?_
      intro x hx y hy
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [loop,e,sym _ _ e,ne,ne.symm]
    | add b u p mem ne fresh join ih =>
      exact .step a b u ih p.apex.1 mem (p.apex.2 _ mem ne) fresh (loop _)
        (fun v hv => (show G u v ↔ G v u from ⟨sym _ _,sym _ _⟩).trans (join _ hv)) join
  rintro ⟨p,h⟩
  induction p with
  | edge x y ne base =>
    have xy := (base x (by simp) y (by simp)).mpr ne
    rcases mem_insert.mp h.1 with e|e
    · subst a; exact .start y ne xy
    have := mem_singleton.mp e
    subst a; rw [pair_comm]; exact .start x ne.symm (sym _ _ xy)
  | @step S x y z _ hx hy xy fresh _ _ back ih =>
    have ne : x ≠ y := fun e => loop y (e ▸ xy)
    rcases mem_insert.mp h.1 with rfl|ha
    · have eq : S = {x,y} := by
        apply Subset.antisymm _ (insert_subset hx (singleton_subset_iff.mpr hy))
        intro v hv
        have av := h.2 v (mem_insert_of_mem hv) (fun e => fresh (e.symm ▸ hv))
        simpa using (back _ hv).mp (sym _ _ av)
      have ax := h.2 x (mem_insert_of_mem hx) (fun e => fresh (e.symm ▸ hx))
      have ay := h.2 y (mem_insert_of_mem hy) (fun e => fresh (e.symm ▸ hy))
      have nx : a ≠ x := fun e => fresh (e.symm ▸ hx)
      have ny : a ≠ y := fun e => fresh (e.symm ▸ hy)
      rw [eq,insert_comm]
      apply Grown.add y x (.start y ny ay) (by simp) ny (by simp [nx.symm,ne])
      intro v hv
      rcases mem_insert.mp hv with rfl|e
      · simp [ax]
      rw [mem_singleton.mp e]
      simp [sym _ _ xy]
    have old := ih ⟨ha,fun v hv => h.2 v (mem_insert_of_mem hv)⟩
    have az := h.2 z (mem_insert_self ..) (fun e => fresh (e ▸ ha))
    rcases (back _ ha).mp az with rfl|rfl
    · exact .add y z old hy ne fresh back
    exact .add x z old hx ne.symm fresh (fun v hv => (back v hv).trans or_comm)

/-- A function constant along base edges is constant off the apex. -/
theorem Grown.constant (p : Grown G a S) {I : Type*} (f : W → I)
    (edge : ∀ x ∈ S, ∀ y ∈ S, a ≠ x → a ≠ y → G x y → f x = f y) :
    ∃ v ∈ S, a ≠ v ∧ ∀ x ∈ S, a ≠ x → f x = f v := by
  induction p with
  | start b ne _ =>
    refine ⟨b,by simp,ne,fun x hx d => ?_⟩
    rcases mem_insert.mp hx with rfl|e
    · contradiction
    rw [mem_singleton.mp e]
  | add b u p hb ne fresh join ih =>
    obtain ⟨v,hv,nv,eq⟩ := ih (fun x hx y hy => edge x (mem_insert_of_mem hx)
      y (mem_insert_of_mem hy))
    refine ⟨v,mem_insert_of_mem hv,nv,fun x hx d => ?_⟩
    rcases mem_insert.mp hx with rfl|e
    · exact (edge b (mem_insert_of_mem hb) _ (mem_insert_self ..) ne d
        ((join b hb).mpr (.inr rfl))).symm.trans (eq _ hb ne)
    exact eq _ e d

private def Same (x y u v : W) := (x=u ∧ y=v) ∨ (x=v ∧ y=u)

private lemma chain {x y i j : W} (g : Same x y a b) (h : Same i j a b) :
    Same x y i j := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Same]

private def Good (c : V → V → C) (G : W → W → Prop) (S : Finset W) (f : W → V) :=
  Set.InjOn f ↑S ∧
  ∀ x ∈ S, ∀ y ∈ S, G x y → ∀ i ∈ S, ∀ j ∈ S, G i j →
    c (f x) (f y) = c (f i) (f j) → Same x y i j

variable [Fintype C] {c : V → V → C} {d : ℕ} {x y : V}

private lemma add_good (sc : ∀ x y, c x y = c y x)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (_fresh : u ∉ S) (adj : ∀ v ∈ S, G v u ↔ v = a ∨ v = b)
    {f g : W → V} (good : Good c G S f) (same : ∀ v ∈ S, g v = f v)
    (free : ∀ v ∈ S, g u ≠ f v)
    (diff : c (g a) (g u) ≠ c (g b) (g u))
    (safe : ∀ i ∈ S, ∀ j ∈ S, c (g a) (g u) ≠ c (f i) (f j) ∧
      c (g b) (g u) ≠ c (f i) (f j)) : Good c G (insert u S) g := by
  let A := c (g a) (g u)
  let B := c (g b) (g u)
  have one (v) (hv : v ∈ S) (e : G v u) : (c (g v) (g u) = A ∧ v = a) ∨
      (c (g v) (g u) = B ∧ v = b) := by
    rcases (adj _ hv).mp e with rfl|rfl <;> simp [A,B]
  have cl (i) (hi : i ∈ insert u S) (j) (hj : j ∈ insert u S) (ij : G i j) :
      (c (g i) (g j) = A ∧ Same i j a u) ∨ (c (g i) (g j) = B ∧ Same i j b u) ∨
      (i ∈ S ∧ j ∈ S ∧ c (g i) (g j) = c (f i) (f j)) := by
    rcases mem_insert.mp hi with rfl|oi <;> rcases mem_insert.mp hj with rfl|oj
    · exact (loop _ ij).elim
    · rw [sc]
      rcases one _ oj (sym _ _ ij) with h|h
      · exact .inl ⟨h.1,.inr ⟨rfl,h.2⟩⟩
      exact .inr (.inl ⟨h.1,.inr ⟨rfl,h.2⟩⟩)
    · rcases one _ oi ij with h|h
      · exact .inl ⟨h.1,.inl ⟨h.2,rfl⟩⟩
      exact .inr (.inl ⟨h.1,.inl ⟨h.2,rfl⟩⟩)
    exact .inr (.inr ⟨oi,oj,by rw [same _ oi,same _ oj]⟩)
  constructor
  · intro i hi j hj eq
    rcases mem_insert.mp hi with rfl|oi <;> rcases mem_insert.mp hj with rfl|oj
    · rfl
    · exact (free _ oj (eq.trans (same _ oj))).elim
    · exact (free _ oi (eq.symm.trans (same _ oi))).elim
    rw [same _ oi,same _ oj] at eq
    exact good.1 oi oj eq
  intro i hi j hj ij v hv w hw vw eq
  rcases cl _ hi _ hj ij with ⟨e,h⟩|⟨e,h⟩|⟨oi,oj,e⟩ <;>
    rcases cl _ hv _ hw vw with ⟨r,t⟩|⟨r,t⟩|⟨ov,ow,r⟩ <;> rw [e,r] at eq
  · exact chain h t
  · exact (diff eq).elim
  · exact ((safe _ ov _ ow).1 eq).elim
  · exact (diff eq.symm).elim
  · exact chain h t
  · exact ((safe _ ov _ ow).2 eq).elim
  · exact ((safe _ oi _ oj).1 eq.symm).elim
  · exact ((safe _ oi _ oj).2 eq.symm).elim
  exact good.2 i oi j oj ij v ov w ow vw eq

private theorem embed (sc : ∀ x y, c x y = c y x)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (h : Deep c d x (d+1) y) (size : S.card^2 ≤ d) :
    ∃ f, Good c G S f ∧ f a = x ∧
      ∀ v ∈ S, a ≠ v → Deep c d x (d+1-S.card) (f v) := by
  have reduce {m n : ℕ} {v : V} (le : m ≤ n) (g : Deep c d x n v) : Deep c d x m v := by
    induction n,le using Nat.le_induction with
    | base => exact g
    | succ n _ ih => exact ih (descend g)
  induction p with
  | start b ne e =>
    have xy : x ≠ y := h.1
    let f (u : W) := if u = a then x else y
    refine ⟨f,⟨?_,?_⟩,by simp [f],?_⟩
    · intro i hi j hj eq
      simp only [mem_coe,mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all only [f,if_true,ne,ne.symm,if_false,xy,xy.symm]
    · intro i hi j hj ij v hv w hw vw _
      simp only [mem_insert,mem_singleton] at hi hj hv hw
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> first
        | exact (loop _ ij).elim
        | exact (loop _ vw).elim
        | simp [Same]
    intro v hv nv
    simp only [f,if_neg nv.symm]
    exact reduce (by omega) h
  | @add S b u p hb ne fresh adj ih =>
    rw [card_insert_of_not_mem fresh] at size ⊢
    obtain ⟨f,ok,fa,pow⟩ := ih ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans size)
    have sl : S.card ≤ d := by nlinarith
    let F := (S ×ˢ S).image (fun e => c (f e.1) (f e.2))
    have cap : F.card ≤ d := card_image_le.trans (by rw [card_product,← sq];exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans size)
    have old : Deep c d x (d+1-(S.card+1)+1) (f b) := by
      rw [show d+1-(S.card+1)+1 = d+1-S.card by omega]
      exact pow b hb ne
    obtain ⟨v,rv,_,diff,av,bv⟩ := old.2 F cap
    have free (i) (hi : i ∈ S) (j) (hj : j ∈ S) : c x v ≠ c (f i) (f j) ∧ c (f b) v ≠ c (f i) (f j) := by
      have mem : c (f i) (f j) ∈ F := mem_image_of_mem (fun e => c (f e.1) (f e.2))
        (mem_product.mpr ⟨hi,hj⟩ : (i,j) ∈ S ×ˢ S)
      exact ⟨fun e => av (e.symm ▸ mem),fun e => bv (e.symm ▸ mem)⟩
    let g := Function.update f u v
    have same (i) (hi : i ∈ S) : g i = f i :=
      Function.update_of_ne (show i ≠ u from fun e => fresh (e ▸ hi)) _ _
    have a' : g a = x := (same a p.apex.1).trans fa
    have gu : g u = v := Function.update_self ..
    refine ⟨g,add_good sc sym loop fresh adj ok same ?_ ?_ ?_,a',?_⟩
    · intro i hi eq
      exact (free _ p.apex.1 _ hi).1 (by rw [← eq,gu,fa])
    · rwa [a',same b hb,gu]
    · intro i hi j hj
      rw [a',gu,same b hb]
      exact free _ hi _ hj
    intro i hi ni
    rcases mem_insert.mp hi with rfl|inS
    · rwa [gu]
    rw [same _ inS]
    exact reduce (by omega) (pow _ inS ni)

theorem place (sc : ∀ x y, c x y = c y x)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Grown G a S) (h : Deep c d x (d+1) y) (size : S.card^2 ≤ d) :
    Graph.Copy c S G := by
  obtain ⟨f,hf,_⟩ := embed sc sym loop p h size
  exact ⟨f,hf⟩

theorem lower (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G S) (apex : Apex G S a) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      Graph.Universal S G k N → rate k < (L:ℝ)*N := by
  obtain ⟨L,pos,h⟩ := forcing (S.card^2)
  refine ⟨L,pos,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨n,lo,w,ws,_,hit⟩ := hk
  intro N hn
  have high : n < N := by
    by_contra! e
    obtain ⟨c,sc,m,nc⟩ := hn _ e w ws
    obtain ⟨x,y,g⟩ := hit c ⟨sc,m⟩
    exact nc (place sc sym loop ((rooted sym loop).mpr ⟨tree,apex⟩) g le_rfl)
  exact lo.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast high) (by positivity))

end Rainbow.Canopy
