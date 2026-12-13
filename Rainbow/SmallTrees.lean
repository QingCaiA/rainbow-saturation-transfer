import Rainbow.Transition
import Rainbow.Square

/-! Exhaustive classification by the edge on which a new vertex is placed.
The starting graph is a single edge. The ambient type can have arbitrary labels. -/
namespace Rainbow.SmallTrees
noncomputable section
open Finset Filter Book Gem

variable {V A B : Type*} {G : V → V → Prop} {S : Finset V}
  {R : A → A → Prop} {T : B → B → Prop}

/-- Build the restriction of G to S, starting from an edge. Each added vertex
has exactly the two endpoints of an earlier edge as its earlier neighbours. -/
inductive TwoTree [DecidableEq V] (G : V → V → Prop) : Finset V → Prop
  | edge (x y : V) (ne : x ≠ y)
      (base : ∀ a ∈ ({x,y} : Finset V), ∀ b ∈ ({x,y} : Finset V), G a b ↔ a ≠ b) :
      TwoTree G {x,y}
  | step {S : Finset V} (x y z : V) (prev : TwoTree G S)
      (hx : x ∈ S) (hy : y ∈ S) (xy : G x y) (fresh : z ∉ S) (loop : ¬ G z z)
      (out : ∀ w ∈ S, G z w ↔ w = x ∨ w = y)
      (back : ∀ w ∈ S, G w z ↔ w = x ∨ w = y) : TwoTree G (insert z S)

/-- Unlabelled isomorphism of two full graphs. -/
def Iso (G : V → V → Prop) (R : A → A → Prop) : Prop :=
  ∃ f : A ≃ V, ∀ i j, R i j ↔ G (f i) (f j)

private noncomputable def Model (G : V → V → Prop) (S : Finset V) (R : A → A → Prop) : Prop :=
  ∃ f : A → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    (∀ v ∈ S, ∃ i, f i = v) ∧ ∀ i j, R i j ↔ G (f i) (f j)

private theorem full [Fintype V] (m : Model G univ R) : Iso G R := by
  obtain ⟨f,inj,_,sur,rel⟩ := m
  exact ⟨Equiv.ofBijective f ⟨inj,fun v => sur v (mem_univ v)⟩,rel⟩

private noncomputable def Check (T : B → B → Prop) (R : A → A → Prop) (f : B → A) : Prop :=
  (∀ i j, f i = f j → i = j) ∧ (∀ i j, T i j ↔ R (f i) (f j))

private theorem relabel [Fintype A] [Fintype B] (m : Model G S R)
    (same : Fintype.card B = Fintype.card A) {f : B → A} (ok : Check T R f) : Model G S T := by
  obtain ⟨g,inj,mem,sur,rel⟩ := m
  have h : Function.Injective f := fun _ _ ↦ ok.1 _ _
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨h,same⟩
  refine ⟨g ∘ f,inj.comp h,fun i => mem _,?_,fun i j => (ok.2 i j).trans (rel _ _)⟩
  intro v hv
  obtain ⟨a,rfl⟩ := sur v hv
  obtain ⟨b,rfl⟩ := bij.2 a
  exact ⟨b,rfl⟩

/-- Glue a vertex (none) to the selected edge of a labelled graph. -/
private noncomputable def add (R : A → A → Prop) (a b : A) : Option A → Option A → Prop :=
  Option.rec (motive := fun _ => Option A → Prop)
    (Option.rec (motive := fun _ => Prop) False (fun i => i = a ∨ i = b))
    (fun i => Option.rec (motive := fun _ => Prop) (i = a ∨ i = b) (R i))

section
private noncomputable local instance decBook (t : ℕ) : DecidableRel (adj t) := by
  intro x y
  unfold adj arc
  infer_instance

private noncomputable local instance decSquare (n : ℕ) : DecidableRel (Gem.square n) := by
  intro x y
  unfold Gem.square
  infer_instance

private noncomputable local instance decAdd [DecidableRel R] [DecidableEq A] (a b : A) :
    DecidableRel (add R a b) := by
  rintro (_ | i) (_ | j) <;> unfold add <;> dsimp <;> infer_instance

private noncomputable local instance decCheck [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableRel R] [DecidableRel T] (f : B → A) : Decidable (Check T R f) := by
  unfold Check
  infer_instance

/-- Put a,b on the spine. If a former leaf has moved to the spine, the
displaced spine vertex fills its old leaf position. -/
private noncomputable def bookNames {t : ℕ} (a b : Node t) : Node (t+1) → Option (Node t) :=
  Option.rec (motive := fun _ => Option (Node t)) (some a)
    (Option.rec (motive := fun _ => Option (Node t)) (some b)
      (Fin.cases none (fun j => some
        (if a = leaf j ∨ b = leaf j then (if a = l ∨ b = l then r else l) else leaf j))))

private noncomputable def gemNames (a b : Node 2) (i : Fin 5) : Option (Node 2) :=
  if i.val = 0 then none else
  if i.val = 1 then some (if a = leaf 0 ∨ b = leaf 0 then leaf 0 else leaf 1) else
  if i.val = 2 then some (if a = l ∨ b = l then l else r) else
  if i.val = 3 then some (if a = l ∨ b = l then r else l) else
  some (if a = leaf 0 ∨ b = leaf 0 then leaf 1 else leaf 0)

private theorem step01 (t : ℕ) (ht : t ≤ 1) :
    ∀ a b : Node t, adj t a b → Check (adj (t+1)) (add (adj t) a b) (bookNames a b) := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;> decide

private theorem step2 :
    ∀ a b : Node 2, adj 2 a b →
      Check (adj 3) (add (adj 2) a b) (bookNames a b) ∨
      Check (Gem.square 5) (add (adj 2) a b) (gemNames a b) := by
  decide
end
attribute [local instance] decBook

private theorem extend [DecidableEq V] (m : Model G S R) {x y z : V}
    (hx : x ∈ S) (hy : y ∈ S) (xy : G x y) (fresh : z ∉ S) (loop : ¬ G z z)
    (out : ∀ w ∈ S, G z w ↔ w = x ∨ w = y)
    (back : ∀ w ∈ S, G w z ↔ w = x ∨ w = y) :
    ∃ a b, R a b ∧ Model G (insert z S) (add R a b) := by
  obtain ⟨f,inj,mem,sur,rel⟩ := m
  obtain ⟨a,rfl⟩ := sur x hx
  obtain ⟨b,rfl⟩ := sur y hy
  let g : Option A → V := fun i => Option.rec z f i
  have nei (i : A) : f i ≠ z := fun e => fresh (e ▸ mem i)
  refine ⟨a,b,(rel a b).mpr xy,g,?_,?_,?_,?_⟩
  · rintro (_|i) (_|j) <;> simp [g,nei,fun i => (nei i).symm,inj.eq_iff]
  · rintro (_|i)
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem i)
  · intro v hv
    rcases mem_insert.mp hv with rfl|hi
    · exact ⟨none,rfl⟩
    obtain ⟨i,rfl⟩ := sur v hi
    exact ⟨some i,rfl⟩
  · rintro (_|i) (_|j)
    · exact iff_of_false id loop
    · simpa only [inj.eq_iff] using (out (f j) (mem j)).symm
    · simpa only [inj.eq_iff] using (back (f i) (mem i)).symm
    · exact rel _ _

private theorem start [DecidableEq V] (x y : V) (ne : x ≠ y)
    (base : ∀ a ∈ ({x,y} : Finset V), ∀ b ∈ ({x,y} : Finset V), G a b ↔ a ≠ b) :
    Model G {x,y} (adj 0) := by
  let f : Node 0 → V := fun i => if i = l then x else y
  have mem (i : Node 0) : f i ∈ ({x,y} : Finset V) := by
    unfold f
    split <;> simp
  have inj : Function.Injective f := by
    rintro (_|_|i) (_|_|j) <;> first | exact Fin.elim0 i | exact Fin.elim0 j |
      simp [f,l,ne,ne.symm]
  refine ⟨f,inj,mem,?_,?_⟩
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨l,rfl⟩
    · exact ⟨r,rfl⟩
  · intro i j
    rw [base _ (mem i) _ (mem j),Ne,inj.eq_iff]
    revert i j
    decide

private theorem small_model [DecidableEq V] (tree : TwoTree G S) (size : S.card ≤ 5) :
    (∃ t, S.card = t+2 ∧ Model G S (adj t)) ∨
    (S.card = 5 ∧ Model G S (Gem.square 5)) := by
  induction tree with
  | edge x y ne base => exact Or.inl ⟨0,by simp [ne],start x y ne base⟩
  | @step S x y z _ hx hy xy fresh loop out back ih =>
    rw [card_insert_of_not_mem fresh] at size ⊢
    rcases ih (by omega) with ⟨t,card,m⟩|⟨_,_⟩
    · obtain ⟨a,b,h,new⟩ := extend m hx hy xy fresh loop out back
      by_cases ht : t ≤ 1
      · exact Or.inl ⟨t+1,by omega,relabel new (by simp [Node]) (step01 t ht a b h)⟩
      have ht2 : t = 2 := by omega
      subst t
      rcases step2 a b h with ok|ok
      · exact Or.inl ⟨3,by omega,relabel new (by decide) ok⟩
      · exact Or.inr ⟨by omega,relabel new (by decide) ok⟩
    · omega

/-- Exhaustive list of isomorphism types, independently of labelling or
of which construction sequence certifies the 2-tree property. -/
theorem small_isos [DecidableEq V] [Fintype V] (tree : TwoTree G univ)
    (size : Fintype.card V ≤ 5) :
    (Fintype.card V = 2 ∧ Iso G (adj 0)) ∨
    (Fintype.card V = 3 ∧ Iso G (adj 1)) ∨
    (Fintype.card V = 4 ∧ Iso G (adj 2)) ∨
    (Fintype.card V = 5 ∧ (Iso G (adj 3) ∨ Iso G (Gem.square 5))) := by
  rcases small_model tree (by simpa using size) with ⟨t,h,m⟩|⟨h,m⟩
  · rw [card_univ] at h
    rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨h,full m⟩
    · exact Or.inr (Or.inl ⟨h,full m⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h,full m⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,Or.inl (full m)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simpa using h,Or.inr (full m)⟩))

/-- A book has two universal vertices. In the gem only the middle vertex
is universal. This distinguishes the five-vertex cases. -/
theorem not_iso : ¬ Iso (adj 3) (Gem.square 5) := by
  rintro ⟨f,h⟩
  have fullL : ∀ y : Node 3, y ≠ l → adj 3 l y := by decide
  have fullR : ∀ y : Node 3, y ≠ r → adj 3 r y := by decide
  have center (a : Node 3) (u : ∀ y, y ≠ a → adj 3 a y) :
      (f.symm a).val = 2 := by
    have near (i : Fin 5) : f.symm a = i ∨ Gem.square 5 (f.symm a) i := by
      by_cases eq : f.symm a = i
      · exact Or.inl eq
      apply Or.inr
      rw [h,f.apply_symm_apply]
      exact u _ (fun e => eq ((congrArg f.symm e).symm.trans (f.symm_apply_apply i)))
    have low := near 0
    have high := near 4
    unfold Gem.square at low high
    omega
  have e := f.symm.injective (Fin.ext ((center l fullL).trans (center r fullR).symm))
  exact (show (l : Node 3) ≠ r by decide) e

/-- All books, including the zero-page book, satisfy the recursive definition. -/
theorem book_twoTree (t : ℕ) : TwoTree (adj t) univ := by
  suffices ∀ S : Finset (Node t), l ∈ S → r ∈ S → TwoTree (adj t) S from
    this _ (mem_univ _) (mem_univ _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hl hr
    by_cases page : ∃ i, leaf i ∈ S
    · obtain ⟨i,hi⟩ := page
      let U := S.erase (leaf i)
      have h₁ : l ∈ U := mem_erase.mpr ⟨by simp [l,leaf],hl⟩
      have h₂ : r ∈ U := mem_erase.mpr ⟨by simp [r,leaf],hr⟩
      have old := ih U (erase_ssubset hi) h₁ h₂
      have addpage : ∀ w : Node t, adj t (leaf i) w ↔ w = l ∨ w = r := by
        rintro (_|_|j) <;> simp [adj,arc,l,r,leaf]
      rw [← insert_erase hi]
      exact TwoTree.step l r (leaf i) old h₁ h₂ (Or.inl (Or.inl ⟨rfl,rfl⟩))
        (not_mem_erase _ _) ((simple t).2 _) (fun w _ => addpage w)
        (fun w _ => (Iff.intro ((simple t).1 _ _) ((simple t).1 _ _)).trans (addpage w))
    · have eq : S = {l,r} := by
        ext w
        rcases w with _|_|i
        · simp [l,hl]
        · simpa only [show (some none : Node t) = r by rfl] using
            (show r ∈ S ↔ r ∈ ({l,r} : Finset (Node t)) by simp [hr])
        · have hn : leaf i ∉ S := fun h => page ⟨i,h⟩
          simpa [leaf,l,r] using hn
      rw [eq]
      apply TwoTree.edge l r (by simp [l,r])
      intro a ha b hb
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [adj,arc,l,r,leaf]

/-- Starting at 0--1 and adding each vertex to its two predecessors
gives precisely the square of the path. -/
theorem square_twoTree (n : ℕ) (hn : 2 ≤ n) : TwoTree (Gem.square n) univ := by
  let P (m : ℕ) := (univ : Finset (Fin n)).filter fun i => i.val < m
  have mem (m : ℕ) (i : Fin n) : i ∈ P m ↔ i.val < m := by simp [P]
  have go : ∀ m, 2 ≤ m → m ≤ n → TwoTree (Gem.square n) (P m) := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base =>
      intro _
      let x : Fin n := ⟨0,by omega⟩
      let y : Fin n := ⟨1,by omega⟩
      have eq : P 2 = {x,y} := by
        ext i
        rw [mem,mem_insert,mem_singleton]
        simp only [Fin.ext_iff,x,y,Fin.val_mk]
        omega
      have diff : x ≠ y := by simp [x,y]
      rw [eq]
      apply TwoTree.edge x y diff
      intro a ha b hb
      rw [← eq,mem] at ha hb
      unfold Gem.square
      omega
    | succ m hm ih =>
      intro bound
      let x : Fin n := ⟨m-2,by omega⟩
      let y : Fin n := ⟨m-1,by omega⟩
      let z : Fin n := ⟨m,by omega⟩
      have eq : P (m+1) = insert z (P m) := by
        ext i
        rw [mem,mem_insert,mem]
        simp only [Fin.ext_iff,z,Fin.val_mk]
        omega
      rw [eq]
      apply TwoTree.step x y z (ih (by omega))
      · rw [mem]; dsimp [x]; omega
      · rw [mem]; dsimp [y]; omega
      · simp only [Gem.square,Ne,Fin.ext_iff,x,y,Fin.val_mk]; omega
      · rw [mem]; dsimp [z]; omega
      · simp [Gem.square]
      all_goals
        intro w hw
        rw [mem] at hw
        simp only [Gem.square,Ne,Fin.ext_iff,x,y,z,Fin.val_mk]
        omega
  have eq : P n = univ := by ext i; simp [mem]
  exact eq ▸ go n hn le_rfl

private theorem restrict_copy [Fintype V] [Fintype A] {X C : Type*} {c : X → X → C}
    (e : A ≃ V) (h : ∀ i j, R i j ↔ G (e i) (e j)) (hit : Graph.Copy c univ G) :
    Graph.Copy c univ R := by
  obtain ⟨f,inj,prop⟩ := hit
  refine ⟨f ∘ e,?_,?_⟩
  · intro a _ b _ eq
    exact e.injective (inj (mem_univ _) (mem_univ _) eq)
  intro i _ j _ ij u _ v _ uv eq
  rcases prop _ (mem_univ _) _ (mem_univ _) ((h _ _).mp ij) _
    (mem_univ _) _ (mem_univ _) ((h _ _).mp uv) eq with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact Or.inl ⟨e.injective hi,e.injective hj⟩
  · exact Or.inr ⟨e.injective hi,e.injective hj⟩

/-- Transport of the whole set of feasible starting orders. -/
theorem iso_threshold [Fintype V] [Fintype A] (iso : Iso G R) (k : ℕ) :
    {n | Graph.Universal univ G k n} = {n | Graph.Universal univ R k n} := by
  obtain ⟨e,h⟩ := iso
  have hs : ∀ i j, G i j ↔ R (e.symm i) (e.symm j) := by
    intro i j
    rw [h,e.apply_symm_apply,e.apply_symm_apply]
  ext N
  constructor
  · intro guar n hn w hw
    obtain ⟨c,s,m,free⟩ := guar n hn w hw
    exact ⟨c,s,m,fun hit => free (restrict_copy e.symm hs hit)⟩
  · intro guar n hn w hw
    obtain ⟨c,s,m,free⟩ := guar n hn w hw
    exact ⟨c,s,m,fun hit => free (restrict_copy e h hit)⟩

/-- The initial edge can never be avoided in a host on at least two vertices. -/
theorem edge_infinite (k : ℕ) (hk : 0 < k) (N : ℕ) :
    ¬ Graph.Universal univ (adj 0) k N := by
  intro h
  let n := N+2
  let w : Fin k → ℕ := fun i => if i = ⟨0,hk⟩ then n.choose 2 else 0
  have hw : (∑ i, w i) = n.choose 2 := by simp [w]
  obtain ⟨c,_,_,free⟩ := h n (by dsimp [n]; omega) w hw
  let a : Fin n := ⟨0,by dsimp [n]; omega⟩
  let b : Fin n := ⟨1,by dsimp [n]; omega⟩
  have ne : a ≠ b := by simp [a,b]
  apply free
  refine ⟨fun i => if i = l then a else b,?_,?_⟩
  · rintro (_|_|i) _ (_|_|j) _ <;> first | exact Fin.elim0 i | exact Fin.elim0 j |
      simp [l,ne,ne.symm]
  intro i _ j _ ij u _ v _ uv _
  exact (show ∀ i j : Node 0, adj 0 i j → ∀ u v : Node 0,
      adj 0 u v → (i=u ∧ j=v) ∨ (i=v ∧ j=u) by decide) i j ij u v uv

/-- The two eventual orders and the initial edge exception.
The sole external input is the matching bound for the gem. -/
theorem small_threshold {C : ℕ} [DecidableEq V] [Fintype V]
    (hgem : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal univ (Gem.square 5) k n} N ∧
        cubeScale k / L < N ∧ (N:ℝ) ≤ C*cubeScale k)
    (tree : TwoTree G univ) (size : Fintype.card V ≤ 5) :
    (Fintype.card V = 2 ∧ ∀ k : ℕ, 0 < k → ∀ N, ¬ Graph.Universal univ G k N) ∨
    (3 ≤ Fintype.card V ∧ Fintype.card V ≤ 4 ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal univ G k n} N ∧
        scale k / 1000000000000000000 < N ∧ (N:ℝ) ≤ 801*scale k) ∨
    (Fintype.card V = 5 ∧ ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal univ G k n} N ∧
        cubeScale k / L < N ∧ (N:ℝ) ≤ (max C 12289 : ℕ)*cubeScale k) := by
  have bigger (D : ℕ) (hd : D ≤ max C 12289) (k : ℕ) :
      D*cubeScale k ≤ (max C 12289 : ℕ)*cubeScale k :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rcases small_isos tree size with ⟨a,e⟩|⟨a,e⟩|⟨a,e⟩|⟨a,e|e⟩
  · refine .inl ⟨a,?_⟩
    intro k hk N hn
    apply edge_infinite k hk N
    change N ∈ {n | Graph.Universal univ (adj 0) k n}
    rw [← iso_threshold e]
    exact hn
  · refine .inr (.inl ⟨by omega,by omega,?_⟩)
    simp_rw [iso_threshold e]
    exact one_page
  · refine .inr (.inl ⟨by omega,by omega,?_⟩)
    simp_rw [iso_threshold e]
    exact diamond
  · obtain ⟨L,hL,h⟩ := books 3 le_rfl
    refine .inr (.inr ⟨a,L,hL,?_⟩)
    simp_rw [iso_threshold e]
    filter_upwards [h] with k hk
    obtain ⟨N,m,b,d⟩ := hk
    exact ⟨N,m,b,d.trans (by simpa using bigger 12289 (le_max_right _ _) k)⟩
  · obtain ⟨L,hL,h⟩ := hgem
    refine .inr (.inr ⟨a,L,hL,?_⟩)
    simp_rw [iso_threshold e]
    filter_upwards [h] with k hk
    obtain ⟨N,m,b,d⟩ := hk
    exact ⟨N,m,b,d.trans (bigger C (le_max_left _ _) k)⟩

variable {X C : Type*} {c : X → X → C}

private theorem from_model [Fintype A] (m : Model G S R) (hit : Graph.Copy c S G) :
    Graph.Copy c univ R := by
  obtain ⟨g,inj,mem,_,rel⟩ := m
  obtain ⟨f,one,prop⟩ := hit
  refine ⟨f ∘ g,?_,?_⟩
  · intro a _ b _ eq
    exact inj (one (mem a) (mem b) eq)
  intro i _ j _ ij u _ v _ uv eq
  rcases prop _ (mem i) _ (mem j) ((rel _ _).mp ij) _
    (mem u) _ (mem v) ((rel _ _).mp uv) eq with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact Or.inl ⟨inj hi,inj hj⟩
  · exact Or.inr ⟨inj hi,inj hj⟩

/-- The first five vertices in any construction already force one of
the two patterns inside the same rainbow copy. -/
theorem large_copy [DecidableEq V] (tree : TwoTree G S) (size : 5 ≤ S.card)
    (hit : Graph.Copy c S G) :
    Graph.Copy c univ (adj 3) ∨ Graph.Copy c univ (Gem.square 5) := by
  induction tree with
  | edge x y ne _ => simp [ne] at size
  | @step S x y z prev hx hy xy fresh loop out back ih =>
    by_cases enough : 5 ≤ S.card
    · apply ih enough
      obtain ⟨f,inj,prop⟩ := hit
      have sub {i} (h : i ∈ S) : i ∈ insert z S := mem_insert_of_mem h
      exact ⟨f,fun _ a _ b => inj (sub a) (sub b),fun _ a _ b e _ u _ v =>
        prop _ (sub a) _ (sub b) e _ (sub u) _ (sub v)⟩
    have e := card_insert_of_not_mem fresh
    rcases small_model (TwoTree.step x y z prev hx hy xy fresh loop out back)
      (by omega) with ⟨t,s,m⟩|⟨_,m⟩
    · have : t = 3 := by omega
      subst t
      exact .inl (from_model m hit)
    · exact .inr (from_model m hit)

/-- Restrict a longer path square to its first five vertices. -/
theorem square_copy {n : ℕ} (size : 5 ≤ n) (hit : Graph.Copy c univ (Gem.square n)) :
    Graph.Copy c univ (Gem.square 5) := by
  let g : Fin 5 → Fin n := Fin.castLE size
  have inj : Function.Injective g := fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)
  have rel (i j) (h : Gem.square 5 i j) : Gem.square n (g i) (g j) :=
    ⟨fun e => h.1 (inj e),h.2⟩
  obtain ⟨f,one,prop⟩ := hit
  refine ⟨f ∘ g,?_,?_⟩
  · intro a _ b _ eq
    exact inj (one (mem_univ _) (mem_univ _) eq)
  intro i _ j _ ij u _ v _ uv eq
  rcases prop _ (mem_univ _) _ (mem_univ _) (rel _ _ ij) _
    (mem_univ _) _ (mem_univ _) (rel _ _ uv) eq with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact Or.inl ⟨inj hi,inj hj⟩
  · exact Or.inr ⟨inj hi,inj hj⟩

end
end Rainbow.SmallTrees
