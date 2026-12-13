import Rainbow.Reduction

/-! Explicit infinite families and strict separation. -/
namespace Rainbow.Canopy
open SmallTrees Finset Filter
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {S : Finset W} {G : W → W → Prop} {a i j b d : W}


theorem degeneracy [DecidableRel G] (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (tree : TwoTree G S) (size : 3 ≤ S.card) :
    Graph.DegeneracyTwo G S := by
  constructor
  · clear size
    induction tree with
    | edge x y ne _ =>
      intro T h n
      obtain ⟨u,hu⟩ := n
      exact ⟨u,hu,(card_filter_le ..).trans ((card_le_card h).trans_eq (card_pair ne))⟩
    | @step X x y z _ _ _ _ _ _ out _ ih =>
      intro T h n
      by_cases zt : z ∈ T
      · have e : T.filter (G z) ⊆ {x,y} := by
          intro u hu
          obtain ⟨tu,zu⟩ := mem_filter.mp hu
          have xu := (mem_insert.mp (h tu)).resolve_left (show u ≠ z from fun eq => loop z (eq ▸ zu))
          simpa using (out _ xu).mp zu
        exact ⟨z,zt,(card_le_card e).trans ((card_insert_le ..).trans (by simp))⟩
      exact ih T (fun u hu => (mem_insert.mp (h hu)).resolve_left
        (fun e => zt (e ▸ hu))) n
  cases tree with
  | edge x y ne _ => simp [ne] at size
  | @step X x y z _ hx hy xy fresh _ out _ =>
    have zx := (out x hx).mpr (.inl rfl)
    have zy := (out y hy).mpr (.inr rfl)
    have a : x ≠ y := fun e => loop y (e ▸ xy)
    have b : z ≠ x := fun e => fresh (e.symm ▸ hx)
    have d : z ≠ y := fun e => fresh (e.symm ▸ hy)
    refine ⟨{z,x,y},insert_subset_insert z (insert_subset hx (singleton_subset_iff.mpr hy)),by simp,?_⟩
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;>
      simp [filter_insert,loop,zx,zy,xy,sym _ _ zx,sym _ _ zy,sym _ _ xy,a,b,d] <;> exact ⟨y,mem_filter.mpr ⟨by simp,by assumption⟩⟩

/-- Vertex 0 is the apex. Each new positive index joins 0 and its parent. -/
def cone (parent : ℕ → ℕ) (x y : ℕ) :=
  x ≠ y ∧ (x = 0 ∨ y = 0 ∨ (x < y ∧ parent y = x) ∨ (y < x ∧ parent x = y))

theorem simple (p : ℕ → ℕ) : (∀ x y, cone p x y → cone p y x) ∧ ∀ x, ¬ cone p x x := by
  unfold cone
  constructor
  · intro x y h
    exact ⟨h.1.symm,by omega⟩
  simp

theorem grow {p : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ok : ∀ i, 2 ≤ i → i ≤ n → 1 ≤ p i ∧ p i < i) :
    Grown (cone p) 0 (range (n+1)) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [show range (1+1) = {0,1} by decide]
    exact .start 1 (by decide) ⟨by decide,.inl rfl⟩
  | succ n le ih =>
    obtain ⟨a,b⟩ := ok (n+1) (by omega) le_rfl
    rw [range_add_one]
    refine .add (p (n+1)) _ (ih (fun i hi ni => ok _ hi (by omega)))
      (mem_range.mpr b) (by omega) (by simp) ?_
    intro v hv
    have := mem_range.mp hv
    unfold cone
    omega

def pathFan := cone (fun i => i-1)

theorem long_path (n : ℕ) (size : 7 ≤ n) :
    TwoTree pathFan (range (n+1)) ∧ Apex pathFan (range (n+1)) 0 ∧
    Scattered pathFan (range (n+1)) 0 ∧ FiveFourths (range (n+1)) pathFan := by
  obtain ⟨sym,loop⟩ := simple (fun i => i-1)
  have p : Grown pathFan 0 (range (n+1)) := grow (by omega) (by intros;omega)
  obtain ⟨tree,ap⟩ := (rooted sym loop).mp p
  have h : Scattered pathFan (range (n+1)) 0 := by
    have left : Four pathFan (range (n+1)) 0 1 2 3 4 := by
      constructor <;> simp [BaseVertex,pathFan,cone] <;> omega
    have right : Four pathFan (range (n+1)) 0 4 5 6 7 := by
      constructor <;> simp [BaseVertex,pathFan,cone] <;> omega
    intro i j
    by_cases e : i+j ≤ 7
    · exact ⟨_,_,_,_,right,by unfold Miss;omega,by unfold Miss;omega,by unfold Miss;omega⟩
    exact ⟨_,_,_,_,left,by unfold Miss;omega,by unfold Miss;omega,by unfold Miss;omega⟩
  exact ⟨tree,ap,h,matching sym loop tree ap (broaden h)⟩

/-- A and B are the two paths through the same central edge. -/
theorem two_forks (sym : ∀ x y, G x y → G y x) {x y z w : W}
    (A : Four G S a x i j y) (B : Four G S a z i j w) (nd : [x,i,j,y,z,w].Nodup) :
    Branching G S a := by
  simp at nd
  intro u v l r
  have no : ¬ Low G S a i j := fun h =>
    nd.1.2.2.2.1 (h A.second x z A.first B.first (sym _ _ A.e) (sym _ _ B.e)
      nd.1.2.1 (Ne.symm nd.2.2.1.2.1))
  have mid : Miss u v i j := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact no l
    exact no r
  by_cases h : Miss u v x i ∧ Miss u v j y
  · exact ⟨_,_,_,_,A,h.1,mid,h.2⟩
  refine ⟨_,_,_,_,B,?_,mid,?_⟩ <;>
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> apply h <;>
    simp [Miss,nd.1.1,nd.1.2.1,nd.1.2.2.1,nd.1.2.2.2.1,nd.1.2.2.2.2,
      nd.2.1.1,nd.2.1.2.1,nd.2.1.2.2.1,nd.2.1.2.2.2,nd.2.2.1.1,nd.2.2.1.2.1,
      nd.2.2.1.2.2,nd.2.2.2.1.1,nd.2.2.2.1.2,nd.2.2.2.2,eq_comm]

/-- 3,4 attach to 1 and 5,6 to 2. Then s further leaves attach to 1
and the remaining t leaves to 2. -/
def twin (s : ℕ) := cone (fun i => if i ≤ 4 ∨ (7 ≤ i ∧ i < 7+s) then 1 else 2)

theorem double_star (s t : ℕ) :
    TwoTree (twin s) (range (7+s+t)) ∧ Apex (twin s) (range (7+s+t)) 0 ∧
    Branching (twin s) (range (7+s+t)) 0 ∧ FiveFourths (range (7+s+t)) (twin s) := by
  let p := fun i => if i ≤ 4 ∨ (7 ≤ i ∧ i < 7+s) then 1 else 2
  obtain ⟨sym,loop⟩ := simple p
  have tree' : Grown (twin s) 0 (range (7+s+t)) := by
    rw [show 7+s+t = (6+s+t)+1 by omega]
    apply grow (by omega)
    intro i hi _
    split <;> omega
  obtain ⟨tree,ap⟩ := (rooted sym loop).mp tree'
  have A : Four (twin s) (range (7+s+t)) 0 3 1 2 5 := by
    constructor <;> simp [BaseVertex,twin,cone] <;> omega
  have B : Four (twin s) (range (7+s+t)) 0 4 1 2 6 := by
    constructor <;> simp [BaseVertex,twin,cone] <;> omega
  have h := two_forks sym A B (by decide)
  exact ⟨tree,ap,h,matching sym loop tree ap h⟩

theorem fourth_order (n : ℕ) (size : 7 ≤ n) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {m | Graph.Universal (range (n+1)) pathFan k m} N ∧
      M*k < N ∧ (M:ℝ)*N < cubeScale k := gap (long_path n size).2.2.2 M

end Rainbow.Canopy
