import Rainbow.BookGraph
/-! Greedy packing gives short covers on all spines. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

lemma extend {f : Fin t → V} (p : ∀ i, Page c x y (f i))
    (d : ∀ i j, i ≠ j → Disjoint (inks c x y (f i)) (inks c x y (f j)))
    (u : Page c x y v) (g : ∀ i, Disjoint (inks c x y v) (inks c x y (f i))) :
    Pack c x y (t+1) := by
  let k : Fin (t+1) → V := Fin.cases v f
  refine ⟨k,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact u
    | succ j => simpa [k] using p j
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun h => (h rfl).elim
  · rename_i j; intro _; simpa [k] using g j
  · rename_i i; intro _; simpa [k] using (g i).symm
  · rename_i i j
    intro h
    simpa [k] using d i j (fun eq => h (congrArg Fin.succ eq))

lemma transversal (bad : ¬ Pack c x y t) :
    ∃ L : Finset C, L.card ≤ 2*(t-1) ∧ ∀ v, Page c x y v → c x v ∈ L ∨ c y v ∈ L := by
  induction t with
  | zero => exact (bad ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩).elim
  | succ t ih =>
    by_cases h : Pack c x y t
    · obtain ⟨f,p,d⟩ := h
      let F := fun i => inks c x y (f i)
      refine ⟨univ.biUnion F,?_,?_⟩
      · apply le_trans (card_biUnion_le_card_mul univ F 2 (fun i _ => by
          simp [F,inks,(p i).diff]))
        simp [mul_comm]
      · intro v hv
        by_contra! n'
        apply bad
        refine extend p d hv (fun i => disjoint_left.mpr ?_)
        intro a ha e
        have u : a ∈ univ.biUnion F := mem_biUnion.mpr ⟨i,mem_univ _,e⟩
        simp only [inks,mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact n'.1 u
        · exact n'.2 u
    obtain ⟨L,b',g⟩ := ih h
    exact ⟨L,by omega,g⟩

variable [Fintype V]
theorem spine_cover (sc : ∀ x y, c x y = c y x) (bad : ¬ Graph.Copy c univ (adj t))
    (S : Finset V) : Nonempty (Cover c S (2*(t-1)+1)) := by
  have ex (x y : V) : ∃ L : Finset C, L.card ≤ 2*(t-1)+1 ∧
      ∀ v, x ≠ v → y ≠ v → c x v = c y v ∨ c x v ∈ L ∨ c y v ∈ L := by
    by_cases h : x = y
    · exact ⟨∅,by simp,fun v _ _ => Or.inl (by rw [h])⟩
    obtain ⟨L,s',g⟩ := transversal (fun p : Pack c x y t => bad (from_pack sc h p))
    refine ⟨insert (c x y) L,(card_insert_le _ _).trans (by omega),?_⟩
    intro v xv yv
    by_contra! u
    simp only [mem_insert,not_or] at u
    exact (g v ⟨xv,yv,u.1,u.2.1.1,u.2.2.1⟩).elim u.2.1.2 u.2.2.2
  choose L h using ex
  exact ⟨L,fun x _ y _ => (h x y).1,fun x _ y _ v _ => (h x y).2 v⟩

theorem crossing (sc : ∀ x y, c x y = c y x) (bad : ¬ Graph.Copy c univ (adj 2))
    (S : Finset V) : Intersect c S := by
  intro x _ y _ v _ w _ xv yv xw yw dv lv rv dw lw rw'
  have xy : x ≠ y := by rintro rfl; exact dv rfl
  by_contra! ne
  apply bad
  apply from_pack sc xy
  refine extend (t := 1) (f := fun _ => w) (fun _ => ⟨xw,yw,dw,lw,rw'⟩)
    (fun i j h => (h (Subsingleton.elim i j)).elim) ⟨xv,yv,dv,lv,rv⟩ (fun _ => ?_)
  exact disjoint_left.mpr (by
    intro k hk he
    simp only [inks,mem_insert,mem_singleton] at hk he
    rcases hk with rfl|rfl <;> rcases he with h|h
    · exact ne.1 h
    · exact ne.2.1 h
    · exact ne.2.2.1 h
    · exact ne.2.2.2 h)
end Rainbow.Book
