import Rainbow.Forcing
import Rainbow.SmallTrees

/-! All 2-trees without a universal vertex, as in rainbow-cone-obstruction. -/
namespace Rainbow.Cone
open Graph SmallTrees Finset Filter
variable {W : Type*} [DecidableEq W] {X : Finset W} {G : W → W → Prop}
    [DecidableRel G]

theorem tree_count (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G X) :
    2 ≤ X.card ∧ twiceEdges G X + 6 = 4*X.card := by
  induction tree with
  | edge x y ne base =>
    have xy := (base x (by simp) y (by simp)).mpr ne
    rw [card_pair ne,edge_insert sym loop (by simpa using ne : x ∉ ({y} : Finset W))]
    simp only [twiceEdges,card_filter,sum_singleton,loop,if_false,xy,if_true]
    decide
  | @step S x y z prev hx hy xy fresh _ out _ ih =>
    have ne : x ≠ y := fun e => loop y (e ▸ xy)
    have two : S.filter (G z) = {x,y} := by
      ext i
      simp only [mem_filter,mem_insert,mem_singleton]
      exact ⟨fun h => (out _ h.1).mp h.2,fun h => by
        have m : i ∈ S := h.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
        exact ⟨m,(out _ m).mpr h⟩⟩
    rw [edge_insert sym loop fresh,two,card_pair ne,card_insert_of_not_mem fresh]
    omega

theorem tree_linear (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (tree : TwoTree G X) (no : ¬ ∃ u, Centre X G u) : Linear X G := by
  obtain ⟨n,count⟩ := tree_count sym loop tree
  exact noncone sym loop Subset.rfl n count.ge no

end Rainbow.Cone
