import Rainbow.Graph

/-!
The predicates Split and DegeneracyTwo are taken from the earlier
rainbow-degeneracy-two library (Nine and Four). All graphs are simple
undirected graphs on a finite subset of a possibly larger label type.
-/
namespace Rainbow.Graph
open Finset

def Split {W : Type*} [DecidableEq W] (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : Finset W, L ⊆ X ∧ ¬ HasCycle G L ∧ ¬ HasCycle G (X \ L) ∧
    ∀ x ∈ L, ∀ a ∈ X \ L, ∀ b ∈ X \ L, ∀ d ∈ X \ L,
      G x a → G x b → G x d → a = b ∨ a = d ∨ b = d

def DegeneracyTwo {W : Type*} (G : W → W → Prop) [DecidableRel G] (X : Finset W) :=
  (∀ T ⊆ X, T.Nonempty → ∃ x ∈ T, (T.filter (G x)).card ≤ 2) ∧
  ∃ T ⊆ X, T.Nonempty ∧ ∀ x ∈ T, 2 ≤ (T.filter (G x)).card

variable {W : Type*} [DecidableEq W]

/-- A vertex in each nonempty left subset can pay for at most one
remaining left edge and at most two remaining edges altogether. -/
def OrderedSplit (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : Finset W, L ⊆ X ∧ ¬ HasCycle G L ∧ ¬ HasCycle G (X \ L) ∧
    ∀ T ⊆ L, T.Nonempty → ∃ x ∈ T,
      (∀ a ∈ T, ∀ b ∈ T, G x a → G x b → a = b) ∧
      ∀ a ∈ T ∪ (X \ L), ∀ b ∈ T ∪ (X \ L), ∀ d ∈ T ∪ (X \ L),
        G x a → G x b → G x d → a = b ∨ a = d ∨ b = d

/-- At each vertex of a nonempty minimum-degree-two set there is
an extra triangle with both other vertices outside the set.
Extra triangles at different vertices may intersect. -/
def Decorated (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ S ⊆ X, S.Nonempty ∧ ∀ x ∈ S,
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G x a ∧ G x b) ∧
    ∃ u ∈ X \ S, ∃ v ∈ X \ S, u ≠ v ∧ G x u ∧ G x v ∧ G u v

end Rainbow.Graph
