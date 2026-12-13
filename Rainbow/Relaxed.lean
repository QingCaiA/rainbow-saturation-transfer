import Rainbow.Spines

/-! All three lists have variable width, including the two incident lists. -/
open Finset
namespace Rainbow.Gem

structure Relaxed {V C : Type*} (c : V → V → C) (S : Finset V) (q : ℕ) where
  L : V → V → Finset C
  J : V → V → Finset C
  size : ∀ x ∈ S, ∀ y ∈ S, (L x y).card ≤ q
  shortJ : ∀ x ∈ S, ∀ z ∈ S, (J x z).card ≤ q
  hit : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → y ≠ z →
    c x z = c y z ∨ c x z ∈ L x y ∨ c y z ∈ L x y ∨
      (c x y ∈ J x z ∧ c x y ∈ J y z)

end Rainbow.Gem
