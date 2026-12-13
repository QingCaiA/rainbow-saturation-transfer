import Rainbow.RowShares
import Rainbow.Paired

/-! An ordered pair of cliques. A left vertex and its row of
crossing edges share the primary colour used inside the left clique. -/
namespace Rainbow.Unequal
open Finset Cuts Book
variable {k b : ℕ}

private lemma later {a : ℕ} (x : Fin a) :
    price (fun z : Fin a => z) x + 1 ≤ a := by
  rw [star_price]
  have less : univ.filter (fun z => x < z) ⊆ univ.erase x :=
    fun z hz => mem_erase.mpr ⟨ne_of_gt (mem_filter.mp hz).2,mem_univ _⟩
  have n := Nat.add_le_add_right (card_le_card less) 1
  rw [card_erase_add_one (mem_univ _),card_univ,Fintype.card_fin] at n
  exact n

/-- Exact colour charges before relabelling the disjoint union. -/
theorem construct (hk : 1 ≤ k) (hb : 0 < b) (size : k ≤ b+1)
    (w : Money k) (sum : (∑ i, w i) = edges (k+b)) :
    ∃ (p s : Fin k → Fin k) (q : Fin b → Fin k) (f : Fin k → Fin b → Fin k),
      (∀ x y, f x y = p x ∨ f x y = s x) ∧
      ∀ i, mass (paint p (fun y : Fin b => y) q f) univ {i} = 2*w i := by
  let a := price (fun x : Fin k => x)
  let g := price (fun y : Fin b => y)
  let R := edges k + k*b
  have all : (∑ i, w i) = (∑ y, g y) + R := by
    unfold g R
    rw [sum,cross,total_price,Fintype.card_fin]
    omega
  have ok (Z : Finset (Fin b)) (_ : ∀ x ∈ Z, ∀ y, x < y → y ∈ Z)
      (z : Fin b) (_ : z ∈ Z) : k*g z ≤ (∑ u ∈ Z, g u) + R := by
    have lim : g z ≤ b := le_trans (Nat.le_succ _) (later z)
    have := Nat.mul_le_mul_left k lim
    unfold R
    omega
  obtain ⟨q,v,sv,cost⟩ := pay hk g w univ (fun _ _ _ _ => mem_univ _) all ok
  have total : (∑ i, v i) = ∑ x, (a x + b) := by
    unfold a
    rw [sv,sum_add_distrib,total_price,Fintype.card_fin,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
  have lim (x : Fin k) (_ : x ∈ univ) : a x ≤ b := by
    have : a x + 1 ≤ k := later x
    omega
  obtain ⟨p,s,f,cols,eq⟩ := rows hk hb a lim total (card_le_card (subset_univ _))
  refine ⟨p,s,q,f,cols,fun i => ?_⟩
  have pm : mass (paint p (fun y : Fin b => y) q f) univ {i} =
      2 * bill univ a p i + 2 * bill univ g q i +
        2 * (∑ x, ∑ y, if f x y = i then 1 else 0) := by
    convert paint_mass p (fun y : Fin b => y) q f i using 1
    unfold mass pairs
    congr 1
    ext e
    simp
  rw [pm,cost i,eq i]
  unfold bill
  ring

theorem transport {U V C : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [DecidableEq C] (e : V ≃ U) (c : U → U → C) (i : C) :
    mass (fun x y => c (e x) (e y)) univ {i} = mass c univ {i} := by
  apply card_bijective (Equiv.prodCongr e e) (Equiv.prodCongr e e).bijective
  rintro ⟨x,y⟩
  simp

end Rainbow.Unequal
