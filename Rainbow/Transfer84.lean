import Rainbow.Propagation84
import Rainbow.Local84

/-! One quota realization excludes all the obstructions simultaneously. -/
namespace Rainbow.Link84
open Finset Filter Canopy Hinge Graph
variable {W : Type*} {S T : Finset W} {G H : W → W → Prop} {a z : W} {k n : ℕ}

def Reject (H : W → W → Prop) (S : Finset W) :=
  ∃ a ∈ S, (∃ z ∈ S, a ≠ z ∧ ¬ H a z ∧ Test H S a z) ∨ Conflict H S a

theorem exclude {V C : Type*} [Fintype V] {c : V → V → C}
    (sc : ∀ x y, c x y = c y x) (h : Layered c univ)
    (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬ H x x)
    (test : Reject H S) : ¬ Graph.Copy c S H := by
  classical
  rintro ⟨f,inj,r⟩
  let d (x y) := c (f x) (f y)
  obtain ⟨m⟩ := map_layers (f := d) h f (fun _ _ => mem_univ _) inj (fun _ _ _ _ => rfl)
  obtain ⟨a,ha,t⟩ := test
  have mk (z) (hz : z ∈ S) (az : a ≠ z) (no : ¬ H a z) : View H S a z d :=
    ⟨m,r,hs,hl,fun _ _ => sc _ _,ha,hz,no,az⟩
  rcases t with ⟨z,hz,az,no,u⟩|⟨z,x,y,p,q,s,ne,zx,zy⟩
  · exact (mk z hz az no).no_test u
  let l := mk z p.1 p.2.1 p.2.2.1
  exact fork l.rainbow p.1 q.1 s.1 zx zy ne
    ((l.heavy_edge p q zx).trans (l.heavy_edge p s zy).symm)

theorem simultaneous (hk : 65536 ≤ k) (hn : multiplier * rate k ≤ n)
    (w : Fin k → ℕ) (hw : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (A : Type*) (X : Finset A) (H : A → A → Prop),
        (∀ x y, H x y → H y x) → (∀ x, ¬ H x x) → Reject H X → ¬ Graph.Copy c X H := by
  obtain ⟨c,sc,m,lay⟩ := construct hk hn w hw
  exact ⟨c,⟨sc,m⟩,fun _ _ _ => exclude sc lay⟩

theorem upper (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬ H x x)
    (test : Reject H S) (hk : 65536 ≤ k) :
    Graph.Universal S H k ⌈multiplier * rate k⌉₊ := by
  intro n hn w hw
  obtain ⟨c,⟨sc,m⟩,pr⟩ := simultaneous (n := n) hk
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
  exact ⟨c,sc,m,pr W S H hs hl test⟩

variable [DecidableEq W]

theorem transfer (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (grown : Grown G a S) (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬ H x x)
    (inc : ∀ x ∈ S, ∀ y ∈ S, H x y → G x y) (test : Reject H S) : FiveFourths S H := by
  classical
  obtain ⟨tree,ap⟩ := (rooted sym loop).mp grown
  obtain ⟨L,pos,low⟩ := lower sym loop tree ap
  refine ⟨L,pos,?_⟩
  filter_upwards [low,eventually_ge_atTop 65536] with k lo hk
  have up := upper hs hl test hk
  have ex : ∃ N, Graph.Universal S H k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,lo _ ?_,?_⟩
  · intro n hn w hw
    obtain ⟨c,sc,m,no⟩ := Nat.find_spec ex n hn w hw
    exact ⟨c,sc,m,fun hit => no (Hinge.transfer Subset.rfl inc hit)⟩
  have one : 1 ≤ rate k :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  have h : (Nat.find ex:ℝ) ≤ ↑⌈multiplier*rate k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ multiplier*rate k)
  push_cast
  linarith only [h,ht,one]

/-- Strict loss in the actual least starting orders. -/
theorem drop (f : FiveFourths S H) (g : Gluing.Middle T G) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ N P : ℕ, IsLeast {n | Graph.Universal S H k n} N ∧
      IsLeast {n | Graph.Universal T G k n} P ∧ M*N < P := by
  obtain ⟨L,pos,h⟩ := g
  filter_upwards [gap f (L*M),h] with k s t
  obtain ⟨N,mn,_,up⟩ := s
  obtain ⟨P,mp,lo,_⟩ := t
  refine ⟨N,P,mn,mp,?_⟩
  have h' := up.trans ((div_lt_iff₀ (by exact_mod_cast pos : (0:ℝ) < L)).mp lo)
  rw [Nat.cast_mul,mul_assoc,mul_comm (P:ℝ)] at h'
  exact_mod_cast lt_of_mul_lt_mul_left h' (by positivity)

end Rainbow.Link84
