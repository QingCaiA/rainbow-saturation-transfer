import Rainbow.OrdersIff

/-! Two local tests. All the specified edges are required, additional edges are allowed. -/
namespace Rainbow.Link84
open Finset Canopy Hinge
variable {W : Type*}

def cut (G : W → W → Prop) (a z x y : W) := G x y ∧ ¬ ((x=a ∧ y=z) ∨ (x=z ∧ y=a))

def Spoke (G : W → W → Prop) (S : Finset W) (a x : W) := x ∈ S ∧ G a x

def Pair (G : W → W → Prop) (S : Finset W) (a z x u v : W) :=
  Spoke G S a x ∧ Spoke G S a u ∧ Spoke G S a v ∧ G z x ∧ G x u ∧ G x v

def Long (G : W → W → Prop) (S : Finset W) (a z x u v p q : W) :=
  Pair G S a z x u v ∧ Spoke G S a p ∧ Spoke G S a q ∧ G u p ∧ G v q

def Test (G : W → W → Prop) (S : Finset W) (a z : W) :=
  (∃ x u v y i j w b d, [x,u,v,y,i,j,w,b,d].Nodup ∧ Pair G S a z x u v ∧
    Pair G S a z y i j ∧ Pair G S a z w b d) ∨
  (∃ x u v p q y i j r s, [x,u,v,p,q,y,i,j,r,s].Nodup ∧
    Long G S a z x u v p q ∧ Long G S a z y i j r s)

end Rainbow.Link84
