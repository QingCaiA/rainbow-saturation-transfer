import Rainbow.Families84

/-! Detect exactly when the global rate has a saturated witness, in
the class where the connection test has determined the global rate. -/
namespace Rainbow.Link84
open Finset Filter Canopy Hinge Graph Gluing
open scoped Classical
variable {W : Type*} [DecidableEq W] {S T : Finset W} {G H F : W → W → Prop} {a z : W}

def Hidden (S : Finset W) (H : W → W → Prop) (a : W) :=
  ∀ U ⊆ S, 5 ≤ U.card → Grown H a U → Bottleneck H U a

def Witness (S : Finset W) (H : W → W → Prop) :=
  ∃ T ⊆ S, 3 ≤ T.card ∧ ∃ F : W → W → Prop, ∃ _ : DecidableRel F,
    (∀ x ∈ T, ∀ y ∈ T, F x y → H x y) ∧ twiceEdges F T + 6 = 4*T.card ∧ FiveFourths T F

theorem incompatible (s : AllLocal S H) : ¬ Witness S H := by
  rintro ⟨T,sub,size,F,d,i,sat,f⟩
  rcases (s T sub size F i sat.ge).1 with ⟨_,h⟩|⟨_,h⟩
  · obtain ⟨_,N,P,n,p,lt⟩ := (high_loss f h 1).exists
    have := n.unique p
    omega
  exact separate f h

theorem converse [DecidableRel G] [DecidableRel H]
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬G x x)
    (ha : Grown G a S) (hs : ∀ x y, H x y → H y x) (hl : ∀ x, ¬H x x)
    (inc : ∀ x ∈ S, ∀ y ∈ S, H x y → G x y) (az : a ≠ z) (missing : ¬H a z)
    (test : Reject H S) :
    FiveFourths S H ∧ (AllLocal S H ↔ Hidden S H a) ∧ (Witness S H ↔ ¬ Hidden S H a) := by
  have order := transfer sym loop ha hs hl inc test
  have extract (no : ¬ Hidden S H a) : Witness S H := by
    unfold Hidden at no
    push_neg at no
    obtain ⟨U,sub,size,p,h⟩ := no
    have tree := ((rooted hs hl).mp p).1
    have b : Branching H U a := of_not_not fun n => h (bottleneck hs n)
    exact ⟨U,sub,by omega,H,inferInstance,fun _ _ _ _ e => e,
      (Cone.tree_count hs hl tree).2,matching hs hl tree p.apex b⟩
  have ok (h : Hidden S H a) : AllLocal S H := by
    apply all_local sym loop ha hs hl inc az missing order
    intro U sub _ p
    by_cases n : 5 ≤ U.card
    · exact h U sub n p
    left
    rintro ⟨x,y,u,v,r⟩
    have d := r.distinct
    simp at d
    have cnt : ({a,x,y,u,v} : Finset W).card = 5 := by
      simp [p.apex.1,r.first.2,r.second.2,r.third.2,r.last.2,
        d.1.1,d.1.2.1,d.1.2.2,d.2.1.1,d.2.1.2,d.2.2]
    exact n (cnt ▸ card_le_card (insert_subset p.apex.1 (insert_subset r.first.1
      (insert_subset r.second.1 (insert_subset r.third.1 (singleton_subset_iff.mpr r.last.1))))))
  exact ⟨order,⟨fun s => of_not_not (fun n => incompatible s (extract n)),ok⟩,
    ⟨fun w h => incompatible (ok h) w,extract⟩⟩

end Rainbow.Link84
