import Rainbow.Recognition

/-! Two arbitrary leaf counts, and the two short path cones in path order. -/
namespace Rainbow.Hinge
open Canopy Gluing Finset SmallTrees

def broom (s : ℕ) := cone (fun i => if i ≤ 4 then i-1 else if i < 5+s then 1 else 4)

theorem double_broom (s t : ℕ) :
    TwoTree (broom s) (range (5+s+t)) ∧ Apex (broom s) (range (5+s+t)) 0 ∧
    Handle (broom s) (range (5+s+t)) 0 ∧ Middle (range (5+s+t)) (broom s) := by
  let p := fun i : ℕ => if i ≤ 4 then i-1 else if i < 5+s then 1 else 4
  obtain ⟨sym,loop⟩ := simple p
  have base : Grown (broom s) 0 (range (5+s+t)) := by
    rw [show 5+s+t = (4+s+t)+1 by omega]
    apply grow (by omega)
    intro i hi _
    split
    · omega
    split <;> omega
  obtain ⟨tree,ap⟩ := (rooted sym loop).mp base
  have low (i j : ℕ) (alt : (i=2 ∧ j=3) ∨ (i=3 ∧ j=2)) :
      Low (broom s) (range (5+s+t)) 0 i j := by
    intro _ u v hu hv e f n m
    simp only [BaseVertex,mem_range,broom,cone] at hu hv e f
    split_ifs at e f <;> omega
  have h : Handle (broom s) (range (5+s+t)) 0 := by
    refine ⟨1,2,3,4,?_,by simp [broom,cone],low _ _ (by simp),low _ _ (by simp),?_⟩
    · constructor <;> simp [BaseVertex,broom,cone] <;> omega
    intro x hx n1 n2 n3 n4
    simp only [BaseVertex,mem_range] at hx
    have gt : 4 < x := by omega
    by_cases a : x < 5+s
    · refine ⟨1,.inl rfl,by simp [broom,cone,(not_le.mpr gt),a];omega,?_⟩
      intro z hz f
      simp only [BaseVertex,mem_range,broom,cone,if_neg (not_le.mpr gt),if_pos a] at hz f
      split_ifs at f <;> omega
    refine ⟨4,.inr rfl,by simp [broom,cone,(not_le.mpr gt),a];omega,?_⟩
    intro z hz f
    simp only [BaseVertex,mem_range,broom,cone,if_neg (not_le.mpr gt),if_neg a] at hz f
    split_ifs at f <;> omega
  exact ⟨tree,ap,h,handle_order sym loop tree (by simp;omega) ap h⟩

theorem short_fans (m : ℕ) (lo : 4 ≤ m) (hi : m ≤ 6) :
    TwoTree pathFan (range (m+1)) ∧ Apex pathFan (range (m+1)) 0 ∧
      Middle (range (m+1)) pathFan := by
  obtain ⟨sym,loop⟩ := simple (fun i => i-1)
  have base : Grown pathFan 0 (range (m+1)) := grow (by omega) (by intros;omega)
  obtain ⟨tree,ap⟩ := (rooted sym loop).mp base
  refine ⟨tree,ap,handle_order sym loop tree (by simp;omega) ap ?_⟩
  have low (i j : ℕ) (near : i+1=j ∨ j+1=i) :
      Low pathFan (range (m+1)) 0 i j := by
    intro hii u v hu hv e f n r
    simp only [BaseVertex,mem_range,pathFan,cone] at hii hu hv e f
    omega
  let w := if m=4 then 1 else 2
  have ww : (m=4 ∧ w=1) ∨ (5 ≤ m ∧ w=2) := by unfold w;split <;> omega
  refine ⟨w,w+1,w+2,w+3,?_,?_,low _ _ (by omega),low _ _ (by omega),?_⟩
  · constructor <;> simp [BaseVertex,pathFan,cone] <;> omega
  · simp only [pathFan,cone]
    omega
  intro x hx e f g h
  simp only [BaseVertex,mem_range] at hx
  rcases (show x=1 ∨ x=6 by omega) with rfl|rfl
  · refine ⟨w,.inl rfl,by simp only [pathFan,cone];omega,?_⟩
    intro z hz l
    simp only [BaseVertex,mem_range,pathFan,cone] at hz l
    omega
  refine ⟨w+3,.inr rfl,by simp only [pathFan,cone];omega,?_⟩
  intro z hz l
  simp only [BaseVertex,mem_range,pathFan,cone] at hz l
  omega

end Rainbow.Hinge
