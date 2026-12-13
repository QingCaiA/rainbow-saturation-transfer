import Rainbow.Decision

/-! A cone in a 2-degenerate graph can be completed without changing
its vertex set. At maximum edge count the completion is exact. -/
namespace Rainbow.Hinge
open Finset Canopy SmallTrees Graph Filter
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {G H : W → W → Prop}
  {S T : Finset W} {a x : W}

def AtMostTwo (G : W → W → Prop) [DecidableRel G] (S : Finset W) :=
  ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (T.filter (G x)).card ≤ 2

lemma congr_grown (p : Grown G a S) (h : ∀ i ∈ S, ∀ j ∈ S, G i j ↔ H i j) :
    Grown H a S := by
  induction p with
  | start b ne e => exact .start b ne ((h _ (by simp) _ (by simp)).mp e)
  | add b u prev hb ne fresh adj ih =>
    refine .add b u (ih (fun i hi j hj =>
      h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))) hb ne fresh ?_
    intro v hv
    exact (h v (mem_insert_of_mem hv) u (mem_insert_self ..)).symm.trans (adj v hv)

private lemma other (ha : a ∈ S) (n : 2 ≤ S.card) : ∃ v ∈ S, a ≠ v := by
  have h : 0 < (S.erase a).card := by rw [card_erase_of_mem ha];omega
  obtain ⟨v,hv⟩ := card_pos.mp h
  exact ⟨v,(mem_erase.mp hv).2,(mem_erase.mp hv).1.symm⟩

variable [DecidableRel G]

private lemma leaf (loop : ∀ x, ¬ G x x) (deg : AtMostTwo G S)
    (ap : Apex G S a) (size : 3 ≤ S.card) :
    ∃ x ∈ S, a ≠ x ∧ (S.filter (G x)).card ≤ 2 := by
  obtain ⟨x,hx,small⟩ := deg _ Subset.rfl ⟨a,ap.1⟩
  by_cases e : a = x
  · subst x
    obtain ⟨v,hv,av⟩ := other ap.1 (by omega)
    have low : S.erase a ⊆ S.filter (G a) := fun u h =>
      mem_filter.mpr ⟨(mem_erase.mp h).2,ap.2 _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm⟩
    have up : S.filter (G v) ⊆ S.erase v := by
      intro u h
      obtain ⟨hu,vu⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨fun e => loop _ (e ▸ vu),hu⟩
    refine ⟨v,hv,av,(card_le_card up).trans ?_⟩
    rw [card_erase_of_mem hv,← card_erase_of_mem ap.1]
    exact (card_le_card low).trans small
  exact ⟨x,hx,e,small⟩

theorem completion (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (deg : AtMostTwo G S) (ap : Apex G S a) (size : 2 ≤ S.card) :
    ∃ H, (∀ i j, H i j → H j i) ∧ (∀ i, ¬ H i i) ∧ Grown H a S ∧
      ∀ i ∈ S, ∀ j ∈ S, G i j → H i j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases n : S.card = 2
    · obtain ⟨v,hv,av⟩ := other ap.1 size
      have eq : {a,v} = S := eq_of_subset_of_card_le
        (insert_subset ap.1 (singleton_subset_iff.mpr hv)) (by rw [card_pair av,n])
      refine ⟨G,sym,loop,?_,fun _ _ _ _ h => h⟩
      rw [← eq]
      exact .start v av (ap.2 _ hv av)
    obtain ⟨x,hx,ax,sm⟩ := leaf loop deg ap (by omega)
    let T := S.erase x
    have st : T ⊆ S := erase_subset ..
    have nx : x ∉ T := by simp [T]
    have at' : a ∈ T := mem_erase.mpr ⟨ax,ap.1⟩
    have nt : 2 ≤ T.card := by unfold T;rw [card_erase_of_mem hx];omega
    have dt : AtMostTwo G T := fun U h => deg U (h.trans st)
    have root : Apex G T a := ⟨at',fun v hv => ap.2 v (st hv)⟩
    obtain ⟨H,hs,hl,p,old⟩ := ih T (erase_ssubset hx) dt root nt
    let Y := (S.filter (G x)).erase a
    have small : Y.card ≤ 1 := by
      have ha : a ∈ S.filter (G x) := mem_filter.mpr ⟨ap.1,sym _ _ (ap.2 _ hx ax)⟩
      unfold Y
      rw [card_erase_of_mem ha]
      omega
    have pick : ∃ b ∈ T, a ≠ b ∧ ∀ u ∈ Y, u=b := by
      rcases Y.eq_empty_or_nonempty with h|⟨b,hb⟩
      · obtain ⟨v,hv,av⟩ := other at' nt
        exact ⟨v,hv,av,by simp [h]⟩
      obtain ⟨ba,h⟩ := mem_erase.mp hb
      obtain ⟨bs,xb⟩ := mem_filter.mp h
      exact ⟨b,mem_erase.mpr ⟨fun e => loop _ (e ▸ xb),bs⟩,ba.symm,
        fun u hu => card_le_one.mp small u hu b hb⟩
    obtain ⟨b,hb,ab,only⟩ := pick
    let J (u v : W) := (u ≠ x ∧ v ≠ x ∧ H u v) ∨
      (u=x ∧ (v=a ∨ v=b)) ∨ (v=x ∧ (u=a ∨ u=b))
    have js (u v) : J u v → J v u := by
      rintro (⟨l,r,t⟩|t|t)
      · exact .inl ⟨r,l,hs _ _ t⟩
      · exact .inr (.inr t)
      exact .inr (.inl t)
    have bx := (mem_erase.mp hb).1
    have jl (u) : ¬ J u u := by
      rintro (⟨_,_,t⟩|⟨rfl,h|h⟩|⟨rfl,h|h⟩)
      · exact hl _ t
      · exact ax h.symm
      · exact bx h.symm
      · exact ax h.symm
      exact bx h.symm
    have q : Grown J a T := congr_grown p (fun i hi j hj => by
      simp [J,(mem_erase.mp hi).1,(mem_erase.mp hj).1])
    refine ⟨J,js,jl,?_,?_⟩
    · rw [← insert_erase hx]
      exact .add b x q hb ab nx (fun v hv => by simp [J,(mem_erase.mp hv).1])
    have new (v) (hv : v ∈ S) (edge : G x v) : J x v := by
      refine .inr (.inl ⟨rfl,or_iff_not_imp_left.mpr ?_⟩)
      exact fun va => only _ (mem_erase.mpr ⟨va,mem_filter.mpr ⟨hv,edge⟩⟩)
    intro i hi j hj ij
    by_cases ix : i = x
    · subst i; exact new _ hj ij
    by_cases jx : j = x
    · subst j; exact js _ _ (new _ hi (sym _ _ ij))
    exact .inl ⟨ix,jx,old _ (mem_erase.mpr ⟨ix,hi⟩) _ (mem_erase.mpr ⟨jx,hj⟩) ij⟩

end Rainbow.Hinge
