import Rainbow.Mosaic

/-! Pay for one common colour per block first, then for each exterior
star in increasing block order. The remaining rectangular area is exact. -/
open Finset
namespace Rainbow.Canopy
open Book Cuts
variable {g h t k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private lemma total_fee (g : ℕ) :
    (∑ x : Fin g × X, fee x) = edges g * Fintype.card X * Fintype.card X := by
  have part (i : Fin g) (x : X) : fee (i,x) =
      price (fun z : Fin g => z) i * Fintype.card X := by
    rw [star_price,fee,card_filter,Fintype.sum_prod_type,card_filter,sum_mul]
    apply sum_congr rfl
    intro j _
    by_cases a : i < j <;> simp [a]
  rw [Fintype.sum_prod_type]
  simp_rw [part,sum_const,card_univ,smul_eq_mul]
  rw [← mul_sum,← sum_mul,total_price,Fintype.card_fin]
  ring

private lemma suffix (Z : Finset (Fin g × X)) :
    Z.card * Z.card ≤ 2*(∑ x ∈ Z, fee x) + Z.card * Fintype.card X := by
  let r (x y : Fin g × X) := x.1 < y.1
  have one (x : Fin g × X) (_ : x ∈ Z) :
      Z.card ≤ count Z (r x) + count Z (fun y => r y x) + Fintype.card X := by
    have a : (univ.image (fun z : X => (x.1,z))).card ≤ Fintype.card X :=
      card_image_le.trans (by simp)
    apply le_trans _ (Nat.add_le_add (card_union_le _ _) a)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    rintro ⟨i,y⟩ hy
    rcases lt_trichotomy x.1 i with l|e|l
    · exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨hy,l⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_univ _,by rw [e]⟩)
    exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨hy,l⟩))
  have ub (x) (_ : x ∈ Z) : count Z (r x) ≤ fee x :=
    card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_sel.mp hy).2⟩
  have a := below Z _ one
  rw [sum_add_distrib,sum_add_distrib,← swap_count Z Z r,sum_const,smul_eq_mul] at a
  linarith only [a,sum_le_sum ub]

private lemma outside {K M : ℕ} (hk : 1 ≤ k) (d : X → ℕ) (cap : ∀ x, d x ≤ K) (h : Fintype.card X ≤ K) (b : k ≤ K)
    (cash : (8*K)*K ≤ M) (w : Money k)
    (sum : (∑ j,w j) = (∑ x : Fin g × X, (fee x+d x.2))+M) :
    ∃ (p : Fin g × X → Fin k) (u : Money k), (∑ j,u j) = M ∧
      ∀ i, w i = bill univ (fun x => fee x+d x.2) p i + u i := by
  let e := Fintype.equivFin X
  let key (x : Fin g × X) := x.1.val*Fintype.card X + (e x.2).val
  have lt {x y : Fin g × X} (a : x.1 < y.1) : key x < key y := by
    have u := Nat.mul_le_mul_right (Fintype.card X) (show x.1.val+1 ≤ y.1.val from a)
    rw [Nat.succ_mul] at u
    dsimp [key]
    omega
  have inj : Function.Injective key := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    rcases lt_trichotomy i j with l|rfl|l
    · exact (ne_of_lt (lt (x := (i,x)) (y := (j,y)) l) eq).elim
    · dsimp [key] at eq
      exact Prod.ext rfl (e.injective (Fin.ext (Nat.add_left_cancel eq)))
    exact (ne_of_lt (lt (x := (j,y)) (y := (i,x)) l) eq.symm).elim
  letI : LinearOrder (Fin g × X) := LinearOrder.lift' key inj
  apply pay hk (fun x => fee x+d x.2) w univ (by simp) sum
  intro Z up x hx
  have bound : fee x ≤ Z.card := card_le_card
    fun y hy => up x hx y (lt (mem_filter.mp hy).2)
  have mx := Nat.mul_le_mul b (Nat.add_le_add bound (cap x.2))
  rw [sum_add_distrib]
  by_cases sm : Z.card ≤ 4*K
  · linarith only [mx,Nat.mul_le_mul_left K sm,cash,Nat.zero_le (K*K),
      Nat.zero_le (∑ y ∈ Z, fee y),Nat.zero_le (∑ y ∈ Z, d y.2)]
  have h' := suffix Z
  have z := Nat.mul_le_mul_left Z.card h
  have y := Nat.mul_le_mul_right Z.card (le_of_not_ge sm)
  linarith only [h',z,y,mx,cash,Nat.zero_le (Z.card*K),Nat.zero_le (K*K),Nat.zero_le (∑ y ∈ Z, d y.2)]

abbrev Space (g h : ℕ) := Fin g × Slot h

lemma space_size (g h : ℕ) : Fintype.card (Space g h) = g*(3*h) := by
  rw [Fintype.card_prod,Fintype.card_fin,slot_size]

private lemma bill_total :
    edges (Fintype.card (Space g h)) = (∑ _i : Fin g, edges (2*h)) +
      ((∑ x : Space g h, (fee x + extra x.2)) + g*(h*h)) := by
  rw [space_size,sum_add_distrib,total_fee,slot_size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  linarith only [twice (g*(3*h)),congrArg (fun z => z*(3*h)*(3*h)) (twice g),
    congrArg (fun z => g*z) (twice (3*h)),congrArg (fun z => g*z) (whole h),congrArg (fun z => g*z) (split_fixed h)]

private lemma money (hk : 1 ≤ k) (ht : 16 ≤ t) (big : 64*k ≤ t^4) (w : Money k)
    (sum : (∑ j,w j) = edges (Fintype.card (Space (t^2) (t^3)))) :
    ∃ (m : Fin (t^2) → Fin k) (p : Space (t^2) (t^3) → Fin k) (u : Money k),
      (∑ j,u j) = t^2*(t^3*t^3) ∧
      ∀ j, w j = bill univ (fun _ => edges (2*t^3)) m j + (bill univ (fun x => fee x+extra x.2) p j + u j) := by
  let g := t^2
  let h := t^3
  let M := g*(h*h)
  let F := ∑ x : Space g h, fee x
  have tp : 1 ≤ t := by omega
  have tt : 2 ≤ t := by omega
  have bg : 2 ≤ g := tt.trans (by unfold g; simpa using pow_le_pow_right₀ tp (by decide : 1 ≤ 2))
  have room : k * edges (2*h) ≤ ∑ x : Space g h, (fee x + extra x.2) := by
    rw [sum_add_distrib]
    apply le_trans _ (Nat.le_add_right _ _)
    change k*edges (2*h) ≤ F
    unfold F Space
    rw [total_fee,slot_size]
    have a : 4*edges g ≥ g*g := by linarith only [twice g,Nat.mul_le_mul_left g bg]
    have b : edges (2*h) ≤ 9*(h*h) := by
      linarith only [twice (2*h),Nat.zero_le h,Nat.zero_le (h*h)]
    have c' : 64*k ≤ g*g := by unfold g; convert big using 1;ring
    apply (Nat.mul_le_mul_left k b).trans
    linarith only [Nat.mul_le_mul_right (h*h) a,Nat.mul_le_mul_right (h*h) c',
      Nat.zero_le (k*(h*h))]
  rw [bill_total] at sum
  obtain ⟨m,v,sv,bm⟩ := pay hk (fun _ : Fin g => edges (2*h)) w univ (by simp)
    sum (fun _ _ _ _ => room.trans ((Nat.le_add_right _ M).trans (Nat.le_add_left _ _)))
  let K := 3*t^3+k
  have cap : 8*K*K ≤ M := by
    have lim : 3*K ≤ t^4 := by
      have r : 16 ≤ t := ht
      unfold K
      linarith only [Nat.mul_le_mul_right (t^3) r,big,Nat.zero_le k,Nat.zero_le (t^3)]
    have e := Nat.mul_le_mul lim lim
    unfold M g h
    linarith only [e,Nat.zero_le (K*K)]
  obtain ⟨p,u,su,bp⟩ := outside hk (X := Slot h) (K := K)
    extra (fun x => (extra_le x).trans (by unfold K h;omega))
    (by rw [slot_size];unfold K h;omega) (by unfold K;omega) cap v sv
  exact ⟨m,p,u,su,fun j => by rw [bm,bp]⟩

theorem base (hk : 1 ≤ k) (ht : 16 ≤ t) (big : 64*k ≤ t^4) (w : Money k)
    (sum : (∑ j,w j) = edges (Fintype.card (Space (t^2) (t^3)))) :
    ∃ (m : Fin (t^2) → Fin k) (p : Space (t^2) (t^3) → Fin k)
      (c : Fin (t^2) → Slot (t^3) → Slot (t^3) → Fin k),
      (∀ i x y, c i x y = c i y x) ∧ (∀ i, Nonempty (Tile (c i) (m i) (fun x => p (i,x)))) ∧
      ∀ j, mass (mosaic p c) univ {j} = 2*w j := by
  obtain ⟨m,p,u,su,b⟩ := money hk ht big w sum
  have tt : 1 ≤ t := by omega
  have enough : k ≤ t^2*t^3 := by
    rw [← pow_add]
    exact (show k ≤ t^4 by omega).trans (pow_le_pow_right₀ tt (by decide))
  obtain ⟨c,sc,f,eq⟩ := layout hk (show 1 ≤ t^3 by exact Nat.one_le_pow _ _ tt) enough p m u su
  refine ⟨m,p,c,sc,f,fun j => ?_⟩
  have ac := account p c j
  rw [eq] at ac
  have separate : bill univ (fun x => fee x+extra x.2) p j =
      bill univ fee p j + bill univ (fun x => extra x.2) p j := by
    unfold bill
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split <;> simp
  rw [b,separate]
  convert ac using 1
  · unfold mass pairs
    congr 1
    ext e
    simp
  ring

end Rainbow.Canopy
