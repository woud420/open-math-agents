import A211384Track22FiniteGreedyOriginNarrow

/-!
# A common per-level charge and one extra factor per active index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f : Nat → Nat}

def originThrough (z : Nat) (f : Nat → Nat) (i : Nat) :=
  ∏ j∈z.properDivisors.filter (fun j=>j≤ i), f j

theorem origin_through_dvd (z : Nat) (f : Nat → Nat) (he : i≤j) :
    originThrough z f i∣originThrough z f j :=
  Finset.prod_dvd_prod_of_subset _ _ _ (by
    intro k hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,le_trans (Finset.mem_filter.mp hk).2 he⟩)

theorem origin_through_add (hi : CornerIndex z i) (f : Nat → Nat) :
    originThrough z f i=f i*originThrough z f (i-1) := by
  have h := hi.1
  have hm := (corner_row_iff (Nat.zero_lt_of_lt hi.2.1)).mpr hi
  have he : z.properDivisors.filter (fun j=>j≤ i) =
      insert i (z.properDivisors.filter (fun j=>j≤ i-1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hj : j=i
    · simp [hj,hm]
    simp [hj]
    omega
  rw [originThrough,he,Finset.prod_insert,originThrough]
  simp only [Finset.mem_filter]
  omega

theorem origin_account (hp : IsPrime p) (hi : CornerIndex z i) (hn : i<2^n) (hd : a z∣d)
    (hh : ∀ j,CornerIndex z j → originPiece p d j∣b*f j) :
    a (p*i)∣b^n*originThrough z f i*d := by
  induction n generalizing i with
  | zero =>
    have := hi.1
    rw [Nat.pow_zero] at hn
    omega
  | succ n ih =>
    have hv := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1
    rw [←multiplier_eq hv,Nat.pow_succ',origin_through_add hi,
      show b*b^n*(f i*originThrough z f (i-1))=b*f i*(b^n*originThrough z f (i-1)) by ring]
    apply corner_strip_discount (mul_pos_of_step hv) (modulus_pos _)
    · refine tie_fund_mod hp hi.1
        (Nat.dvd_trans (Nat.dvd_trans (divides hi.2.2) hd) (Nat.dvd_mul_left ..)) ?_
      intro j hj hl hu
      obtain ⟨r,y,hr,hy,he⟩ := prime_deletion hl hu
      have h₁ := Nat.mul_le_mul_right y hr.large
      have h₂ := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<r*y)) he
      rw [Nat.pow_succ'] at hn
      have hj' : CornerIndex z j := ⟨hj,lt_trans hl hi.2.1,Nat.dvd_trans hu hi.2.2⟩
      exact Nat.dvd_trans (ih hj' (by omega)) (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul_left _ (origin_through_dvd z f (by omega))) (Nat.dvd_refl d))
    rw [multiplier_eq hv]
    exact hh i hi

theorem origin_mod_account (hp : IsPrime p) (hz : 0<z) (hn : z≤2^n) (hd : a z∣d)
    (hh : ∀ j,CornerIndex z j → originPiece p d j∣b*f j) :
    modulus (p*z)∣b^n*(∏ j∈z.properDivisors,f j)*d := by
  refine tie_fund_mod hp hz (Nat.dvd_trans hd (Nat.dvd_mul_left ..)) ?_
  intro j hj hl hu
  exact Nat.dvd_trans (origin_account hp ⟨hj,hl,hu⟩ (by omega : j<2^n) hd hh)
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))) (Nat.dvd_refl d))

end A211384Rounding
#print axioms A211384Rounding.origin_through_add
#print axioms A211384Rounding.origin_account
#print axioms A211384Rounding.origin_mod_account
