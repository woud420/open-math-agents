import A211384Track22FiniteGreedyOriginWideDebtAvoid

/-!
# A prime in more than a quarter of the rows after removing the common root
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat} {C : Nat→Nat}

theorem OriginManyRows.quarter (o : OriginManyRows p z i L)
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hc : ∀ r∈L,0<C r ∧ C r^2≤a (z-1)^(2*i)*a (p*z))
    (hk : 0<k) (hl : 4*k≤L.card) :
    ∃ t,Nat.Prime t ∧ k<(originManyAt L C t).card := by
  by_contra! hn
  have hp := h.pair.left.large
  have hx := positive (by omega : 0<z)
  have hp' := positive (by positivity : 0<p*z)
  have hy := positive (by omega : 0<z-1)
  have h₁ := origin_many_at_divides o.row (fun r hr=>(hc _ hr).1) hn
  have h₂ := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (modulus_pos _))
    (Finset.prod_pos (fun r hr=>(hc r hr).1))) h₁) 2
  rw [Nat.mul_pow,←Finset.prod_pow _ _ C,←Nat.pow_mul,Nat.mul_comm k] at h₂
  have h₃ := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₃
  have h₄ : a (z-1)^2≤a z := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [←Nat.pow_succ]
    have hv : 36≤a (z-1) := by have := step_base_size (by omega : 26≤z);omega
    exact le_trans h₃.le (le_trans (Nat.mul_le_mul_right _ hv) (le_of_eq (Nat.mul_comm ..)))
  have h₅ : ∀ r∈L,a (p*z)*C r^2≤a r^2 := by
    intro r hr
    have h₆ : a (z-1)^i*a (p*z)≤a r := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=i) hy)
      rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.pow_two]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₄ _)) (o.gain r hr)
    exact le_trans (Nat.mul_le_mul_left _ (hc _ hr).2) (le_trans (le_of_eq (by
      rw [Nat.mul_comm 2 i,Nat.pow_mul];ring)) (Nat.pow_le_pow_left h₆ 2))
  have h₆ := Finset.prod_le_prod' h₅
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow _ _ a] at h₆
  have h₇ := Nat.le_of_mul_le_mul_right (le_trans h₆ h₂)
    (Finset.prod_pos (fun r hr=>Nat.pow_pos (hc _ hr).1))
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_left (lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ hx) h.origin_short_loss) (by omega : 2*k≠0))
    (le_trans (le_of_eq (Nat.pow_mul _ _ _).symm) (le_trans
      (Nat.pow_le_pow_right hp' (by omega)) (le_trans h₇ (Nat.pow_le_pow_left (Nat.le_of_dvd
        (positive (by positivity)) (modulus_dvd (by
          have := Nat.le_mul_of_pos_left z (show 0<p*p by positivity);omega))) _))))

end A211384Rounding
#print axioms A211384Rounding.OriginManyRows.quarter
