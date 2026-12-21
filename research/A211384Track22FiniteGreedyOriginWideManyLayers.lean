import A211384Track22FiniteGreedyOriginWideManyBuild

/-!
# Aggregate valuation layers controlled by triple intersections alone
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat} {C : Nat→Nat}

theorem OriginManyRows.abundant (o : OriginManyRows p z i L)
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hc : ∀ r∈L,0<C r ∧ C r≤a (z-1)^i)
    (hk : 0<k) (hl : 2*k≤L.card) :
    ∃ t,Nat.Prime t ∧ k<(originManyAt L C t).card := by
  by_contra! hn
  have hp := h.pair.left.large
  have hx := A211384Rounding.positive (by omega : 0<z)
  have hp' := A211384Rounding.positive (by positivity : 0<p*z)
  have hy := A211384Rounding.positive (by omega : 0<z-1)
  have h₁ := origin_many_at_divides o.row (fun r hr=>(hc _ hr).1) hn
  have h₂ := le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (modulus_pos _))
    (Finset.prod_pos (fun r hr=>(hc r hr).1))) h₁)
    (Nat.mul_le_mul_left _ (Finset.prod_le_pow_card _ _ _ (fun r hr=>(hc _ hr).2)))
  have h₃ := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₃
  have h₄ : a (z-1)^2≤a z := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [←Nat.pow_succ]
    have hv : 36≤a (z-1) := by have := step_base_size (by omega : 26≤z);omega
    exact le_trans h₃.le (le_trans (Nat.mul_le_mul_right _ hv) (le_of_eq (Nat.mul_comm ..)))
  have h₅ : ∀ r∈L,a (z-1)^i*a (p*z)≤a r := by
    intro r hr
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=i) hy)
    rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.pow_two]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₄ _)) (o.gain r hr)
  have h₆ := Finset.prod_le_prod' h₅
  rw [Finset.prod_const,Nat.mul_pow] at h₆
  rw [Nat.mul_comm (modulus _^_)] at h₂
  have h₇ := Nat.le_of_mul_le_mul_left (le_trans h₆ h₂) (Nat.pow_pos (Nat.pow_pos hy))
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_left (lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ hx) h.origin_short_loss) hk.ne')
    (le_trans (le_of_eq (Nat.pow_mul _ _ _).symm) (le_trans
      (Nat.pow_le_pow_right hp' hl) (le_trans h₇ (Nat.pow_le_pow_left (Nat.le_of_dvd
        (A211384Rounding.positive (by positivity)) (modulus_dvd (by
          have := Nat.le_mul_of_pos_left z (show 0<p*p by positivity);omega))) _))))

theorem OriginManyRows.charge (o : OriginManyRows p z i L)
    (hr : r∈L) (hs : s∈L) (ht : t∈L) (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
    (hd : d∣r) (he : d∣s) (hf : d∣t) :
    a d∣originManyCost L z r := by
  have h₁ := o.three _ hr _ hs _ ht hrs hrt hst
  have h₂ := Nat.gcd_pos_of_pos_left t (Nat.gcd_pos_of_pos_left s (o.row _ hr).1)
  apply Nat.dvd_trans _ (Finset.dvd_prod_of_mem (fun s=>∏ t∈L,originManyPart z r s t) hs)
  apply Nat.dvd_trans _ (Finset.dvd_prod_of_mem (originManyPart z r s) ht)
  rw [originManyPart,if_pos ⟨h₂,h₁⟩]
  exact divides (Nat.dvd_gcd (Nat.dvd_gcd hd he) hf)

end A211384Rounding
#print axioms A211384Rounding.OriginManyRows.abundant
#print axioms A211384Rounding.OriginManyRows.charge
