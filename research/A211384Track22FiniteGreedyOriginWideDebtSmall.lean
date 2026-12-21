import A211384Track22FiniteGreedyOriginWideDebtAbundant

/-!
# Fitting two copies of every intersection under the main term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_outer_round (hp : 4096≤p) (hv : 1<r) (_hl : 3*r≤p)
    (hh : p*p<r^3) :
    ∃ j,0<j ∧ ¬2∣j ∧ j*j≤p ∧ p<j*r := by
  have hr := show 0<r by omega
  obtain ⟨j,hj,ho,ha,hb⟩ := odd_above hr (Nat.succ_pos p)
  refine ⟨j,hj,ho,?_,ha⟩
  have h₁ : j<2*(j-2) ∨ j≤4 := by omega
  rcases h₁ with h₁|h₁
  · have h₂ := Nat.pow_le_pow_left (show (j-2)*r≤p by rw [Nat.sub_mul];omega) 3
    rw [Nat.mul_pow] at h₂
    have h₃ : (j-2)^3≤p := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<p*p by positivity)
      exact le_trans (Nat.mul_le_mul_left _ hh.le) (le_trans h₂ (le_of_eq (by ring)))
    by_cases hm : j≤8
    · have := Nat.mul_le_mul hm hm
      omega
    have h₄ : 4≤j-2 := by omega
    exact le_trans (Nat.mul_le_mul h₁.le h₁.le)
      (le_trans (le_of_eq (by ring)) (le_trans
        (Nat.mul_le_mul_right ((j-2)*(j-2)) h₄) (le_trans (le_of_eq (by ring)) h₃)))
  have := Nat.mul_le_mul h₁ h₁
  omega

theorem origin_outer_index (hp : IsPrime p) (hz : 0<z) (hr : r∣z) (hl : r<p) :
    Nat.gcd (p*p*z/r) (p*z)=p*(z/r) := by
  have hp' := hp.large
  have h₁ := Nat.pos_of_dvd_of_pos hr hz
  have he := hp.coprime_of_not_dvd (Nat.not_dvd_of_pos_of_lt h₁ hl)
  rw [Nat.mul_div_assoc _ hr,Nat.mul_assoc p p,Nat.gcd_mul_left]
  conv_lhs =>
    arg 2
    arg 2
    rw [←Nat.mul_div_cancel' hr]
  rw [Nat.gcd_mul_right,he,Nat.one_mul]

theorem Peak.origin_outer_small (h : Peak p p z) (hp : 4096≤p) (hz : p<z)
    (hr : r∣z) (hv : 1<r) (hl : 3*r≤p) (hh : p*p<r^3) :
    a (Nat.gcd (p*p*z/r) (p*z))^2≤a (p*z)*a (z-1) := by
  obtain ⟨j,hj,ho,h₁,h₂⟩ := origin_outer_round hp hv hl hh
  have h₃ : p*(z/r)≤j*(z-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<r)
    rw [Nat.mul_left_comm,Nat.mul_div_cancel' hr,←Nat.mul_assoc r,Nat.mul_comm r j]
    apply le_trans _ (Nat.mul_le_mul_right _ (show p+1≤j*r by omega))
    rw [Nat.succ_mul]
    conv_lhs => rw [show z=(z-1)+1 by omega,Nat.mul_succ]
    omega
  have h₄ : j*(j*(z-1))≤p*z := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul h₁ (Nat.sub_le ..)
  have h₅ : p*z<p*p*z := by
    rw [Nat.mul_assoc]
    have := h.base
    exact lt_mul_of_one_lt_left (by positivity) (by omega)
  rw [origin_outer_index h.pair.left (by omega) hr (by omega),sq]
  exact h.before.origin_short_product hj hj (by omega : 1<z-1) (.inl ho)
    (lt_of_le_of_lt h₄ h₅) h₃ h₃ h₄ le_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_outer_round
#print axioms A211384Rounding.origin_outer_index
#print axioms A211384Rounding.Peak.origin_outer_small
