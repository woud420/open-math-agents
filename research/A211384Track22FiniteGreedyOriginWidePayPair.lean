import A211384Track22FiniteGreedyOriginWidePay

/-!
# Forcing compensation outside both collision sites
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_pay_inside (h : Prior n) (hx : 0<x) (hy : 0<y)
    (hg : 1<Nat.gcd x y) (hn : Nat.lcm x y<n) (hxy : ¬x∣y) (hyx : ¬y∣x)
    (hu : u∣multiplier x) (hv : u∣multiplier y) :
    u≤∏ d∈originOrbitInside (Nat.lcm x y) x y,multiplier d := by
  have hl := Nat.lcm_pos hx hy
  have h₁ := h.origin_pay_joint hx hy hg hn hxy hyx hu hv
  apply Nat.le_of_mul_le_mul_right _ (Nat.lcm_pos (positive hx) (positive hy))
  apply le_trans h₁
  apply Nat.le_of_dvd _ (origin_orbit_inside hl (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..))
  exact Nat.mul_pos (Finset.prod_pos (fun _ h=>mul_pos_of_step (Nat.pos_of_dvd_of_pos
    (Nat.mem_divisors.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).1 hl)))
    (Nat.lcm_pos (positive hx) (positive hy))

theorem origin_pay_strong (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hl : Nat.lcm x y<2^k*z)
    (hc : 0<c) (hv : 0<v)
    (he : ∀ d,0<d → d∣Nat.lcm x y → d<z → a d∣c)
    (hh : c*v^k*Nat.lcm (a x) (a y)<a (Nat.lcm x y)) :
    ∃ d,z≤d ∧ d∣Nat.lcm x y ∧ ¬d∣x ∧ ¬d∣y ∧ ¬multiplier d∣v := by
  have h₁ := Nat.lcm_pos hx hy
  have h₂ := Nat.lcm_pos (positive hx) (positive hy)
  have h₃ := Nat.mul_pos hc h₂
  have h₄ := Nat.mul_pos h₃ (Nat.pow_pos (n:=k) hv)
  rw [Nat.mul_right_comm] at hh
  have h₅ := mt (Nat.le_of_dvd h₄) (Nat.not_le_of_gt hh)
  rw [←Nat.factorization_prime_le_iff_dvd (positive h₁).ne' h₄.ne'] at h₅
  push Not at h₅
  obtain ⟨t,ht,h₅⟩ := h₅
  rw [origin_value_mul h₃ (Nat.pow_pos hv),Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] at h₅
  have h₆ : ∀ d,0<d → d∣Nat.lcm x y →
      (a d).factorization t>(c*Nat.lcm (a x) (a y)).factorization t → z≤d := by
    intro d hd hd' h
    by_contra! hn
    exact Nat.not_le_of_gt h (joint_value_dvd (positive hd) h₃
      (Nat.dvd_mul_right_of_dvd (he _ hd hd' hn) _) t)
  obtain ⟨d,hd,hv',hf,hw⟩ := origin_tall_parent h₁ ht hl h₆ h₅
  have h₇ := positive (le_trans hz hv')
  refine ⟨d,hv',hd,?_,?_,?_⟩
  · intro hd'
    exact Nat.not_le_of_gt hf (joint_value_dvd h₇ h₃ (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_trans (divides hd') (Nat.dvd_lcm_left ..)) _) t)
  · intro hd'
    exact Nat.not_le_of_gt hf (joint_value_dvd h₇ h₃ (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_trans (divides hd') (Nat.dvd_lcm_right ..)) _) t)
  intro hd'
  have h₈ := (ht.pow_dvd_iff_le_factorization hv.ne').mp (Nat.dvd_trans hw hd')
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_pay_inside
#print axioms A211384Rounding.origin_pay_strong
