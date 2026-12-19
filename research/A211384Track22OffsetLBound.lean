import A211384Track22OffsetKLeast
import A211384Track22OffsetLSurvivor

/-!
# A polynomial bound for the smaller prime at a first weak inequality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 600001 in
/-- A short progression contains a term with at most two prime factors.
This removes the external prime-gap hypothesis from the polynomial estimate. -/
theorem FirstWeak.offset_polynomial (h : FirstWeak p q z) (hz : 3≤z) (hl : p≤q)
    (hm : 2*z≤b) (hb : 10000000000≤b) : p<4*b^600000 := by
  obtain ⟨t,ht,hi,⟨m,he⟩,hr⟩ := OffsetSieve.rough (by omega : 1<2*z) hm hb
  have h₀ : 0<m := Nat.pos_of_mul_pos_left (by omega : 0<2*z*m)
  have hu : t=2*m*z+1 := by rw [Nat.mul_right_comm 2 m z];omega
  have hc : p<4*(t-1)*t := by
    apply Nat.lt_of_not_ge
    intro hp
    rw [show t-1=2*m*z by omega] at hp
    have ha : 6*(2*m)≤4*(2*m*z) := by
      rw [Nat.mul_left_comm 4,Nat.mul_comm 6]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨u,v,w,h₁,h₂,h₃,h₄⟩ := h.offset_many_sharp hz h₀ hu
      (Nat.le_trans (Nat.mul_le_mul_right _ ha) hp)
      (by rw [←Nat.mul_assoc,Nat.mul_assoc 4 (2*m) z];exact Nat.le_trans hp hl)
    obtain ⟨r,hs,hd,hw⟩ := offset_small_factor h₁ h₂ h₃ h₄
    have h₅ := hr r (Nat.prime_def.mpr ⟨hs.large,hs.factors⟩) hd
    exact Nat.not_le_of_lt ht (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt h₅) _) hw)
  have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_trans
    (Nat.sub_le t 1) (Nat.le_of_lt ht))) (Nat.le_of_lt ht)
  rw [Nat.mul_assoc 4 _ ((b^100000)^3),←Nat.pow_two,←Nat.pow_mul,←Nat.pow_mul] at hv
  exact Nat.lt_of_lt_of_le hc hv

theorem FirstWeak.offset_universal (h : FirstWeak p q z) (hz : 3≤z) (hl : p≤q) :
    p<4*max (2*z) 10000000000 ^ 600000 :=
  h.offset_polynomial hz hl (Nat.le_max_left ..) (Nat.le_max_right ..)

end A211384Rounding
#print axioms A211384Rounding.FirstWeak.offset_polynomial
#print axioms A211384Rounding.FirstWeak.offset_universal
