import A211384Track22FiniteGreedyOriginAntichain

/-!
# The shortened chain cost fits in the private part of every selected row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originPrivateLimit (z r : Nat) := jointBits z^2/(20000000000*r)

theorem origin_chain_balance (hz : 1<z) (hh : 72≤jointBits z) (hr : 0<r)
    (hb : b≤originPrivateLimit z r) :
    Nat.lcmUpto b^(jointLimit z r+1)≤originRate z ∧
      200000000*r*b≤jointLog z*jointBits z := by
  have hu := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hr)).mp hb
  have hv := joint_limit_le hz hh hr
  constructor
  · apply le_trans (Nat.pow_le_pow_left (tie_lcm_limit b) _)
    rw [←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.le_div_iff_mul_le (by decide : 0<100000)).mpr
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0<jointBits z) (n:=2))
    calc
      _ = 1000000*b*((jointLimit z r+1)*jointBits z^2) := by ring
      _ ≤ 1000000*b*(10001*r*jointLog z) := Nat.mul_le_mul_left _ hv
      _ = b*(10001000000*r)*jointLog z := by ring
      _ ≤ b*(20000000000*r)*jointLog z := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide)))
      _ ≤ _ := by rw [Nat.mul_comm (jointLog z)]; exact Nat.mul_le_mul_right _ hu
  have h₁ := (joint_bits_lower hz (by omega)).2.1
  have h₂ : jointBits z≤jointLog z := by
    have h₃ := Nat.lt_two_pow_self (n:=jointBits z-1)
    omega
  rw [Nat.mul_comm (200000000*r)]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right r (by decide :
    200000000≤20000000000))) (le_trans hu (by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ h₂))

theorem Prior.origin_chain_price (h : Prior n) (hn : z≤n) (hz : 1<z) (hh : 72≤jointBits z) :
    (originRate z^(primeRows z).card)^4≤a (z-1) := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  have hv := Nat.mul_le_mul (Nat.div_mul_le_self (jointLog z) 100000)
    (origin_row_count hz (by omega))
  by_contra! hw
  have hm := Nat.pow_lt_pow_left hw (by omega : 352*jointBits z≠0)
  apply Nat.not_lt_of_ge ho (lt_of_lt_of_le hm ?_)
  rw [originRate,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _]
  apply Nat.pow_le_pow_right (by decide)
  generalize jointLog z=x,jointBits z=y,(primeRows z).card=u at hv ⊢
  rw [show x/100000*100000*(y*u)=100000*(x/100000*u*y) by ring,
    show x*(30*x)=30*x^2 by ring] at hv
  rw [show x/100000*u*4*(352*y)=1408*(x/100000*u*y) by ring]
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_chain_balance
#print axioms A211384Rounding.Prior.origin_chain_price
