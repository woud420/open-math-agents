import A211384Track22FiniteGreedyOriginSize

/-!
# The cost of the primitive factor test is uniformly below the square root of the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_rate_bound {h l g r u : Nat} (hg : h*g≤30*l) (hr : r*100000≤l)
    (hu : u*(1000000*h)≤l) (hs : s≤4*l) :
    (r*g+10*u*s)*2*(352*h)≤l^2 := by
  have h₁ := Nat.mul_le_mul hr hg
  have h₂ := Nat.mul_le_mul hu hs
  have h₃ : r*100000*(h*g)=100000*(r*g*h) := by ring
  have h₄ : u*(1000000*h)*s=1000000*(u*s*h) := by ring
  rw [h₃,show l*(30*l)=30*l^2 by ring] at h₁
  rw [h₄,show l*(4*l)=4*l^2 by ring] at h₂
  rw [show (r*g+10*u*s)*2*(352*h)=704*(r*g*h)+7040*(u*s*h) by ring]
  omega

theorem Prior.origin_rate_cost (h : Prior n) (hn : z≤n) (hz : 1<z) (hh : 72≤jointBits z) :
    (originRate z^(primeRows z).card*originCutoff z (originRateCut z))^2≤a (z-1) := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  have h₀ := joint_bits_lower hz (by omega)
  have he := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le (by omega : z≠0)) h₀.2.2.1)
  have hv := origin_rate_bound (origin_row_count hz (by omega))
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    (by have := h₀.1;omega : 2*z.log2-1≤4*jointLog z)
  by_contra! hw
  have hm := Nat.pow_lt_pow_left hw (by omega : 352*jointBits z≠0)
  apply Nat.not_lt_of_ge ho (lt_of_lt_of_le hm ?_)
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (tie_lcm_limit (originRateCut z)) _)) _) _)
  rw [originRate,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_add,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _]
  exact Nat.pow_le_pow_right (by decide) hv

end A211384Rounding
#print axioms A211384Rounding.origin_rate_bound
#print axioms A211384Rounding.Prior.origin_rate_cost
