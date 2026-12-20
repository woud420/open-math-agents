import A211384Track22FiniteGreedyOriginSurgeWide

/-!
# Reserving three eighths of the logarithmic budget for the common-factor excess
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_surge_bound {h l g r u : Nat} (hg : h*g≤30*l) (hr : r*100000≤l)
    (hu : u*(1000000*h)≤l) (hs : s≤4*l) :
    (r*g+10*u*s)*8*(352*h)≤l^2 := by
  have h₁ := Nat.mul_le_mul hr hg
  have h₂ := Nat.mul_le_mul hu hs
  have h₃ : r*100000*(h*g)=100000*(r*g*h) := by ring
  have h₄ : u*(1000000*h)*s=1000000*(u*s*h) := by ring
  rw [h₃,show l*(30*l)=30*l^2 by ring] at h₁
  rw [h₄,show l*(4*l)=4*l^2 by ring] at h₂
  rw [show (r*g+10*u*s)*8*(352*h)=2816*(r*g*h)+28160*(u*s*h) by ring]
  omega

theorem Prior.origin_surge_rate (h : Prior n) (p : Nat) (hq : 0<q) (hu' : q≤z) (hz' : 129≤z) (hn : z≤n) (hz : 1<z) (hh : 72≤jointBits z) :
    (originRate z^(primeRows z).card*originCombined p q z (originRateCut z))^8≤a (z-1) := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  have hv := origin_surge_bound (origin_row_count hz (by omega))
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    (Nat.le_refl (4*jointLog z))
  by_contra! hw
  have hm := Nat.pow_lt_pow_left hw (by omega : 352*jointBits z≠0)
  apply Nat.not_lt_of_ge ho (lt_of_lt_of_le hm ?_)
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (le_trans (origin_combined_log hq hz' hu' p _) (Nat.pow_le_pow_left (tie_lcm_limit (originRateCut z)) _))) _) _)
  rw [originRate,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_add,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _]
  exact Nat.pow_le_pow_right (by decide) hv

theorem origin_surge_product (hx : x^8≤n) (hy : y^8≤n^3) (hz : z^2≤n) :
    x*y*z≤n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 8≠0)).mp
  rw [Nat.mul_pow,Nat.mul_pow]
  have hv := Nat.pow_le_pow_left hz 4
  rw [←Nat.pow_mul] at hv
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hv)
    (by ring_nf;exact Nat.le_refl _)

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_surge_rate
#print axioms A211384Rounding.origin_surge_product
