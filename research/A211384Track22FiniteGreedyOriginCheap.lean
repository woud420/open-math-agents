import A211384Track22FiniteGreedyOriginDebit

/-!
# The total contribution of all small prime powers fits inside a fourth root
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originSmall (z : Nat) := jointLog z/(28160*jointBits z)

theorem origin_small_bound {h l : Nat} (hu : u*(28160*h)≤l) (hs : s≤2*l) :
    10*u*s*4*(352*h)≤l^2 := by
  have h₁ := Nat.mul_le_mul hu hs
  rw [show u*(28160*h)*s=2*(10*u*s*4*(352*h)) by ring,show l*(2*l)=2*l^2 by ring] at h₁
  omega

theorem Prior.origin_small (h : Prior n) (hn : z≤n) (hz : 1<z) (hh : 40≤jointBits z) :
    ((Nat.lcmUpto (originSmall z))^(z.log2+1))^4≤a (z-1) := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  have h₀ := joint_bits_lower hz hh
  have he := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (le_trans (Nat.log2_self_le (by omega : z≠0)) h₀.2.2.1)
  have hm := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr (by omega : 1≤jointBits z-1)
  have hv := origin_small_bound (Nat.div_mul_le_self _ _)
    (by have := h₀.2.1;omega : z.log2+1≤2*jointLog z) (h:=jointBits z)
  by_contra! hw
  have hx := Nat.pow_lt_pow_left hw (by omega : 352*jointBits z≠0)
  apply Nat.not_lt_of_ge ho (lt_of_lt_of_le hx ?_)
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (tie_lcm_limit (originSmall z)) _) _) _)
  rw [←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _]
  exact Nat.pow_le_pow_right (by decide) hv

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_small
