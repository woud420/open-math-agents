import A211384Track22FiniteGreedyOriginJointSurface

/-!
# Simultaneous cancellation of small prime powers on both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originSmallPair (z : Nat) := originSmall z/4
def originCommonPair (z : Nat) := Nat.lcmUpto (originSmallPair z)

theorem Prior.origin_small_pair (h : Prior n) (hn : z≤n) (hz : 1<z) (hh : 40≤jointBits z) :
    (originCommonPair z^(2*z.log2-1))^8≤a (z-1) := by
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
    (tie_lcm_limit (originSmallPair z)) _) _) _)
  rw [←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ hv
  apply Nat.mul_le_mul_right
  have hg := Nat.mul_le_mul (Nat.mul_div_le (originSmall z) 4)
    (by omega : 2*z.log2-1≤2*(z.log2+1))
  change 4*originSmallPair z*(2*z.log2-1)≤originSmall z*(2*(z.log2+1)) at hg
  rw [show 10*originSmallPair z*(2*z.log2-1)*8 =
    20*(4*originSmallPair z*(2*z.log2-1)) by ring]
  exact le_trans (Nat.mul_le_mul_left 20 hg)
    (by change _≤10*originSmall z*(z.log2+1)*4;apply Nat.le_of_eq;ring)

theorem origin_product_eighth (ha : x^8≤y) (hb : u^8≤y) : (x*u)^4≤y := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_pow,Nat.pow_two y]
  exact Nat.mul_le_mul ha hb

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_small_pair
#print axioms A211384Rounding.origin_product_eighth
