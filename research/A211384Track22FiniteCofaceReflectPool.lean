import A211384Track22FiniteCofaceReflectWidth
import A211384Track22FiniteJointLossStages
import A211384Track22CofaceReflectTwo

/-!
# The common factor of the base and the nearby projected index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def reflectPool (p x : Nat) := x.divisors.lcm (originPiece p (a x))

theorem reflect_pool_pos (hp : 0<p) : 0<reflectPool p x := by
  apply Nat.pos_of_ne_zero
  rw [reflectPool,Finset.lcm_ne_zero_iff]
  exact fun i hi=>(origin_piece_pos hp (Nat.pos_of_mem_divisors hi) _).ne'

theorem reflect_pool_power (hp : IsPrime p) (hx : 0<x) (hn : x<2^n) :
    Q p x∣reflectPool p x^n := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive hx)
  rw [quot]
  exact origin_chain_pay hp hx hn (Nat.dvd_refl _) fun i _ hd=>
    Finset.dvd_lcm (f:=originPiece p (a x)) (Nat.mem_divisors.mpr ⟨hd,hx.ne'⟩)

theorem reflect_pool_reset (hp : IsPrime p) (hx : 0<x) (hn : x≤2^n)
    (he : a (p*x)=modulus (p*x)) :
    Q p x∣reflectPool p x^n := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive hx)
  rw [quot,he]
  exact origin_chain_mod hp hx hn (Nat.dvd_refl _) fun i _ _ hd=>
    Finset.dvd_lcm (f:=originPiece p (a x)) (Nat.mem_divisors.mpr ⟨hd,hx.ne'⟩)

theorem reflect_common (hq : IsPrime q) (hr : IsPrime r) (hx : 0<x)
    (hn : x≤2^n) (he : a (r*x)=modulus (r*x)) :
    G q r x∣(Nat.gcd (reflectPool q x) (reflectPool r x))^(n+1) := by
  have hn' : x<2^(n+1) := by rw [Nat.pow_succ];omega
  apply joint_gcd_power (reflect_pool_pos (Nat.zero_lt_of_lt hq.large))
    (reflect_pool_pos (Nat.zero_lt_of_lt hr.large))
  · exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (reflect_pool_power hq hx hn')
  exact Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_trans
    (reflect_pool_reset hr hx hn he) (Nat.pow_dvd_pow _ (by omega)))

end A211384Rounding
#print axioms A211384Rounding.reflect_pool_pos
#print axioms A211384Rounding.reflect_pool_power
#print axioms A211384Rounding.reflect_pool_reset
#print axioms A211384Rounding.reflect_common
