import A211384Track21GcdTopFinite

/-!
# When z is a power of two the final binary rounding has no residue

The modulus M(2z)=a(z) makes a binary rise at a prime predecessor
incompatible even with a unit step at z. A first decrease therefore
forces the q-row to rise at z.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem binary_no_rise (hz : 3≤z) (hm : M (2*z)=a z)
    (hi : (2*z-1).Prime) : mult 2 z≤ mult 2 (z-1) := by
  have hp := OMA.A211384.prime_increment (2*z-1) (by omega) hi
  rw [show 2*z-1-1=2*(z-1) by omega] at hp
  have hh := greedy (2*z) (by omega)
  rw [hm,hp,mult_eq 2 z,mult_eq 2 (z-1)] at hh
  have h₀ := increasing (show z-1<z by omega)
  have h₁ := mult_lower (by omega : 0<z-1) 2
  by_contra! hn
  have h₃ := Nat.mul_le_mul_right (a z) hn
  rw [Nat.succ_mul] at h₃
  have h₄ := Nat.mul_le_mul_left (mult 2 (z-1)) h₀
  rw [Nat.mul_succ] at h₄
  omega

theorem First.binary_power_rise (h : First 2 q z)
    (hz : 3≤z) (hs : z=2^k) (hi : (2*z-1).Prime) :
    mult 2 z≤ mult 2 (z-1) ∧ mult q (z-1)< mult q z := by
  have hm : M (2*z)=a z := by
    have h₀ : M (2*z)≤a z := by rw [hs,←pow_succ'];exact A211384Prong.power_modulus Nat.prime_two k
    have h₁ := Nat.le_of_dvd (modulus_pos (by omega : 3≤2*z))
      (Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
        ⟨dvd_mul_left z 2,by omega⟩))
    exact le_antisymm h₀ h₁
  have hp := OMA.A211384.prime_increment (2*z-1) (by omega) hi
  rw [show 2*z-1-1=2*(z-1) by omega] at hp
  have h₀ := block_skip hz (by decide : 1<2)
    (show a 2∣M (2*z) from Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right ..,by omega⟩)) (term_dvd (dvd_mul_right ..))
    (by unfold beforeLast;rw [hp,show a 2=3 by decide];omega)
  rw [hm] at h₀
  have h₁ := Nat.le_mul_of_pos_left (a z) (Nat.sub_pos_of_lt h.hd)
  refine ⟨binary_no_rise hz hm hi,h.other_small (by omega) (by omega) ?_⟩
  unfold block lost
  omega

end A211384Track20
#print axioms A211384Track20.binary_no_rise
#print axioms A211384Track20.First.binary_power_rise
