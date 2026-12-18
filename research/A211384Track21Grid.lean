import A211384Track20FirstAsym

/-!
# The last rounding step at a rising quotient
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


def pitch (p z : ℕ) := M (p*z)/a z
def remAt (p z : ℕ) := mult p (z-1)%pitch p z
def baseAt (p z : ℕ) := mult p (z-1)-remAt p z
def beforeLast (p z : ℕ) := a (p*z-1)-a (p*(z-1))

theorem pitch_eq (hp : 1<p) (hz : 3≤z) :
    pitch p z*a z=M (p*z) := by
  have ht : z<p*z := by simpa using Nat.mul_lt_mul_of_pos_right hp (show 0<z by omega)
  exact Nat.div_mul_cancel (Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_left ..,ht⟩))

theorem pitch_dvd (hp : 1<p) (hz : 3≤z) : pitch p z∣mult p z := by
  have hl := Nat.le_mul_of_pos_left z (show 0<p by omega)
  apply (Nat.mul_dvd_mul_iff_right (pos _ (show 0<z by omega))).mp
  rw [←mult_eq,pitch_eq hp hz]
  exact modulus_dvd (by omega)

theorem baseAt_eq : baseAt p z+remAt p z=mult p (z-1) :=
  Nat.sub_add_cancel (Nat.mod_le ..)

theorem baseAt_dvd : pitch p z∣baseAt p z := by
  have he := Nat.mod_add_div (mult p (z-1)) (pitch p z)
  exact ⟨mult p (z-1)/pitch p z,by unfold baseAt remAt;omega⟩

theorem grid_below (hp : 1<p) (hz : 3≤z) (hi : mult p (z-1)< mult p z) :
    baseAt p z*a z≤a (p*z-1) := by
  have hl := Nat.le_mul_of_pos_left z (show 0<p by omega)
  have h₀ : baseAt p z< mult p z := (Nat.sub_le ..).trans_lt hi
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) (Nat.dvd_sub (pitch_dvd hp hz) baseAt_dvd)
  have h₂ := Nat.mul_le_mul_right (a z)
    (show pitch p z+baseAt p z≤ mult p z by omega)
  rw [add_mul,pitch_eq hp hz,←mult_eq] at h₂
  have := greedy (p*z) (by omega)
  omega

theorem inside_charge (hp : 1<p) (hz : 3≤z) (hi : mult p (z-1)< mult p z) :
    baseAt p z*(a z-a (z-1))≤ beforeLast p z+remAt p z*a (z-1) := by
  have h₁ := grid_below hp hz hi
  have h₂ : a (p*(z-1))=(baseAt p z+remAt p z)*a (z-1) := by
    rw [baseAt_eq,←mult_eq]
  rw [add_mul] at h₂
  unfold beforeLast
  rw [Nat.mul_sub]
  omega

end A211384Track20
#print axioms A211384Track20.pitch_eq
#print axioms A211384Track20.pitch_dvd
#print axioms A211384Track20.grid_below
#print axioms A211384Track20.inside_charge
