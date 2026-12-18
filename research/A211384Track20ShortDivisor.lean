import A211384Track20ShortExact

/-!
# Two simultaneous divisibilities at the successor of the prime
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {A b D e : ℕ}

theorem shift_pair (hH : 1<H) (hD : 2≤D) (h₀ : x=H+D)
    (hb : b∣H+1) (ha : B=A*b) (hx : x∣(H-1)*B) (hp : 0<B) :
    x∣A*(D^2-1) ∧ x∣(D+1)*B ∧ H<A*D^2 ∧ H<(D+1)*B := by
  have h₁ : (H : ZMod x) = -(D : ZMod x) := by
    apply eq_neg_of_add_eq_zero_left
    rw [←Nat.cast_add,←h₀]
    exact (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
  have h₂ := (ZMod.natCast_eq_zero_iff ..).mpr hx
  rw [Nat.cast_mul,Nat.cast_sub hH.le,Nat.cast_one,h₁,←neg_add',neg_mul,neg_eq_zero] at h₂
  have h₃ : x∣(D+1)*B := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact h₂
  have h₄ : x∣A*(H^2-1) := by
    apply hx.trans
    rw [show H^2-1=(H+1)*(H-1) by simpa using Nat.pow_two_sub_pow_two H 1,
      ha,mul_comm (H+1),mul_left_comm A]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hb)
  have h₅ : 1<D^2 := one_lt_pow₀ hD (by decide)
  have h₆ : 1<H^2 := one_lt_pow₀ hH (by decide)
  have h₇ : x∣A*(D^2-1) := by
    have h₈ := (ZMod.natCast_eq_zero_iff ..).mpr h₄
    rw [Nat.cast_mul,Nat.cast_sub h₆.le,Nat.cast_one,Nat.cast_pow,h₁,neg_sq] at h₈
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_mul,Nat.cast_sub h₅.le,Nat.cast_one,Nat.cast_pow]
    exact h₈
  have h₈ := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mul_pos_right
    (show 0<A*b by omega)) (by omega : 0<D^2-1)) h₇
  rw [Nat.mul_sub,mul_one] at h₈
  have h₉ := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<D+1) hp) h₃
  exact ⟨h₇,h₃,by omega,by omega⟩

end A211384Track20
#print axioms A211384Track20.shift_pair
