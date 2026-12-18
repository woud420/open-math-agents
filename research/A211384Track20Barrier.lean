import A211384Track20Exponent
import A211384Aligned21Test

/-!
# When the sum of the moduli makes a descent hypothesis impossible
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
open A211384Reflect19

variable {l s V : ℕ}

theorem modulus_last (hm : 2≤ m) (hh : i+k=2*m) (hk : 0<k) :
    a m ≤ A211384Greedy.cost i k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h : a m∣M (2*m) := Finset.dvd_lcm (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_left ..,by omega⟩)
  have h₀ := Nat.le_of_dvd (modulus_pos (by omega : 3≤2*m)) h
  rw [A211384Greedy.cost,show i+u+1=2*m by omega]
  omega

theorem odd_cost (hp : 3≤p) (ho : ¬2∣p) (hs : 3≤ s) (hs' : ¬2∣s) :
    a p < A211384Greedy.cost (s*(p-1)) (s-1) := by
  have hx := Nat.mul_le_mul_right p hs
  have hh : ¬2∣s*p := fun h => (Nat.prime_two.dvd_mul.mp h).elim hs' ho
  obtain ⟨m,hm⟩ := (show 2∣s*p-1 by omega)
  apply (increasing (show p< m by omega)).trans_le
  apply modulus_last (by omega) _ (by omega)
  rw [Nat.mul_sub,mul_one]
  have := Nat.le_mul_of_pos_right s (show 0<p by omega)
  omega

theorem blocked_odd (h : Aligned n p q l V) (hl : r*s=l+1)
    (hs : 3≤ s) (ho : ¬2∣s) :
    mult s (p-1)<A211384Greedy.cost (s*(p-1)) (s-1) := by
  have hp := h.odd
  have hd : s∣l+1 := by rw [←hl];exact dvd_mul_left ..
  have h₀ := Nat.le_of_dvd (by omega : 0<l+1) hd
  have h₁ := (mult_increasing (show 0<p-1 by omega)).monotone h₀
  rw [h.quotients.2.2.1] at h₁
  have h₂ := h.unit_width.2
  have h₃ := increasing (show p-1<p by omega)
  exact (by omega : mult s (p-1)≤a p).trans_lt (odd_cost hp (by have := h.left.eq_two_or_odd;omega) hs ho)

end A211384Track20
#print axioms A211384Track20.modulus_last
#print axioms A211384Track20.odd_cost
#print axioms A211384Track20.blocked_odd
