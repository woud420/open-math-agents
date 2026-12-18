import A211384Track20PrimeWeight
import A211384Direct22Power

/-!
# An unconditional restriction on the last doubling quotient before a prime power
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
theorem half_control (hd : 10≤d) (hr : r.Prime) (hs : a (2*d-1)=r^k) :
    M (2*d-1)+1<a d := by
  let p := (2*d-1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp₀ := hp.two_le
  have hp₁ : p∣2*d-1 := Nat.minFac_dvd _
  have h₀ : 3≤p := by
    have : ¬2∣p := fun h => by have := h.trans hp₁;omega
    omega
  have h₁ := Nat.div_le_div_left h₀ (by decide : 0<3) (a:=2*d-1)
  change (2*d-1)/(2*d-1).minFac≤(2*d-1)/3 at h₁
  rw [greatest (by omega) hr hs]
  have := increasing (by omega : (2*d-1)/(2*d-1).minFac<d-1)
  have := increasing (by omega : d-1<d)
  omega

theorem nonincrease (hd : 10≤d) (hr : r.Prime) (hs : a (2*d-1)=r^k)
    (hu : Bad (2*d)) :
    mult 2 d≤ mult 2 (d-1) := by
  have h₀ := half_control hd hr hs
  have h₁ := increasing (by omega : d-1<d)
  have h₂ := increasing (by omega : 2*(d-1)<2*d-1)
  have h₃ := greedy (2*d-1) (by omega)
  rw [show 2*d-1-1=2*(d-1) by omega] at h₃
  have h₄ := mult_eq 2 d
  have h₅ := mult_eq 2 (d-1)
  have h₆ := hu.2.2.2.2
  by_contra! hh
  have := Nat.mul_le_mul_right (a d) hh
  rw [Nat.succ_mul] at this
  have := Nat.mul_le_mul_left (mult 2 (d-1)) h₁.le
  omega

theorem descent_half (hd : 26≤d) (hn : ¬d.Prime)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (hu : Bad (2*d))
    (hh : mult 2 (d-1)*(a d-a (d-1))≤a d)
    (hx : a ((2*d-1)/(2*d-1).minFac)+1<2*mult 2 (d-1)) :
    Bad d ∧ Earlier (2*d) := by
  apply A211384Direct22.earlier hd hu hn (half_control (by omega) hr hs) hh
  rwa [greatest (by omega) hr hs]

end A211384Track20
#print axioms A211384Track20.half_control
#print axioms A211384Track20.nonincrease
#print axioms A211384Track20.descent_half
