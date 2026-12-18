import A211384Track20FirstWindow

/-!
# The full quotient loss fits inside the gaps between adjacent multipliers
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
theorem First.across (h : First p q z) (hm : 0< m) (hl : m<p)
    (ho : ¬2∣q ∨ ¬2∣m) :
    mult m z< mult p (q*z) := by
  have hz : 0<z := by have := h.hz;omega
  have h₀ := Nat.mul_lt_mul_of_pos_right hl hz
  by_contra! hh
  have h₁ := Nat.mul_le_mul_right (a z) hh
  have h₂ := Nat.mul_le_mul_right (a z) h.hd.le
  exact (lt_irrefl _ (h.window h₀ hm h.hz rfl ho (by
    rw [mult_eq p z,mult_eq m z,lost,Nat.sub_mul];omega)))

theorem First.room (h : First p q z) (hm : 0< m) (hl : m<p)
    (ho : ¬2∣q ∨ ¬2∣m) :
    lost p q z*a z+a z≤a (p*z)-a (m*z) := by
  have h₀ := h.across hm hl ho
  have h₁ := Nat.mul_le_mul_right (a z) h₀
  rw [Nat.succ_mul] at h₁
  have h₂ := Nat.mul_le_mul_right (a z) h.hd.le
  rw [mult_eq p z,mult_eq m z,lost,Nat.sub_mul]
  omega

theorem First.margins (h : First p q z) :
    (q≠2 → mult (p-1) z+lost p q z< mult p z) ∧
    (p≠2 → mult (q-1) z+lost q p z< mult q z) ∧
    (q=2 → mult (p-2) z+lost p q z< mult p z) := by
  have hp := h.hp.eq_two_or_odd
  have hq := h.hq.eq_two_or_odd
  have hp₂ := h.hp.two_le
  have hq₂ := h.hq.two_le
  have ho := h.ho
  have h₀ := h.hd
  have h₁ := h.swap.hd
  unfold lost
  refine ⟨fun hh => ?_,fun hh => ?_,fun hh => ?_⟩
  · have := h.across (by omega : 0<p-1) (by omega) (by omega)
    omega
  · have := h.swap.across (by omega : 0<q-1) (by omega) (by omega)
    omega
  have := h.across (by omega : 0<p-2) (by omega) (by omega)
  omega

end A211384Track20
#print axioms A211384Track20.First.across
#print axioms A211384Track20.First.room
#print axioms A211384Track20.First.margins
