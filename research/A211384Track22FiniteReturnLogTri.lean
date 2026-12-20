import A211384Track22FiniteReturnLogCharge
import A211384Track22TriShift

/-!
# A tripling charge through both binary jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- Tripling at the neighbor spans both large jumps. -/
theorem return_log_tri (hz : 26≤z) :
    2*packCeiling z<Q 3 (z-1) ∧
    (2*a (z-1)<a z → 2*Q 2 z≤Q 3 (z-1)) := by
  have hy := positive (by omega : 0<z-1)
  have hx := positive (by omega : 0<2*z)
  have hl := Nat.div_mul_le_self (a (2*z)-1) (2*a (z-1))
  change packCeiling z*(2*a (z-1))≤_ at hl
  rw [←Nat.mul_assoc,Nat.mul_comm _ 2] at hl
  have hm := term_mono (by omega : 2*z≤3*(z-1))
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
    rw [quot]
    omega
  intro hh
  apply Nat.le_of_mul_le_mul_right _ hy
  rw [quot 3,Nat.mul_comm 2 (Q 2 z),Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hh.le) (by rw [quot];exact hm)

/-- The integer comparison 3⁵ ≤ 2⁸ lets every two steps of the
logarithmic charge fit below four binary powers. -/
theorem return_log_room (hz : 0<z) (hm : 2*m≤5*Nat.log 2 z) :
    3^m≤z^4 := by
  have ha := Nat.pow_le_pow_right (by decide : 0<3) hm
  have hb := Nat.pow_le_pow_left (by decide : 3^5≤2^8) (Nat.log 2 z)
  rw [←Nat.pow_mul,←Nat.pow_mul] at hb
  have hc := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : z≠0)) 8
  rw [←Nat.pow_mul,Nat.mul_comm (Nat.log 2 z)] at hc
  apply Nat.le_of_not_lt
  intro ht
  have hv := Nat.pow_lt_pow_left ht (by decide : 2≠0)
  apply Nat.not_le_of_lt hv
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm m,show 4*2=8 by decide]
  exact Nat.le_trans ha (Nat.le_trans hb hc)

theorem Peak.return_tri_growth (h : Peak 2 q z) (hz : 26≤z)
    (hq : z^5≤q) (hd : 1<d) (hl : d≤z) (hm : 2*m≤5*Nat.log 2 z) :
    Q 3 d^m*a d≤a q := by
  have hq' := h.pair.right.large
  have hu := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have hr := Nat.mul_le_mul (return_log_room (by omega) hm) hl
  rw [←Nat.pow_succ] at hr
  have hv : 3^m*(1*d)≤q := by rw [Nat.one_mul];exact Nat.le_trans hr hq
  have ht := h.before.tri_repeat (by decide : 0<3) (by decide) hd (by decide : 0<1)
    (by omega : 3^m*(1*d)<2*q*z)
  have hh := Nat.le_trans ht (term_mono hv)
  rwa [Nat.one_mul] at hh

end A211384Rounding
#print axioms A211384Rounding.return_log_tri
#print axioms A211384Rounding.return_log_room
#print axioms A211384Rounding.Peak.return_tri_growth
