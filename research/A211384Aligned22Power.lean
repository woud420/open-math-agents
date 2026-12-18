import A211384Aligned21Test

/-!
# Exponent divisibility at an aligned prime-power term
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem upper_power (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a n=r^k) :
    ∃ i j, 0< i ∧ 0<j ∧ a p=r^i ∧ V+1=r^j ∧ j< i ∧ k=i+j ∧
      j∣i ∧ V∣a p-1 ∧ 2*j≤ i := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp (show a p∣r^k by rw [←hs,h.top];exact dvd_mul_right ..)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp (show V+1∣r^k by rw [←hs,h.top];exact dvd_mul_left ..)
  have hp := h.odd.trans (increasing.id_le p)
  have hv : 2≤V := by rw [←h.quotients.2.1];exact h.limits.2.1.trans (mult_lower h.right.pos _)
  have hi' : 0< i := by by_contra! hh;rw [show i=0 by omega,pow_zero] at hi;omega
  have hj' : 0<j := by by_contra! hh;rw [show j=0 by omega,pow_zero] at hj;omega
  have hd : V∣a p-1 := by
    rw [OMA.A211384.prime_increment _ h.odd h.left,Nat.add_sub_cancel,←h.width.1]
    exact dvd_mul_right ..
  have hc : r^j-1∣r^i-1 := by rw [←hj,←hi,Nat.add_sub_cancel];exact hd
  have hh := Nat.gcd_eq_left_iff_dvd.mpr hc
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hh
  have := pow_pos hr.pos j
  have := pow_pos hr.pos (Nat.gcd j i)
  have hd' := Nat.gcd_eq_left_iff_dvd.mp ((Nat.pow_right_inj hr.one_lt).mp (by omega :
    r^(Nat.gcd j i) = r^j))
  have h₁ := h.unit_width.2
  have h₂ := increasing (show p-1<p by have := h.odd;omega)
  have h₃ : j< i := (Nat.pow_lt_pow_iff_right hr.one_lt).mp (by omega)
  have h₄ : 2*j≤ i := by
    obtain ⟨d,hd⟩ := hd'
    have hz : 2≤d := by
      by_contra! hh;have := Nat.mul_le_mul_left j (show d≤1 by omega);omega
    rw [hd,mul_comm 2];exact Nat.mul_le_mul_left _ hz
  exact ⟨i,j,hi',hj',hi,hj,h₃,(Nat.pow_right_inj hr.one_lt).mp
    (by rw [pow_add,←hi,←hj,←hs,h.top]),hd',hd,h₄⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.upper_power
