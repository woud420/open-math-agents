import A211384Aligned22Index

/-!
# An odd cofactor forces the predecessor exponent to double
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem lower_power (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a (n-1)=r^k) :
    ∃ i j, 0< i ∧ 0<j ∧ a q=r^i ∧ V=r^j ∧ k=i+j ∧ j< i ∧
      V+1∣a q-1 ∧ 2*j∣i := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp (show a q∣r^k by rw [←hs,h.prior];exact dvd_mul_right ..)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp (show V∣r^k by rw [←hs,h.prior];exact dvd_mul_left ..)
  have hq := h.odd.trans h.order.le
  have hq' := hq.trans (increasing.id_le _)
  have hv : 2≤V := by rw [←h.quotients.2.1];exact h.limits.2.1.trans (mult_lower h.right.pos _)
  have hi' : 0< i := by by_contra! hh;rw [show i=0 by omega,pow_zero] at hi;omega
  have hj' : 0<j := by by_contra! hh;rw [show j=0 by omega,pow_zero] at hj;omega
  have h₀ := OMA.A211384.prime_increment _ h.odd h.left
  have h₁ := h.width.1
  have h₂ := increasing h.order
  have hd : V+1∣a q-1 := ⟨a q-a p,by rw [add_mul,one_mul,h₁];omega⟩
  have hc : r^j+1∣r^i-1 := by rwa [←hj,←hi]
  have hh : r^j+1∣r^(2*j)-1 := by
    rw [mul_comm,pow_mul,←hj]
    rw [show V^2-1=(V+1)*(V-1) by simpa using (Nat.pow_two_sub_pow_two V 1)];exact dvd_mul_right ..
  have h₃ := Nat.dvd_gcd hc hh
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h₃
  have h₄ : 0<r^(Nat.gcd i (2*j))-1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.gcd_pos_of_pos_left _ hi').ne' hr.one_lt)
  have h₅ := Nat.le_of_dvd h₄ h₃
  have h₆ := (Nat.pow_lt_pow_iff_right hr.one_lt).mp (by omega : r^j < r^(Nat.gcd i (2*j)))
  have h₇ := Nat.gcd_dvd_right i (2*j)
  have h₈ : Nat.gcd i (2*j)=2*j := by
    by_contra! he
    have := Nat.le_of_dvd (by omega : 0<2*j) h₇
    obtain ⟨w,hw⟩ := h₇
    have hw₀ : 2≤w := by
      by_contra! hz
      have := Nat.mul_le_mul_left (Nat.gcd i (2*j)) (show w≤1 by omega)
      omega
    have := Nat.mul_le_mul_left (Nat.gcd i (2*j)) hw₀
    omega
  have hf := Nat.gcd_dvd_left i (2*j)
  rw [h₈] at hf
  exact ⟨i,j,hi',hj',hi,hj,(Nat.pow_right_inj hr.one_lt).mp
    (by rw [pow_add,←hi,←hj,←hs,h.prior]),by have := Nat.le_of_dvd hi' hf;omega,hd,hf⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.lower_power
