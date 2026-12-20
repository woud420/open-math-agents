import A211384Track22FiniteSpanArchPair
import A211384Track22FiniteTieBoostChain

/-!
# Binary peaks with two odd divisors that differ by a factor between three halves and two
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_arch_peak (h : Peak 2 q z) (hr : 3≤r) (hrs : 3*r<2*s) (hs : s≤2*r)
    (ho : ¬2∣r) (ho' : ¬2∣s) (he : z=r*s*b) (hh : 4*r≤q*b)
    (hd : 1<d) (hl : 24*d≤q*b) :
    Q 2 d^2≤Q 2 z^3 := by
  obtain ⟨hn,h₁⟩ := h.joint_low (by omega : 1<r) ho (show z=r*(s*b) by rw [he];ac_rfl)
  have h₂ := (h.joint_low (by omega : 1<s) ho' (show z=s*(r*b) by rw [he];ac_rfl)).2
  have h₃ := (h.joint_low (Nat.lt_of_lt_of_le (by omega : 1<r)
    (Nat.le_mul_of_pos_right _ (by omega : 0<s)))
    (fun ht=>(Nat.prime_two.dvd_mul.mp ht).elim ho ho') he).2
  rw [Nat.mul_left_comm q] at hn h₁ h₂
  exact h.before.span_arch_pair hd hl hr hrs hs hn hh h₂ h₁ h₃

theorem Peak.span_arch_fall (h : Peak 2 q z) (hz : 3≤z)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hr : 3≤r) (hrs : 3*r<2*s) (hs : s≤2*r)
    (ho : ¬2∣r) (ho' : ¬2∣s) (he : r*s∣z) (hq : 24*(r*s)≤q) :
    a (z-1)^2<36*Q 2 z := by
  obtain ⟨b,hb⟩ := he
  have h₁ := Nat.mul_le_mul_right b hq
  rw [Nat.mul_assoc 24,←hb] at h₁
  have h₂ := Nat.le_of_dvd (by omega : 0<z)
    (show r∣z from ⟨s*b,by rw [hb,Nat.mul_assoc]⟩)
  have h₃ := h.span_arch_peak hr hrs hs ho ho' hb (by omega)
    (by omega : 1<z-1) (by omega)
  have hp := Nat.pow_lt_pow_left hd (by decide : (2:Nat)≠0)
  rw [Nat.mul_pow,Nat.mul_pow] at hp
  have h₄ := Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_left _ h₃)
  rw [Nat.pow_succ (Q 2 z) 2,Nat.mul_left_comm] at h₄
  exact Nat.lt_of_mul_lt_mul_left h₄

end A211384Rounding
#print axioms A211384Rounding.Peak.span_arch_peak
#print axioms A211384Rounding.Peak.span_arch_fall
