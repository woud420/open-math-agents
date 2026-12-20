import A211384Track22CofaceBackStack
import A211384Track22FiniteCofaceBackRamp

/-!
# The binary reset with two or three primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem back_odd_prime (hp : IsPrime p) (hl : 2<p)
    (hd : p∣d) (h₃ : ¬3∣d) (h₅ : ¬5∣d) : 7≤p := by
  have ho := odd_prime_not_even hp (by omega)
  have h3 : p≠3 := fun he=>h₃ (by rw [←he];exact hd)
  have h5 : p≠5 := fun he=>h₅ (by rw [←he];exact hd)
  omega

theorem Prior.back_stack_three (h : Prior n) (hn : 2*x≤n) (hy : 0<y)
    (hq : IsPrime q) (hr : IsPrime r) (hp : 2<q) (hl : q<r)
    (hc : ThreePrimesOnly 2 q r y)
    (hd : 2*(q*(r*y))<5*x) (h₃ : ¬3∣2*(q*(r*y))) (h₅ : ¬5∣2*(q*(r*y))) :
    11*modulus (2*(q*(r*y)))≤a (3*x)*a (2*x-1) := by
  have hq' := back_odd_prime hq hp (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right q (r*y)) 2) h₃ h₅
  have ho := odd_prime_not_even hr (by omega)
  have hw : r≠9 := by rintro rfl;have := hr.factors 3 (by decide);omega
  have hs := h.back_stack hn hy hq' (by omega : 11≤r) hl hd
  have hh := small_mod_three twoPrime hq hr hy hc
  rw [Nat.mul_assoc (a (q*(r*y)))] at hh
  have hv : 11≤a (q*y) := Nat.le_trans (by decide : 11≤a 7)
    (term_mono (Nat.le_trans hq' (Nat.le_mul_of_pos_right q hy)))
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<r) hy))
  rw [Nat.mul_comm 11,Nat.mul_assoc (a (3*x))]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv))
    (Nat.le_trans hh (Nat.mul_le_mul (term_mono (by omega)) hs))

theorem back_stack_two (hx : 60≤x)
    (hu : 5*x≤2*(7*i)+2) (hd : 2*(7*i)<5*x)
    (he : Q 2 (7*i)=Q 2 i) :
    11*a (2*(7*i))≤a (3*x)*a (2*x-1) := by
  have hv : 11≤a i := Nat.le_trans (by decide : 11≤a 7) (term_mono (by omega))
  rw [←quot 2 (7*i),he,Nat.mul_comm (Q 2 i),←Nat.mul_assoc,Nat.mul_comm 11,Nat.mul_assoc]
  apply Nat.mul_le_mul (term_mono (by omega))
  apply Nat.le_trans (Nat.mul_le_mul_right _ hv)
  rw [Nat.mul_comm,quot]
  exact term_mono (by omega)

end A211384Rounding
#print axioms A211384Rounding.back_odd_prime
#print axioms A211384Rounding.Prior.back_stack_three
#print axioms A211384Rounding.back_stack_two
