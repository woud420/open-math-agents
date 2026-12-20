import A211384Track22CofaceFiveFit
import A211384Track22FiniteEndSmallLow

/-!
# An odd three-prime reset below five halves of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.back_three_price (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hl : 7≤p) (hi : p<q) (hj : q<r) (hy : 0<y)
    (hd : p*(q*(r*y))<5*x) (hn : 2*x≤n) :
    a (q*(r*y))*a (p*(q*y))*a (p*(r*y))≤a (2*x-1)^2*a (r*y) := by
  obtain ⟨m,u,v,hm,hu,hv,ho,hh,hq',h₁,h₂⟩ := back_five_fit hp hq hl hi
  have h₀ := Nat.mul_le_mul_right (r*y) h₁
  rw [Nat.mul_assoc,Nat.mul_assoc u,Nat.mul_assoc v,Nat.mul_assoc 2,Nat.mul_assoc p] at h₀
  have ha := Nat.mul_le_mul_right (p*(r*y)) h₂
  rw [Nat.mul_assoc,Nat.mul_left_comm m p,Nat.mul_assoc 2,Nat.mul_left_comm q p] at ha
  have hr := Nat.lt_of_lt_of_le (show 1<r by omega) (Nat.le_mul_of_pos_right _ hy)
  have hb := Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_left _ hm)
  have hu' := h.face_shift (i:=p*(r*y)) (j:=q*(r*y)) hn hu hv ho hb
    (by rw [←Nat.mul_assoc u];exact Nat.mul_le_mul_right (r*y) hh)
    (by rw [←Nat.mul_assoc v];exact Nat.mul_le_mul_right (r*y) hq') (by omega)
  have he := h.face_shift hn (by omega : 0<p) hm (.inl (odd_prime_not_even hp (by omega))) hr
    (Nat.mul_le_mul_left p (Nat.mul_le_mul_right y hj.le)) (Nat.le_refl _) (by omega)
  rw [Nat.mul_right_comm,Nat.mul_comm (a (q*(r*y))) (a (p*(r*y))),Nat.pow_two,Nat.mul_assoc (a (2*x-1))]
  exact Nat.le_trans (Nat.mul_le_mul_right (a (p*(q*y))) hu') (by
    rw [Nat.mul_assoc (a (2*x-1)) (a (m*(r*y))),Nat.mul_comm (a (m*(r*y)))]
    exact Nat.mul_le_mul_left _ he)

theorem Prior.back_three (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hl : 7≤p) (hi : p<q) (hj : q<r) (hy : 0<y) (hc : ThreePrimesOnly p q r y)
    (hd : p*(q*(r*y))<5*x) (hn : 2*x≤n) :
    modulus (p*(q*(r*y)))*a (q*y)≤a (2*x-1)^2 := by
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (Nat.zero_lt_of_lt hr.large) hy))
  exact Nat.le_trans (small_mod_three hp hq hr hy hc) (h.back_three_price hp hq hl hi hj hy hd hn)

end A211384Rounding
#print axioms A211384Rounding.Prior.back_three_price
#print axioms A211384Rounding.Prior.back_three
