import A211384Track22FiniteCornerScale

/-!
# Paying the full interval length at three-prime moduli
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_weight (h : Prior n) (hp : 1<p) (hs : IsPrime r) (ht : IsPrime q) (hu : IsPrime p) (hq : p<q) (hr : q<r)
    (hx : 0<x) (hn : 420*y<n) (hy : 6≤y)
    (hd : 231*y<p*(q*(r*x))) (he : p*(q*(r*x))≤420*y) :
    120*(r*a (p*(q*x)))*x≤a (105*y)*(a (q*x)*a (r*x)) := by
  have hr' : r*(p*(q*x))≤4*(105*y) :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl : r*(p*(q*x))=p*(q*(r*x)))) (by omega)
  have hl := Nat.mul_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<q) hx)
  by_cases hv : 11≤r
  · have h₁ := h.corner_ninth hl hv hr' (by omega) (by omega)
    have h₂ := Nat.le_trans (growth.scale (by decide : 0<3) x)
      (term_mono (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..))
        (Nat.mul_le_mul_right _ (by omega : 3≤q))))
    rw [show a 3=4 by decide,Nat.mul_comm x 4] at h₂
    have h₃ := term_mono (Nat.le_trans (by omega : 11≤r) (Nat.le_mul_of_pos_right _ hx))
    rw [show a 11=22 by decide] at h₃
    have h₄ := Nat.mul_le_mul_right x h₁
    rw [Nat.mul_assoc 37,Nat.mul_assoc 17] at h₄
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₂ h₃))
    rw [Nat.mul_assoc 120,Nat.mul_comm _ 22,Nat.mul_left_comm (a (105*y)) 22,
      Nat.mul_left_comm (a (105*y)) 4]
    omega
  have h₀ := lane_small_prime hs (by omega)
  have h₀' := odd_prime_not_even ht (by omega)
  have h₀'' : p≤3 := by
    by_contra! hh
    have := lane_small_prime hu hh
    omega
  have hw : 40≤q*x ∧ 40≤r*x := by
    have h₁ := Nat.mul_le_mul_right (q*x) (Nat.mul_le_mul
      (by omega : p≤3) (by omega : r≤7))
    have h₂ := Nat.mul_le_mul_right (r*x) (Nat.mul_le_mul
      (by omega : p≤3) (by omega : q≤5))
    rw [show p*r*(q*x)=p*(q*(r*x)) by ac_rfl] at h₁
    rw [Nat.mul_assoc p q] at h₂
    omega
  have hb := Nat.le_mul_of_pos_left (q*x) (Nat.mul_pos (by omega : 0<p) (by omega : 0<r))
  rw [show p*r*(q*x)=p*(q*(r*x)) by ac_rfl] at hb
  have hc := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  rw [Nat.mul_assoc p q] at hc
  have h₁ := h.small_21 hw.1 (by omega)
  have h₂ := h.small_21 hw.2 (by omega)
  have h₃ := Nat.mul_le_mul_right x (by omega : 3≤q)
  have h₄ := Nat.mul_le_mul_right (p*(q*x)) (by omega : 4≤r)
  have h₅ := Nat.mul_le_mul_right (a (p*(q*x))) (by omega : r≤7)
  have h₆ := Nat.le_trans h₅ (Nat.mul_le_mul_left 7
    (term_mono (by omega : p*(q*x)≤105*y)))
  have h₇ := Nat.mul_le_mul (by omega : 63*x≤a (q*x)) (by omega : 21≤a (r*x))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₆))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl : 120*(7*a (105*y))*x=a (105*y)*(120*7*x)))
      (Nat.mul_le_mul_left _ (by rw [Nat.mul_comm _ 21] at h₇;omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_weight
