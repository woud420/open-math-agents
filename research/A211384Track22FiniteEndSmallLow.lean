import A211384Track22FiniteEndSmallFit

/-!
# Three-prime modulus bound with a factor for the largest prime
-/
namespace A211384Rounding

variable {p q r x n u v : Nat}

theorem small_mod_three (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hc : ThreePrimesOnly p q r x) :
    modulus (p*(q*(r*x)))*a (q*x)*a (r*x)≤a (q*(r*x))*a (p*(q*x))*a (p*(r*x)) := by
  have hp' := hp.large
  have hq' := hq.large
  have hr' := hr.large
  have hy := Nat.mul_pos (by omega : 0<q) hx
  have hz := Nat.mul_pos (by omega : 0<r) hx
  have hw := Nat.mul_pos (by omega : 0<q) hz
  have hd : K p (q*(r*x))∣Q p (q*x)*Q p (r*x) := by
    apply Classical.byContradiction
    intro he
    obtain ⟨d,y,hd,hn,hv,hh⟩ := factor_missing hp hw he
    apply hh
    apply Nat.dvd_trans (residual_dvd ..)
    rcases hc d hd (Nat.dvd_trans ⟨y,hv⟩ (Nat.dvd_mul_left ..)) with h|rfl|rfl
    · exact False.elim (hn h)
    · rw [←Nat.mul_left_cancel (by omega : 0<d) hv]
      exact Nat.dvd_mul_left ..
    rw [Nat.mul_left_comm q d] at hv
    rw [←Nat.mul_left_cancel (by omega : 0<d) hv]
    exact Nat.dvd_mul_right ..
  have hi := Nat.le_of_dvd (Nat.mul_pos (q_pos (by omega) hy) (q_pos (by omega) hz)) hd
  rw [←pitch hp.large hw,←quot p (q*x),←quot p (r*x)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hi)))
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.small_mod_low (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : p*(q*(r*x))≤2*u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n)
    (hl : p=2 ∨ p=3) (hf : p≠2 ∨ q≠3 ∨ r≠5) :
    modulus (p*(q*(r*x)))*a (r*x)≤a u*a v := by
  have hp' := hp.large
  have ht := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
  have hy := Nat.mul_pos (by omega : 0<r) hx
  have hu := Nat.mul_le_mul_right (q*(r*x)) hp'
  obtain ⟨k,hk,ho,ha,hb⟩ := small_odd_fit hl hq hr hi hj hf
  have hm := Nat.mul_le_mul_right x ha
  rw [Nat.mul_assoc,Nat.mul_assoc k] at hm
  have hw := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (q*x) hb)
  rw [Nat.mul_assoc 6,Nat.mul_assoc 5,Nat.mul_left_comm p 6,Nat.mul_left_comm p 5,
    Nat.mul_left_comm r q] at hw
  have hh := h.product (by omega : 0<p) hk ht (.inr ho) (by omega)
  have hh' := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hm))
    (Nat.le_trans hh (Nat.mul_le_mul_right _ (term_mono (by omega : p*(k*(q*x))≤v))))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q*x))
  rw [Nat.mul_right_comm (modulus _),Nat.mul_assoc (a u)]
  have hd' := small_mod_three hp hq hr hx hc
  rw [Nat.mul_assoc (a (q*(r*x)))] at hd'
  exact Nat.le_trans hd' (Nat.mul_le_mul (term_mono (by omega)) hh')

end A211384Rounding
#print axioms A211384Rounding.small_mod_three
#print axioms A211384Rounding.Prior.small_mod_low
