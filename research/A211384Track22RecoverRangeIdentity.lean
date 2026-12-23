import A211384Track22RecoverRangeSlack

/-!
# The surplus above the strict lower bound is exactly a nonnegative multiple of the modulus
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.bridge_multiple (h : FirstTie n z (2*z) y)
    (ht : 3*z ≤ t) (hl : t < y) (he : ¬ Earlier n) :
    ∃ k, Q 2 y*(a y-a t) =
      (aboveGate 2 t (Q 2 z)-Q 2 y)*a t + backCost n n (a n) (n-2*t)+k*modulus (2*t) ∧
      Q 2 t ≤ aboveGate 2 t (Q 2 z)+k*K 2 t := by
  have hz := h.after_two
  obtain ⟨hn,hd⟩ := h.binary
  have hr := h.lower (by decide : 2 ≤ 2) hz ht (by omega)
  obtain ⟨ha,hb⟩ := gate_next (by decide : 1 < 2) (by omega : 3 ≤ t) hr
  have hv := Nat.mul_le_mul_right (a t) hb
  rw [quot] at hv
  have hh := Nat.mul_le_mul_right (a t) (show Q 2 y ≤ aboveGate 2 t (Q 2 z) by omega)
  have hw := rewind_upper he (by omega : 3+(n-2*t) ≤ n) (le_refl (a n))
  have hm := rewind_dvd n n (a n) (by omega : 0 < n-2*t)
  have hc := backCost_exact he (by omega : 3+(n-2*t) ≤ n) (le_refl (a n))
  rw [show n-(n-2*t)=2*t by omega] at hw hm
  have hd' : modulus (2*t) ∣ aboveGate 2 t (Q 2 z)*a t := by
    rw [←pitch (by decide : 1 < 2) (by omega)]
    exact mul_dvd_mul_right (Nat.dvd_add (gate_dvd 2 t (Q 2 z)) (Nat.dvd_refl _)) _
  obtain ⟨k,hk⟩ := Nat.dvd_sub hm hd'
  rw [Nat.mul_comm (modulus _)] at hk
  refine ⟨k,?_,?_⟩
  · have hh' := quot 2 y
    rw [←hn] at hh'
    rw [Nat.mul_sub,Nat.sub_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < t))
  rw [quot,Nat.add_mul,Nat.mul_assoc,pitch (by decide) (by omega)]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.bridge_multiple
