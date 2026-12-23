import A211384Track22RecoverRangeMeet

/-!
# Accounting for every unit in the terminal block following a strict recovery
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.bridge (h : FirstTie n z (2*z) y)
    (ht : 3*z ≤ t) (hl : t < y) (he : ¬ Earlier n) :
    (aboveGate 2 t (Q 2 z)-Q 2 y)*a t + backCost n n (a n) (n-2*t) ≤
      Q 2 y*(a y-a t) := by
  have hz := h.after_two
  obtain ⟨hn,hd⟩ := h.binary
  have hr := h.lower (by decide : 2 ≤ 2) hz ht (by omega)
  obtain ⟨ha,hb⟩ := gate_next (by decide : 1 < 2) (by omega : 3 ≤ t) hr
  have hu := rewind_upper he (by omega : 3+(n-2*t) ≤ n) (le_refl (a n))
  have hw := backCost_exact he (by omega : 3+(n-2*t) ≤ n) (le_refl (a n))
  rw [show n-(n-2*t)=2*t by omega] at hu
  have hh := Nat.mul_le_mul_right (a t) hb
  rw [quot] at hh
  have hv := Nat.mul_le_mul_right (a t) (show Q 2 y ≤ aboveGate 2 t (Q 2 z) by omega)
  have hh' := quot 2 y
  rw [←hn] at hh'
  rw [Nat.sub_mul,Nat.mul_sub]
  omega

theorem FirstTie.bridge_force (h : FirstTie n z (2*z) y)
    (ht : 3*z ≤ t) (hl : t < y)
    (hc : Q 2 y*accumulated modulus t (y-t) <
      (aboveGate 2 t (Q 2 z)-Q 2 y)*a t + backCost n n (a n) (n-2*t)) :
    Earlier n := by
  have hz := h.after_two
  have hh := prefix_greedy (by omega : 2 ≤ t) (y-t)
  rw [Nat.add_sub_of_le hl.le] at hh
  by_contra he
  exact hc.not_ge ((h.bridge ht hl he).trans (Nat.mul_le_mul_left _ (by omega)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.bridge
#print axioms A211384Rounding.LastFall.FirstTie.bridge_force
