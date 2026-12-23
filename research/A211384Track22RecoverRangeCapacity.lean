import A211384Track22RecoverRangeTransfer

/-!
# The largest possible number of extra multiples in a return interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.return_capacity (h : FirstTie n z (2*z) y)
    (ht : 3*z ≤ t) (hl : t < y) (he : ¬ Earlier n) :
    ∃ k, Q 2 t ≤ aboveGate 2 t (Q 2 z)+k*K 2 t ∧
      ∀ j, scan n (2*t) ((aboveGate 2 t (Q 2 z)+j*K 2 t)*a t) (n-2*t) ≤ a n ↔ j ≤ k := by
  have hz := h.after_two
  obtain ⟨hn,hd⟩ := h.binary
  obtain ⟨k,hk,hq⟩ := h.bridge_multiple ht hl he
  have hr := h.lower (by decide : 2 ≤ 2) hz ht (by omega)
  obtain ⟨ha,_⟩ := gate_next (by decide : 1 < 2) (by omega : 3 ≤ t) hr
  have hh := Nat.mul_le_mul_right (a t) (show Q 2 y ≤ aboveGate 2 t (Q 2 z) by omega)
  have hc := backCost_exact he (by omega : 3+(n-2*t) ≤ n) (le_refl (a n))
  have hd' : modulus (2*t) ∣ aboveGate 2 t (Q 2 z)*a t := by
    rw [←pitch (by decide : 1 < 2) (by omega)]
    exact mul_dvd_mul_right (Nat.dvd_add (gate_dvd 2 t (Q 2 z)) (Nat.dvd_refl _)) _
  have hh' := quot 2 y
  rw [←hn] at hh'
  rw [Nat.mul_sub,Nat.sub_mul] at hk
  have hgt := Nat.mul_le_mul_left (Q 2 y) (term_mono hl.le)
  have hw : rewind n n (a n) (n-2*t) =
      aboveGate 2 t (Q 2 z)*a t+k*modulus (2*t) := by omega
  refine ⟨k,hq,?_⟩
  intro j
  rw [Nat.add_mul,Nat.mul_assoc,pitch (by decide) (by omega)]
  have h₁ : 2*t+(n-2*t) = n := by omega
  have h₂ := Nat.mul_pos (by omega : 0 < aboveGate 2 t (Q 2 z)) (positive (by omega : 0 < t))
  rw [scan_iff_rewind (Nat.dvd_add hd' (dvd_mul_left _ _)) (by omega)
      (by rw [h₁]; exact modulus_dvd (by omega)), h₁,hw, Nat.add_le_add_iff_left,
    Nat.mul_le_mul_right_iff (modulus_pos _)]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.return_capacity
