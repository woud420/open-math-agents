import A211384Track22RecoverRangeExact

/-!
# An extra multiple in the backward estimate costs a full modulus at the meeting index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem rewind_dvd (n t u : ℕ) (hk : 0 < k) :
    modulus (t-k) ∣ rewind n t u k := by
  cases k with
  | zero => omega
  | succ k => exact Nat.dvd_mul_left ..

theorem rewind_buffer (he : ¬ Earlier n) (hi : 3 ≤ i) (ht : i < t) (hu : a t ≤ u) :
    a i = rewind n t u (t-i) ∨
    a i + modulus i + backCost n t u (t-i) ≤ u := by
  have h₀ := rewind_upper he (by omega : 3+(t-i) ≤ t) hu
  have h₁ := backCost_exact he (by omega : 3+(t-i) ≤ t) hu
  have h₂ := rewind_dvd n t u (by omega : 0 < t-i)
  rw [show t-(t-i)=i by omega] at h₀ h₂
  by_cases hg : a i = rewind n t u (t-i)
  · exact .inl hg
  have hh := Nat.le_of_dvd (by omega : 0 < rewind n t u (t-i)-a i)
    (Nat.dvd_sub h₂ (modulus_dvd hi))
  exact .inr (by omega)

theorem FirstTie.bridge_exact (h : FirstTie n z (2*z) y)
    (ht : 3*z ≤ t) (hl : t < y) (he : ¬ Earlier n)
    (hc : Q 2 y*(a y-a t) <
      (aboveGate 2 t (Q 2 z)-Q 2 y)*a t + backCost n n (a n) (n-2*t)+modulus (2*t)) :
    a (2*t)=rewind n n (a n) (n-2*t) ∧ Q 2 t=aboveGate 2 t (Q 2 z) := by
  have hz := h.after_two
  obtain ⟨hn,hd⟩ := h.binary
  have hr := h.lower (by decide : 2 ≤ 2) hz ht (by omega)
  obtain ⟨ha,hb⟩ := gate_next (by decide : 1 < 2) (by omega : 3 ≤ t) hr
  have hh := Nat.mul_le_mul_right (a t) hb
  rw [quot] at hh
  have hv := Nat.mul_le_mul_right (a t) (show Q 2 y ≤ aboveGate 2 t (Q 2 z) by omega)
  have hh' := quot 2 y
  rw [←hn] at hh'
  rw [Nat.mul_sub,Nat.sub_mul] at hc
  have hu := rewind_buffer he (by omega : 3 ≤ 2*t) (by omega : 2*t < n) (le_refl (a n))
  have h₃ : a (2*t)=rewind n n (a n) (n-2*t) := by omega
  have hi := backCost_exact he (by omega : 3+(n-2*t) ≤ n) (le_refl (a n))
  refine ⟨h₃,?_⟩
  by_contra! hx
  have hk : K 2 t ∣ Q 2 t-aboveGate 2 t (Q 2 z) :=
    Nat.dvd_sub (pitch_dvd (by decide) (by omega))
      (Nat.dvd_add (gate_dvd ..) (Nat.dvd_refl _))
  have hg := Nat.mul_le_mul_right (a t)
    (Nat.le_of_dvd (by omega : 0 < Q 2 t-aboveGate 2 t (Q 2 z)) hk)
  rw [pitch (by decide) (by omega),Nat.sub_mul,quot] at hg
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.rewind_dvd
#print axioms A211384Rounding.LastFall.rewind_buffer
#print axioms A211384Rounding.LastFall.FirstTie.bridge_exact
