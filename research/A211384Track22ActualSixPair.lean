import A211384Track22ActualSixNear

/-!
# Only one upper tripling quotient when the lower predecessor is prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.six_lower_pair (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hi : (2*z-1).Prime) :
    Q 2 z ≤ Q 2 (z-1)+2 ∧ Q 2 (z-1) < Q 2 z ∧ Q 3 (2*z-1) = 2*Q 2 z := by
  obtain ⟨hp',hh⟩ := six_prime_prev hp hz hi
  have hw := h.six_binary_bound hz
  have hy := (h.six_minimal_band hp hz hu hf).2.1
  obtain ⟨_,hv,hd,_⟩ := h.six_extra hp hz hu
  have hx := prime_step (prime_iff.mpr hp) (by omega)
  have hc : Q 2 z ≤ Q 2 (z-1)+2 := by
    have hg := step_le (show 3 ≤ 2*z by omega)
    have ha := Nat.mul_le_mul_right (a z) (six_price hp).2
    rw [pitch (by decide : 1 < 2) hp.pos] at ha
    rw [←quot 2 z,hx,Nat.mul_add,Nat.mul_one] at hg
    by_contra! he
    have := Nat.mul_le_mul_right (a (z-1))
      (show Q 2 (z-1)+3 ≤ Q 2 z by omega)
    rw [Nat.add_mul] at this
    omega
  have hd' := (h.six_even hp hz hu).1
  have hb := (h.six_before (by omega : 1 < z-1) (by omega)).2.2
  have he := strict_index (show 3*(2*z-1) < 3*(2*z) by omega)
  have hk := h.six_options hp hu.le
  rw [←quot 3 (2*z-1),←quot 3 (2*z),hp',←quot 2 z,hx,
    show Q 3 (2*z)=2*Q 2 z-2 by omega] at he
  obtain ⟨hl,hs⟩ := six_two_sandwich hw hy (by omega) (by omega) he
  exact ⟨hc,hl,by omega⟩

theorem FirstTilt.six_second_prime (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hi : (2*z-1).Prime) (hj : (3*z-2).Prime) :
    Q 2 (3*z-2) = Q 2 z ∧ Q 2 (z-1)+1 = Q 2 z := by
  obtain ⟨hc,hl,hs⟩ := h.six_lower_pair hp hz hu hf hi
  have hg := divides (Nat.dvd_mul_right 2 (3*z-2))
  have hx := divides (Nat.dvd_mul_right 2 z)
  rw [show a 2=3 by decide,←quot] at hg hx
  have odd (k : ℕ) (hk : k.Prime) (hn : 3 ≤ k) : ¬ 3 ∣ a k := by
    have := divides (orbit_even_pred (prime_iff.mpr hk) hn)
    rw [show a 2=3 by decide] at this
    have := prime_step (prime_iff.mpr hk) hn
    omega
  have ha := (Nat.prime_three.dvd_mul.mp hg).resolve_right (odd _ hj (by omega))
  have hb := (Nat.prime_three.dvd_mul.mp hx).resolve_right (odd _ hp (by omega))
  have hu' := h.six_pre_chain hp hz hu hf
  have hv := (h.six_extra hp hz hu).2.1
  have he : Q 2 (3*z-2)=Q 2 z := by omega
  refine ⟨he,?_⟩
  have ht := prime_step (prime_iff.mpr hj) (by omega)
  rw [show 3*z-2-1=3*(z-1) by omega,←quot] at ht
  have hh := strict_index (show 2*(3*z-2) < 3*(2*z-1) by omega)
  rw [←quot 2 (3*z-2),←quot 3 (2*z-1),he,ht,hs,(six_prime_prev hp hz hi).1,
    Nat.mul_comm 2 (Q 2 z),Nat.mul_assoc] at hh
  have hh' := Nat.lt_of_mul_lt_mul_left hh
  rw [Nat.mul_add,←Nat.mul_assoc] at hh'
  have hw := (h.six_minimal_band hp hz hu hf).2.1
  by_contra! hh''
  have := Nat.mul_le_mul_right (a (z-1)) (show 2*Q 2 (z-1)+1 ≤ Q 3 (z-1) by omega)
  rw [Nat.add_mul,Nat.one_mul] at this
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_lower_pair
#print axioms A211384Rounding.LastFall.FirstTilt.six_second_prime
