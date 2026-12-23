import A211384Track22ActualSixCost

/-!
# Strict comparisons at both preceding indices force a composite predecessor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.six_search (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1)) :
    Q 2 z+6 ≤ a (z-1) := by
  have hl := (h.six_short hp hz hu).1
  have hd := (h.six_even hp hz hu).1
  have ha := (h.last_odd hp hu.le).1
  have hh := prime_step (prime_iff.mpr hp) (by omega)
  have hk := divides (orbit_even_pred (prime_iff.mpr hp) (by omega))
  have hg := divides (Nat.dvd_mul_right 2 z)
  rw [show a 2=3 by decide] at hk hg
  rw [←quot] at hg
  have := (Nat.prime_three.dvd_mul.mp hg).resolve_right (show ¬3 ∣ a z by omega)
  omega

theorem FirstTilt.six_not_prime (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hi : (2*z-1).Prime) (hs : Q 3 z < Q 3 (2*z-1)) :
    False := by
  obtain ⟨hp',hh⟩ := six_prime_prev hp hz hi
  have hw := h.six_binary_bound hz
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
  have hy := h.six_search hp hz hu
  have he := strict_index (show 3*(2*z-1) < 3*(2*z) by omega)
  have hk := h.six_options hp hu.le
  rw [←quot 3 (2*z-1),←quot 3 (2*z),hp',←quot 2 z,hx,
    show Q 3 (2*z)=2*Q 2 z-2 by omega] at he
  obtain ⟨_,hl⟩ := six_two_sandwich hw hy (by omega) (by omega) he
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_search
#print axioms A211384Rounding.LastFall.FirstTilt.six_not_prime
