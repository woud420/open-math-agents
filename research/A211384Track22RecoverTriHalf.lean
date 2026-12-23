import A211384Track22RecoverTriTight

/-!
# A second tripling comparison at the half index before a prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_half (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q) :
    Q 2 z+2 ≤ Q 3 (q-1) ∧ Q 2 z+2 ≤ Q 3 q := by
  have he := orbit_even_pred (prime_iff.mpr hp) (by omega)
  obtain ⟨b,hb⟩ := he
  have hn := h.binary.1
  have hg := h.lower_odd (by decide : 3 ≤ 3) (by omega : 2 < (2*z+2)/3)
    (by omega : 2*((2*z+2)/3) ≤ q-1) (by omega)
  have hx := Nat.mul_lt_mul_of_pos_left
    (PowerLoss.strict_index (by omega : (2*z+2)/3 < z))
    (q_pos (by decide : 0 < 2) (by omega : 0 < z))
  rw [quot] at hx
  have hi := hx.trans_le (term_mono (by omega : 2*z ≤ 3*((2*z+2)/3)))
  rw [←quot 3 ((2*z+2)/3)] at hi
  have := Nat.lt_of_mul_lt_mul_right hi
  exact ⟨by omega,h.tri_strong (by omega : 2 < (2*z+2)/3) (by omega) (by omega) hu⟩

theorem tri_lower (hp : q.Prime) (hq : 3 ≤ q) (hv : v ≤ Q 3 (q-1)) :
    v*a q+2 ≤ a (3*q-1)+v := by
  have hg := Nat.mul_le_mul_right (a (q-1)) hv
  rw [quot,show 3*(q-1)=3*q-3 by omega] at hg
  have hh := gap (by omega : 3*q-3 ≤ 3*q-1)
  rw [prime_step (prime_iff.mpr hp) hq,Nat.mul_add,Nat.mul_one]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_half
#print axioms A211384Rounding.LastFall.tri_lower
