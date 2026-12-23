import A211384Track22ActualSixHalfShort

/-!
# Separating the two branches by the size of a single earlier jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.half_low (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hi : s.Prime) (hj : (2*z-1).Prime) (hl : Q 2 (3*z-2)+1=Q 2 z) :
    ¬ (3*z-2).Prime ∧ 3 ∣ a (3*z-2)-a (3*z-3) ∧
    a (3*z-2)+2*Q 2 z < a (n-3)-a (n-4) := by
  have hy := (h.six_minimal_band hp hz hu hf).1
  have ht := h.six_half_span hp hz hu hf hs
  have hv := divides (Nat.dvd_mul_right 2 (3*z-2))
  rw [show a 2=3 by decide,←quot] at hv
  have hk := (Nat.prime_three.dvd_mul.mp hv).resolve_left
    (show ¬ 3 ∣ Q 2 (3*z-2) by omega)
  have hd := dvd_mul_of_dvd_right hy (Q 3 (z-1))
  rw [quot,show 3*(z-1)=3*z-3 by omega] at hd
  refine ⟨fun ha => ?_, by omega, ?_⟩
  · have := (h.six_second_prime hp hz hu hf hj ha).1
    omega
  have hg := h.half_gap hp hz hu hf hs hi hj
  have hs' := (h.six_minimal_rise hp hz hu hf).2.1
  have ha := strict_index (by omega : 3*z-2 < 3*z-1)
  have hb := Nat.mul_lt_mul_of_pos_left
    (by omega : a (3*z-2)-a (3*z-3) < a (z-1)) (q_pos (by decide : 0 < 2) hp.pos)
  rw [Nat.mul_add (Q 2 z) (a (z-1)),Nat.mul_comm (Q 2 z) 2,
    show Q 2 z-Q 2 (3*z-2) = 1 by omega,Nat.one_mul] at hg
  omega

theorem FirstTilt.half_high (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hi : s.Prime) (hj : (2*z-1).Prime) (hl : Q 2 (3*z-2)=Q 2 z) :
    a (n-3)-a (n-4) ≤ a (2*z) ∧ a (2*z) < a (3*z-2) := by
  have hg := h.half_gap hp hz hu hf hs hi hj
  rw [Nat.mul_add (Q 2 z) (a (z-1)),hl,Nat.sub_self,Nat.zero_mul] at hg
  have ha := strict_index (by omega : 3*z-3 < 3*z-2)
  have hb := Nat.le_mul_of_pos_right (Q 2 z) (by omega : 0 < a (3*z-2)-a (3*z-3))
  refine ⟨?_,strict_index (by omega)⟩
  rw [←quot 2 z,prime_step (prime_iff.mpr hp) (by omega),Nat.mul_add,Nat.mul_one]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_low
#print axioms A211384Rounding.LastFall.FirstTilt.half_high
