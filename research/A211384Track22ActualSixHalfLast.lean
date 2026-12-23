import A211384Track22ActualSixHalfPrice

/-!
# An exact preceding quotient without primality at three times the base minus two
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.half_pair (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hi : s.Prime) (hj : (2*z-1).Prime) :
    Q 2 (z-1)+1 = Q 2 z ∧
    a (n-3) = Q 2 z * (a (3*z-1)+2*(a z-Q 2 z)) := by
  have hn := h.six_eq
  have hx := prime_step (prime_iff.mpr hp) (by omega)
  have hc := (six_prime_prev hp hz hj).1
  have hh := (h.six_minimal_rise hp hz hu hf).1
  have he := (h.six_extra hp hz hu).2.1
  have hy := (h.six_short hp hz hu).1
  have ht := (h.half_fourth hp hz hu hs hi).2
  obtain ⟨hk,hl,hv⟩ := h.six_lower_pair hp hz hu hf hj
  rw [←quot 3 z,he,hx,Nat.mul_add (2*Q 2 z),Nat.mul_one] at hh
  have hs' : a (n-3) = Q 2 z * (2*(Q 2 (z-1)*a (z-1)+1)) := by
    rw [show n-3=3*(2*z-1) by omega,←quot 3 (2*z-1),hv,hc]
    ac_rfl
  rw [hs'] at ht
  have hb := Nat.le_of_mul_le_mul_left ht (q_pos (by decide : 0 < 2) hp.pos)
  have hw := h.six_binary_bound hz
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at hb
  have hu' : Q 2 (z-1)+1 = Q 2 z := by
    by_contra! ha
    have hh' := Nat.mul_le_mul_right (a (z-1))
      (show 2*Q 2 (z-1)+4 ≤ 2*Q 2 z by omega)
    rw [Nat.add_mul] at hh'
    omega
  refine ⟨hu',?_⟩
  rw [hs']
  congr 1
  have ha := congrArg (· * a (z-1)) (show 2*Q 2 (z-1)+2=2*Q 2 z by omega)
  rw [Nat.add_mul] at ha
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.half_pair
