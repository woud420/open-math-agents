import A211384Track22ActualSixHalf

/-!
# A sharp test for a unit step at the midpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem half_step_identity (hp : Q 2 s ≤ Q 2 (s-1)) :
    (Q 2 (s-1)-Q 2 s)*a (s-1) + stepTwo s = Q 2 s*(a s-a (s-1)) := by
  have hj := Nat.mul_le_mul_right (a (s-1)) hp
  rw [quot] at hj
  have hh := term_mono (show 2*(s-1) ≤ 2*s by omega)
  rw [stepTwo,Nat.sub_mul,quot,Nat.mul_sub (Q 2 s),quot]
  omega

theorem FirstTilt.half_upper (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1) :
    Q 2 s ≤ Q 2 (s-1) ∧ Q 2 (s-1) < 2*Q 2 z-3 := by
  have hx := h.six_half_span hp hz hu hf hs
  have ht := (h.six_extra hp hz hu).2.1
  refine ⟨hx.2.2.2.2,?_⟩
  have ha := strict_index (show z-1 < s-1 by omega)
  have hb := Nat.mul_lt_mul_of_pos_left ha
    (q_pos (by decide : 0 < 2) (by omega : 0 < s-1))
  rw [quot,show 2*(s-1)=3*(z-1) by omega,← quot 3 (z-1)] at hb
  have := Nat.lt_of_mul_lt_mul_right hb
  omega

theorem FirstTilt.half_unit (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hs : 2*s=3*z-1)
    (hj : a s = a (s-1)+1) :
    Q 2 s = Q 2 (s-1) ∧ Q 2 s = stepTwo s := by
  obtain ⟨hh,hk⟩ := h.half_upper hp hz hu hf hs
  have ht := (h.six_half_span hp hz hu hf hs).1
  have he := half_step_identity hh
  rw [hj,Nat.add_sub_cancel_left,Nat.mul_one] at he
  have ha := strict_index (show z-1 < s-1 by omega)
  have hv : Q 2 s = Q 2 (s-1) := by
    by_contra! hg
    have := Nat.le_mul_of_pos_left (a (s-1)) (by omega : 0 < Q 2 (s-1)-Q 2 s)
    omega
  rw [hv,Nat.sub_self,Nat.zero_mul] at he
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.half_step_identity
#print axioms A211384Rounding.LastFall.FirstTilt.half_upper
#print axioms A211384Rounding.LastFall.FirstTilt.half_unit
