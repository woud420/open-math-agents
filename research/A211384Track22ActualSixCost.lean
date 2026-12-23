import A211384Track22ActualSixPair

/-!
# A large earlier jump or a strictly earlier exact equality
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.six_jump_alternative (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) :
    (Q 2 (3*(z-1)) = Q 2 (z-1) ∧ Q 3 (2*(z-1)) = Q 3 (z-1)) ∨
    (Q 2 (z-1)+3 ≤ Q 2 z ∧
     Q 2 z-3 ≤ a (2*z-1)-a (2*z-2) ∧ Q 2 z-3 ≤ modulus (2*z-1) ∧ ¬(2*z-1).Prime) := by
  by_cases hc : Q 2 z ≤ Q 2 (z-1)+2
  · exact .inl (h.six_repeat hp hz hu hf hc)
  have hw := h.six_binary_bound hz
  have ha := Nat.mul_le_mul_right (a z) (six_price hp).2
  rw [pitch (by decide : 1 < 2) hp.pos] at ha
  have hg := step_le (show 3 ≤ 2*z by omega)
  have hi := step_le (show 3 ≤ 2*z-1 by omega)
  have hx := prime_step (prime_iff.mpr hp) (by omega)
  rw [←quot 2 z,hx,Nat.mul_add,Nat.mul_one] at hg
  have hs := Nat.mul_le_mul_right (a (z-1)) (show Q 2 (z-1)+3 ≤ Q 2 z by omega)
  rw [Nat.add_mul,quot,show 2*(z-1)=2*z-2 by omega] at hs
  rw [show 2*z-1-1=2*z-2 by omega] at hi
  refine .inr ⟨by omega,?_,?_,fun h' => hc (h.six_lower_pair hp hz hu hf h').1⟩ <;> omega

theorem FirstTilt.six_exact_step (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hi : (2*z-1).Prime) (hj : (3*z-2).Prime) :
    a (n-3)-a (n-4) = a (2*z) := by
  obtain ⟨he,hb⟩ := h.six_second_prime hp hz hu hf hi hj
  have hn := h.six_eq
  have hv := (h.six_extra hp hz hu).2.1
  have ha := (h.six_lower_pair hp hz hu hf hi).2.2
  have ht := prime_step (prime_iff.mpr hj) (by omega)
  have hx := prime_step (prime_iff.mpr hp) (by omega)
  rw [show 3*z-2-1=3*(z-1) by omega,←quot] at ht
  have hi' := (six_prime_prev hp hz hi).1
  rw [show n-4=2*(3*z-2) by omega,show n-3=3*(2*z-1) by omega,←quot 2 (3*z-2),
    ←quot 3 (2*z-1),he,ha,ht,hi',Nat.mul_comm 2 (Q 2 z),Nat.mul_assoc,←Nat.mul_sub,
    ←quot 2 z]
  congr 1
  have hg := congrArg (· * a (z-1)) (show 2*Q 2 (z-1)=Q 3 (z-1)+1 by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hg
  rw [Nat.mul_add 2]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_jump_alternative
#print axioms A211384Rounding.LastFall.FirstTilt.six_exact_step
