import A211384Track22ActualSixHalfFirst

/-!
# An exact jump budget without primality at the midpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.odd_budget (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hj : (2*z-1).Prime) :
    Q 2 (z-1) ≤ Q 2 (3*z-2) ∧
    (a (n-3)-a (n-4)) + Q 2 (3*z-2)*(a (3*z-2)-a (3*z-3)) +
      (Q 2 (3*z-2)-Q 2 (z-1))*a (3*z-3) = 3*Q 2 (z-1)*a (z-1)+2*Q 2 z := by
  have hn := h.six_eq
  have hl := (h.six_lower_pair hp hz hu hf hj).2.2
  have ht := (six_prime_prev hp hz hj).1
  have hv := (h.six_extra hp hz hu).2.1
  have hh := (h.six_pre_chain hp hz hu hf).1.trans
    (h.six_pre_chain hp hz hu hf).2.1
  have hi := Nat.mul_le_mul_right (a (3*z-3)) hh
  have ha := Nat.mul_le_mul_left (Q 2 (3*z-2)) (term_mono (show 3*z-3 ≤ 3*z-2 by omega))
  have hk := term_mono (show n-4 ≤ n-3 by omega)
  have hb : a (n-4)=Q 2 (3*z-2)*a (3*z-2) := by rw [quot];congr 1;omega
  have hx : a (n-3)=Q 2 (z-1)*a (3*z-3)+3*Q 2 (z-1)*a (z-1)+2*Q 2 z := by
    rw [show n-3=3*(2*z-1) by omega,←quot 3 (2*z-1),hl,ht,
      Nat.mul_add (2*Q 2 z),Nat.mul_one,show 3*z-3=3*(z-1) by omega,←quot 3 (z-1),
      ← hv,←hf,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_left_comm (Q 3 (z-1))]
  refine ⟨hh,?_⟩
  rw [Nat.sub_mul,Nat.mul_sub (Q 2 (3*z-2))]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.odd_budget
