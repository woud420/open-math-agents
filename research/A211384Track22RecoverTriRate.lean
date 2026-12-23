import A211384Track22RecoverTriFrame

/-!
# Eliminating the middle term in the two comparisons
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_thin (h : FirstTie n z (2*z) (3*q))
    (hz : z < b) (hu : b ≤ q) (hv : 2*q ≤ 3*b)
    (hd : 2 < d) (hm : 2*d ≤ z) (hf : b*(2*z) < (3*q+1)*d) :
    Q 2 d*(Q 2 q)^2 < (Q 3 q)^2 := by
  obtain ⟨hl,hr⟩ := h.tri_frame hz hu hv hd hm hf
  have ho := h.binary.2
  have hn := h.binary.1
  have hp := h.after_two
  have hh := Nat.mul_le_mul_right (a (3*q)) ho
  rw [quot,←hn] at hh
  have ht := hl.trans_le (Nat.mul_le_mul_right _ hh)
  have hs := Nat.mul_lt_mul_of_pos_left ht (q_pos (by decide : 0 < 2) (by omega : 0 < d))
  have hc := Nat.mul_lt_mul_of_pos_right hr (positive (by omega : 0 < 3*q))
  have h₁ : Q 2 d*(a (2*q)*a (2*q)) < a (3*q)*a (3*q) :=
    hs.trans (lt_of_eq_of_lt (by ac_rfl) hc)
  apply Nat.lt_of_mul_lt_mul_right (a:=a q*a q)
  rw [Nat.mul_assoc,pow_two,pow_two,Nat.mul_mul_mul_comm (Q 2 q) (Q 2 q),
    Nat.mul_mul_mul_comm (Q 3 q) (Q 3 q),quot,quot]
  exact h₁

theorem FirstTie.tri_ratio (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : z < b) (hu : b ≤ q) (hv : 2*q ≤ 3*b)
    (hd : 2 < d) (hm : 2*d ≤ z) (hf : b*(2*z) < (3*q+1)*d) :
    Q 2 d*(Q 2 q)^2 < (4*(Q 2 z+1))^2 := by
  obtain ⟨_,ha,hb,_⟩ := h.tri_chain (by omega)
  have hs := immediate_cost (by decide : 0 < 2) (by omega : 3 ≤ 3*q)
    (show Q 2 z+1 ≤ Q 2 (3*q-1) by omega) (by omega)
  have hv' := ((Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le hs).trans_le
    (Nat.mul_le_mul_left _ (show modulus (3*q) ≤ 4*a q from semi_mod threePrime (prime_iff.mpr hp)))
  have hh := (Nat.le_mul_of_pos_left _ (by omega : 0 < Q 2 z+1-Q 2 (3*q))).trans_lt hv'
  rw [← quot 3 q,← Nat.mul_assoc,Nat.mul_comm _ 4] at hh
  exact (h.tri_thin hz hu hv hd hm hf).trans_le
    (Nat.pow_le_pow_left (Nat.lt_of_mul_lt_mul_right hh).le _)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_thin
#print axioms A211384Rounding.LastFall.FirstTie.tri_ratio
