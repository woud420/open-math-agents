import A211384Track22RecoverTriLift

/-!
# Less than four units for the full fall and at most two for the net loss
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_full (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q)
    (hm : modulus (3*q) ≤ k*a q) :
    (Q 2 (3*q-1)-Q 2 (3*q))*(Q 2 z+1) < Q 2 (3*q)*k ∧
    Q 2 (3*q-1) - Q 2 (3*q) < k ∧ Q 2 z - Q 2 (3*q)+2 ≤ k := by
  obtain ⟨_,hd,hj,_⟩ := h.tri_chain (by omega)
  have hh := (h.tri_lift hp hz hu).trans_le (term_mono (by omega : 3*(q-1) ≤ 3*q-1))
  have hs := step_le (by omega : 3 ≤ 3*q)
  have hc := old_cost (by decide : 1 < 2) (by omega) (hd.trans_lt hj)
  have hm' := Nat.mul_le_mul_left (Q 2 (3*q)) (by omega : a (3*q)-a (3*q-1) ≤ k*a q)
  have hz' := Nat.mul_lt_mul_of_pos_left hh
    (by omega : 0 < Q 2 (3*q-1)-Q 2 (3*q))
  rw [←Nat.mul_assoc] at hm' hz'
  have ht := Nat.lt_of_mul_lt_mul_right (show
    (Q 2 (3*q-1)-Q 2 (3*q))*(Q 2 z+1)*a q < Q 2 (3*q)*k*a q by omega)
  have hh' := Nat.mul_le_mul_right (Q 2 (3*q-1)-Q 2 (3*q))
    (show Q 2 (3*q) ≤ Q 2 z+1 by omega)
  rw [Nat.mul_comm (Q 2 z+1),Nat.mul_comm (Q 2 (3*q))] at hh'
  have := Nat.lt_of_mul_lt_mul_left ((Nat.mul_comm _ _).le.trans_lt (hh'.trans_lt ht))
  exact ⟨ht,by omega,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_full
