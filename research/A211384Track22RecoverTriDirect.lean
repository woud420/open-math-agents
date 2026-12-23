import A211384Track22RecoverTriReturn

/-!
# A direct comparison that includes the boundary four times the base equals three times the prime minus one
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.tri_direct (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 4*z ≤ 3*q) :
    Q 2 z*a q < a (3*q-1) := by
  by_cases hb : 2*((2*z+2)/3) ≤ q
  · have hh := (h.tri_lift hp hz hb).trans_le (term_mono (by omega : 3*(q-1) ≤ 3*q-1))
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hh
  obtain ⟨d,hd⟩ := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hn := h.binary.1
  have hc := (h.previous (by omega : 1 < d) (by omega : 2*d ≤ q-1)
    (by omega : 3*d ≤ 2*z) (by omega : 3*q-1 < n) (by
      rw [hd,Nat.mul_right_comm,show 2*(2*z)=3*q-1 by omega,
        Nat.add_mul,Nat.one_mul]
      omega)).resolve_right (by omega)
  have hh := strict_index (by omega : d < z)
  have hj := strict_index (by omega : z < q-1)
  have hp' : a q*a d ≤ a (q-1)*a z := by
    rw [prime_step (prime_iff.mpr hp) (by omega),Nat.add_mul,Nat.one_mul]
    have hx := Nat.mul_le_mul_left (a (q-1)) (show a d+1 ≤ a z by omega)
    rw [Nat.mul_add,Nat.mul_one] at hx
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=a d)
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul_left _ hp').trans_lt
  rwa [Nat.mul_left_comm,quot]

theorem FirstTie.tri_all (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 4*z ≤ 3*q)
    (hm : modulus (3*q) ≤ k*a q) :
    Q 2 (3*q-1)-Q 2 (3*q) < k ∧ Q 2 z-Q 2 (3*q)+2 ≤ k := by
  obtain ⟨_,hd,hj,_⟩ := h.tri_chain (by omega)
  have hh := h.tri_direct hp hz hu
  have hs := step_le (by omega : 3 ≤ 3*q)
  have hc := old_cost (by decide : 1 < 2) (by omega) (hd.trans_lt hj)
  have hm' := Nat.mul_le_mul_left (Q 2 (3*q)) (by omega : a (3*q)-a (3*q-1) ≤ k*a q)
  have hz' := Nat.mul_lt_mul_of_pos_left
    ((Nat.mul_le_mul_right (a q) hd).trans_lt hh)
    (by omega : 0 < Q 2 (3*q-1)-Q 2 (3*q))
  rw [Nat.mul_left_comm] at hz'
  have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left
    (show Q 2 (3*q)*((Q 2 (3*q-1)-Q 2 (3*q))*a q) < Q 2 (3*q)*(k*a q) by omega))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_direct
#print axioms A211384Rounding.LastFall.FirstTie.tri_all
