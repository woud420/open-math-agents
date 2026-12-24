import A211384Track22RecoverDownRecord

/-!
# The last doubling quotient must beat every fixed multiple of the one at the prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_upper (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 4*z ≤ 3*q) :
    Q 3 q < 4*(Q 2 (3*q)+1) := by
  obtain ⟨_,hd,hj,_⟩ := h.tri_chain (by omega)
  have hh := immediate_cost (by decide : 0 < 2) (by omega : 3 ≤ 3*q)
    (show Q 2 (3*q)+1 ≤ Q 2 (3*q-1) by omega) (by omega)
  have ht := ((Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le hh).trans_le
    (Nat.mul_le_mul_left _ (show modulus (3*q) ≤ 4*a q from semi_mod threePrime (prime_iff.mpr hp)))
  rw [Nat.add_sub_cancel_left,Nat.one_mul,←quot 3 q,←Nat.mul_assoc,
    Nat.mul_comm (Q 2 (3*q)+1) 4] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

theorem tri_uniform (c : ℕ) : ∃ w, ∀ n z q, FirstTie n z (2*z) (3*q) →
    q.Prime → w ≤ z → 4*z ≤ 3*q →
    c*Q 2 q < Q 2 (3*q) ∧
    ∀ t, 3*z ≤ t → t < 3*q →
    c*Q 2 q < Q 2 t ∧ (¬ Earlier n → c*Q 2 q < bothBounds n 2 q (Q 2 q) (t-q)) := by
  obtain ⟨u,hu⟩ := tri_high (4*(c+1))
  refine ⟨u+6,?_⟩
  intro n z q h hp hz hq
  have hh := (hu n z q h hp (by omega) hq).trans (h.tri_upper hp (by omega) hq)
  have := q_pos (by decide : 0 < 2) hp.pos
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at hh
  refine ⟨by omega,?_⟩
  intro t ht hl
  obtain ⟨_,hd,hj⟩ := h.binary_band (by omega : z < q) le_rfl ht hl
  refine ⟨by omega,fun he => ?_⟩
  have hv := (h.all_returns (by omega : z < q) le_rfl ht hl he).2.1
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_upper
#print axioms A211384Rounding.LastFall.tri_uniform
