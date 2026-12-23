import A211384Track22RecoverTriEven

/-!
# Charging the last drop to the tripling quotient of the prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_debit (h : FirstTie n z (2*z) (3*q))
    (hz : z < q) (hm : modulus (3*q) ≤ k*a q) :
    (Q 2 (3*q-1)-Q 2 (3*q))*Q 3 q < k*Q 2 (3*q-1) := by
  have := h.after_two
  obtain ⟨_,hd,hj,_⟩ := h.tri_chain hz
  have hh := immediate_cost (by decide : 0 < 2) (by omega : 3 ≤ 3*q)
    (le_refl _) (hd.trans_lt hj)
  have ht := ((Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le hh).trans_le
    (Nat.mul_le_mul_left _ hm)
  rw [←quot 3 q,←Nat.mul_assoc,←Nat.mul_assoc (Q 2 (3*q-1)),
    Nat.mul_comm (Q 2 (3*q-1)) k] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

theorem tri_max (hd : r < s) (hg : r+k ≤ v) (hh : (s-r)*v < k*s) :
    s-r < k := by
  have hv := (Nat.mul_le_mul_left (s-r) hg).trans_lt hh
  rw [Nat.mul_add,Nat.sub_mul _ _ k,Nat.mul_comm s k,Nat.mul_comm r k] at hv
  have := Nat.mul_le_mul_left k hd.le
  exact Nat.lt_of_mul_lt_mul_right (show (s-r)*r < k*r by omega)

theorem FirstTie.tri_large (h : FirstTie n z (2*z) (3*q)) (hp : q.Prime)
    (hz : z < q) (hd : Q 2 (3*q)+4 ≤ Q 3 q) :
    Q 2 (3*q-1) - Q 2 (3*q) < 4 := by
  obtain ⟨_,ha,hb,_⟩ := h.tri_chain hz
  exact tri_max (ha.trans_lt hb) hd
    (h.tri_debit hz (semi_mod threePrime (prime_iff.mpr hp)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_debit
#print axioms A211384Rounding.LastFall.tri_max
#print axioms A211384Rounding.LastFall.FirstTie.tri_large
