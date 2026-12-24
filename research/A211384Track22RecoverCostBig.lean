import A211384Track22RecoverCostSum

/-!
# An actual jump exceeding four times the term at the half endpoint
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.cost_big (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q) (hd : Q 2 (3*q) < Q 2 z)
    (ht : (2*z+2)/3 ≤ b) (hl : 4*b ≤ 3*z)
    (hw : 9*(2*b-z)+5 ≤ Q 2 b) :
    ∃ i, z < i ∧ i ≤ 2*b ∧ Q 2 i < Q 2 (i-1) ∧
      a (2*b) ≤ 18*a i ∧ 4*a b < a i-a (i-1) ∧ ShiftTriple i := by
  by_contra hh
  have hm := cost_sum h (by omega) hl hh
  have ha := (h.slow_base hp (by omega) (by omega) hd).trans_le
    (Nat.mul_le_mul_left _ (term_mono ht))
  have hv := jump_cost (by omega : 0 < z) (by decide : 0 < 2) (by omega : z ≤ 2*b)
  have hs := (term_mono (by omega : 2*(2*b) ≤ 3*z)).trans_lt
    (h.slow_middle hp (by omega) hu hd)
  have hx := hv.trans (Nat.mul_le_mul_right _ hs.le)
  rw [Nat.mul_comm 2 (a (2*z)),Nat.mul_assoc] at hx
  have hh' := Nat.le_of_mul_le_mul_left hx (positive (by omega))
  have hb := Nat.mul_le_mul_right (a b) hw
  rw [Nat.add_mul,Nat.mul_assoc,quot] at hb
  rw [Nat.mul_left_comm (2*b-z) 4] at hm
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.cost_big
