import A211384Track22RecoverGridResidue

/-!
# The two alternatives at a prime times seven
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def GapGrid (z q r b : ℕ) : Prop :=
  let k := residual (Q 2 q) (Q r q)
  Q 2 q ≤ (b-1)*G 2 r q ∨
    (Q 2 (r*q) = Q 2 z-Q 2 z%k ∧ Q 2 z%k = dropAt z (r*q) ∧
      Q 2 (r*q-1)%k = Q 2 (r*q-1)-Q 2 (r*q) ∧ 0 < Q 2 z%k ∧
      Q 2 z%k ≤ Q 2 (r*q-1)%k ∧ Q 2 (r*q-1)%k < b)

theorem FirstTilt.small_grid (h : FirstTilt n z (2*z) (r*q)) (hy : 3*z < r*q)
    (hp : q.Prime) (hq : 3 ≤ q) (hr : r = 3 ∨ r = 5 ∨ r = 7)
    (hl : q ≤ z) (hm : modulus (r*q) ≤ b*a q) :
    GapGrid z q r b := by
  rcases h.split_grid hy hl hm (small_binary_step hp hq hr).1 with hc|hc
  · left
    have hh := Nat.mul_le_mul_right (G 2 r q)
      (show residual (Q 2 q) (Q r q) ≤ b-1 by omega)
    unfold G at *
    rwa [residual_mul] at hh
  exact Or.inr hc

theorem FirstTilt.seven_grid (h : FirstTilt n z (2*z) (7*q)) (hy : 3*z < 7*q)
    (hp : q.Prime) (hq : 540 ≤ q) :
    Q 2 (7*q-1)-Q 2 (7*q) < 13 ∧ GapGrid z q 7 13 ∧ ¬13 ∣ a q := by
  have hm : modulus (7*q) ≤ 13*a q :=
    semi_mod (prime_iff.mpr (by decide : Nat.Prime 7)) (prime_iff.mpr hp)
  obtain ⟨_,hv,_⟩ := h.shrink_seven hy hp hq
  have hl : q ≤ z := by omega
  refine ⟨(h.full_charge hy hl hm).1,h.small_grid hy hp (by omega) (by omega) hl hm,?_⟩
  intro he
  have ht : modulus (7*q) ∣ a q := by
    by_contra hn
    obtain ⟨s,t,hs,hh,hd⟩ := missing_modulus hn
    rcases prime_two_factors hs (prime_iff.mpr (by decide : Nat.Prime 7)) (prime_iff.mpr hp)
      ⟨t,hh⟩ with ha|ha
    · subst s
      exact hd (by rw [← Nat.mul_left_cancel (by decide : 0 < 7) hh])
    subst s
    rw [Nat.mul_comm 7 q] at hh
    exact hd (by rw [←Nat.mul_left_cancel hp.pos hh];exact he)
  have := Nat.le_of_dvd (positive hp.pos) ht
  have := (Nat.le_mul_of_pos_left _ (h.loss_cost hy).1).trans_lt (h.less_jump hy).2
  have := term_mono hl
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.small_grid
#print axioms A211384Rounding.LastFall.FirstTilt.seven_grid
