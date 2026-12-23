import A211384Track22RecoverNarrowCeiling

/-!
# The two paths to the same rounded target and the other semiprime endpoints
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.joint_force (h : FirstTilt n z (2*z) (7*q)) (hy : 3*z < 7*q)
    (hp : q.Prime) (hq : 4419 ≤ q)
    (hf : ∀ i, SevenLow z q i →
      min (bothBounds n 2 i (Q 2 i) (3*z-i)*a (3*z))
        (bothBounds n 3 i (Q 3 i) (2*z-i)*a (2*z)) < ceiling6 z) :
    Earlier n := by
  obtain ⟨i,hi⟩ := h.seven_low hy hp hq
  have hu := hi.hi
  have hl := hi.lo
  have hs := (h.shrink_seven hy hp (by omega)).2.1
  by_contra he
  exact (hf i hi).not_ge (h.shared_upper hy (by omega : 3 ≤ i) (by omega) he)

theorem FirstTilt.third_shrink (h : FirstTilt n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*((2*z+2)/3) ≤ q) :
    Shrink 115 140 ((2*z+2)/3) := by
  have hh := h.third_slow hp (by omega) hu (by omega) (by omega)
  have ht := (Nat.le_mul_of_pos_left _ (h.loss_cost (by omega)).1).trans_lt hh
  exact shrink_at seed_three ht (by decide) (by omega)

theorem FirstTilt.seven_short (h : FirstTilt n z (2*z) (7*q)) (hy : 3*z < 7*q)
    (hp : q.Prime) (hq : 540 ≤ q) : Shrink 13 22 q ∨ Shrink 13 22 (2*z) := by
  have hm : modulus (7*q) ≤ 13*a q :=
    semi_mod (prime_iff.mpr (by decide : Nat.Prime 7)) (prime_iff.mpr hp)
  obtain ⟨hu,hv,_⟩ := h.shrink_seven hy hp hq
  obtain ⟨_,_,hh⟩ := h.dual_low hy (by omega) hm
  have ha := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (h.loss_cost hy).1)).trans_lt hh
  rcases lt_or_ge (a z) (7*a q) with hl|hl
  · exact .inl (shrink_at seed_small hl (by decide) (by omega))
  right
  refine shrink_at seed_small (y:=7*q) ?_ (by decide) (by omega)
  by_contra! he
  have hg := (Nat.mul_le_mul hl he).trans_lt ha
  rw [Nat.mul_mul_mul_comm 7,Nat.mul_assoc 13] at hg
  exact (by decide : ¬7*7 < 13) (Nat.lt_of_mul_lt_mul_right hg)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.joint_force
#print axioms A211384Rounding.LastFall.FirstTilt.third_shrink
#print axioms A211384Rounding.LastFall.FirstTilt.seven_short
