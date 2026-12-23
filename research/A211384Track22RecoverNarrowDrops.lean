import A211384Track22RecoverNarrowLarge

/-!
# The earlier simultaneous crossing with a strict upper bound on its multiplier
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem joint_mult (hi : 3 ≤ i) (hd : DoubleFall i) (ht : i ≤ t)
    (hj : a t < b*(a i-a (i-1))) :
    multiplier i < b ∧ multiplier i ≤ Q 2 i ∧ multiplier i ≤ Q 3 i := by
  obtain ⟨h₁,h₂⟩ := hd
  have hx := step_le hi
  have hv := ((term_mono ht).trans_lt hj).trans_le
    (Nat.mul_le_mul_left b (by omega : a i-a (i-1) ≤ modulus i))
  rw [←multiplier_eq (by omega : 0 < i)] at hv
  have hu := ratio_floor (by decide : 0 < 2) hi
  have hh := ratio_floor (by decide : 0 < 3) hi
  unfold multiplier
  exact ⟨Nat.lt_of_mul_lt_mul_right hv,by omega,by omega⟩

theorem FirstTilt.seven_drops (h : FirstTilt n z (2*z) (7*q))
    (hy : 3*z < 7*q) (hp : q.Prime) (hq : 540 ≤ q) :
    ∃ i, z < i ∧ i ≤ 2*q ∧ ¬i.Prime ∧ DoubleFall i ∧
      a (2*q) < 29*(2*q-z)*(a i-a (i-1)) ∧
      multiplier i < 29*(2*q-z) ∧ multiplier i ≤ Q 2 i ∧ multiplier i ≤ Q 3 i := by
  have hm : modulus (7*q) ≤ 13*a q :=
    semi_mod (prime_iff.mpr (by decide : Nat.Prime 7)) (prime_iff.mpr hp)
  obtain ⟨hu,hv,_⟩ := h.shrink_seven hy hp hq
  have hn := h.floor
  have hh := h.by_two (by omega : 150 ≤ q) (by omega)
  have hl := h.joint_mass hy hu.le (by omega) (by omega) hm (by omega) hh le_rfl
  obtain ⟨i,h₁,h₂,hd,hg⟩ := joint_heavy hl
  have hf := joint_mult (by omega) hd h₂ hg
  have hi : ¬ i.Prime := by
    intro he
    rw [prime_step (prime_iff.mpr he) (by omega),Nat.add_sub_cancel_left,Nat.mul_one] at hg
    have := above (by omega : 1 < q)
    omega
  exact ⟨i,h₁,h₂,hi,hd,hg,hf⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.joint_mult
#print axioms A211384Rounding.LastFall.FirstTilt.seven_drops
