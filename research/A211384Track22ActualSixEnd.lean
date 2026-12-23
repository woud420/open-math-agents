import A211384Track22ActualSixGrid

/-!
# A one-unit margin before the last fall
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.six_pre_price (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hu : Q 2 z ≤ Q 2 (3*z-1)) :
    (Q 2 (3*z-1)-Q 2 z)*(Q 3 z-4) <
      (4-(Q 3 z-Q 3 (2*z)))*Q 2 z := by
  let v := Q 2 (3*z-1)-Q 2 z
  have he : Q 2 (3*z-1)=Q 2 z+v := by unfold v;omega
  have hz := hp.two_le
  have hc := cost (by decide : 0 < 2) (by omega : 3 ≤ 3*z)
    (le_refl (Q 2 (3*z-1))) (le_refl _)
  have hb := (Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le hc
  have hh : (Q 3 z-4)*a z ≤ a (3*z-1) := by
    rw [Nat.sub_mul,quot]
    have hh' := Nat.mul_le_mul_right (a z) (six_price hp).1
    rw [pitch (by decide : 1 < 3) hp.pos] at hh'
    have := step_le (by omega : 3 ≤ 3*z)
    omega
  have hl := (Nat.mul_le_mul_left _ hh).trans_lt hb
  rw [←quot 3 z,←Nat.mul_assoc,←Nat.mul_assoc,he] at hl
  have hd := Nat.lt_of_mul_lt_mul_right hl
  rw [Nat.add_mul,Nat.mul_sub (Q 2 z)] at hd
  have hw := h.six_balance
  rw [Nat.sub_mul] at hw
  have hs := Nat.mul_le_mul_right (Q 3 z) h.six_loss.1.le
  rw [Nat.sub_mul 4,Nat.mul_comm 4]
  change v*(Q 3 z-4) < _
  omega

theorem FirstTilt.six_pre_level (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z ≤ Q 2 (3*z-1)) :
    Q 2 (3*z-1) = Q 2 z ∨
    (Q 2 (3*z-1) = Q 2 z+1 ∧ Q 3 z = 2*Q 2 z) := by
  have hn := h.six_eq
  have hs := h.by_two hz (by omega)
  rw [←quot] at hs
  have h₂ := Nat.le_of_mul_le_mul_right hs (positive hp.pos)
  have hh := h.six_pre_price hp hu
  rcases h.six_options hp hu with ⟨_,ha,hb⟩|⟨_,ha,hb⟩|⟨_,ha,hb⟩
  · rw [ha] at hh
    by_contra! he
    have ht := Nat.mul_le_mul_right (Q 3 z-4)
      (show 2 ≤ Q 2 (3*z-1)-Q 2 z by omega)
    omega
  · rw [ha] at hh
    by_contra! he
    have := Nat.le_mul_of_pos_left (Q 3 z-4) (show 0 < Q 2 (3*z-1)-Q 2 z by omega)
    omega
  rw [ha] at hh
  by_contra! he
  have := Nat.le_mul_of_pos_left (Q 3 z-4)
    (show 0 < Q 2 (3*z-1)-Q 2 z by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_pre_price
#print axioms A211384Rounding.LastFall.FirstTilt.six_pre_level
