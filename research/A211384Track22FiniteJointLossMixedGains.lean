import A211384Track22FiniteJointLossSix
import A211384Track22FiniteCornerRiseRetain

/-!
# At a first decrease the competing denominators are all earlier strict increases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_gain_absent (h : Peak p q z) (hr : IsPrime r)
    (hs : IsPrime s) (hw : 1<w) (hz : z=r*(s*w)) (hu : r≠p) (hv : s≠q)
    (ht : IsPrime t) (hc : 0<c) (he : ¬OriginRise p q z (t^c)) :
    ¬t^c∣jointFive p q r s w := by
  have hw' := Nat.zero_lt_of_lt hw
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hs' := Nat.zero_lt_of_lt hs.large
  have h₁ := Nat.mul_pos hs' hw'
  have h₂ := Nat.mul_pos hr' hw'
  have h₃ := Nat.mul_pos hq hw'
  have h₄ := Nat.mul_pos hp hw'
  have hx := lt_index hs.large hw'
  have hy := lt_index hr.large hw'
  have hz' : z=s*(r*w) := by rw [hz,Nat.mul_left_comm]
  have h₅ : s*w<z := by rw [hz];exact lt_index hr.large h₁
  have h₆ : s*w∣z := by rw [hz];exact Nat.dvd_mul_left ..
  have ht' := Nat.one_lt_pow hc.ne' ht.large
  have hh := (h.origin_first_cost hw (lt_trans hx h₅)
    (Nat.dvd_trans (Nat.dvd_mul_left ..) h₆) ht' he).1
  have h₇ := (h.origin_first_cost (lt_trans hw hx) h₅ h₆ ht' he).1
  have h₈ := (h.origin_first_cost (lt_trans hw hy)
    (by rw [hz'];exact lt_index hs.large h₂) (by rw [hz'];exact Nat.dvd_mul_left ..) ht' he).1
  have h₉ := h.origin_second_cost hr hs.large hw' hz hu ht' he
  have he' : ¬OriginRise q p z (t^c) := by rw [OriginRise,Nat.mul_comm q p];exact he
  have h₁₀ := h.symm.origin_second_cost hs hr.large hw' hz' hv ht' he'
  have h₁₁ := loss_pos (q:=q) hp h₁
  have h₁₂ := loss_pos (q:=q) hp h₂
  have h₁₃ := loss_pos (q:=r) hp h₃
  have h₁₄ := loss_pos (q:=s) hq h₄
  intro hd
  rcases rise_two_powers (loss_pos hp hw') (Nat.lcm_pos
    (Nat.lcm_pos h₁₁ h₁₂) (Nat.lcm_pos h₁₃ h₁₄)) ht hd with h'|h'
  · exact hh h'
  rcases rise_two_powers (Nat.lcm_pos h₁₁ h₁₂) (Nat.lcm_pos h₁₃ h₁₄) ht h' with h'|h'
  · exact (rise_two_powers h₁₁ h₁₂ ht h').elim h₇ h₈
  exact (rise_two_powers h₁₃ h₁₄ ht h').elim (fun h' => h₉ (loss_flip hp hr' h₃ h'))
    (fun h' => h₁₀ (loss_flip hq hs' h₄ h'))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_gain_absent
