import A211384Track22ActualShiftFour
import A211384Track22InterpPackThirtySeven

/-!
# An explicit product comparison using a grid of thirteens
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem shift_grid (h : Prior n) (hl : 96 ≤ s) (hr : 1 ≤ b)
    (hv : b ≤ 7) (hx : b ≤ r) (ht : 2*(r*(s+25)) ≤ b*i) (hn : i < n) :
    a r*a s < a i := by
  obtain ⟨u,hu,ho,hs,hh⟩ := odd_above (by decide : 0 < 13) (by omega : 0 < s)
  obtain ⟨v,hw,ha,hb⟩ := ceil_mul (by decide : 0 < 13) (by omega : 0 < r)
  have hf : b*v ≤ r := by
    by_cases he : v=1
    · rwa [he,Nat.mul_one]
    have := Nat.mul_le_mul_right v hv
    omega
  let t := u*(v*13)
  have hd : 2*t ≤ i := by
    have ht' := Nat.mul_le_mul hf (show u*13 ≤ s+25 by omega)
    rw [Nat.mul_assoc b,show v*(u*13)=t by unfold t;ac_rfl] at ht'
    have he := (Nat.mul_le_mul_left 2 ht').trans ht
    rw [Nat.mul_left_comm] at he
    exact Nat.le_of_mul_le_mul_left he hr
  have hz : s ≤ t := hs.trans (by
    unfold t
    rw [Nat.mul_left_comm]
    exact Nat.le_mul_of_pos_left _ hw)
  have hg := h.product hu hw (by decide : 1 < 13) (.inl ho) (by change t < n;omega)
  have hm := (Nat.mul_le_mul (term_mono hs) (term_mono ha)).trans hg
  rw [show a 13=25 by decide, Nat.mul_comm (a s)] at hm
  change a r*a s ≤ a t*25 at hm
  have hh' := Nat.mul_le_mul_right (a t)
    (h.pack_thirtySeven (show 96 ≤ t by omega) (by omega))
  rw [quot] at hh'
  have := term_mono hd
  have := positive (show 0 < t by omega)
  omega

theorem shift_grid_two (h : Prior n) (hl : 625 ≤ s) (hx : 5 ≤ r)
    (ht : 5*i ≤ 12*j) (he : r*s=i) (hn : j < n) :
    a r*a s < a j := by
  have hh := Nat.mul_le_mul_left r (show 24*(s+25) ≤ 25*s by omega)
  rw [Nat.mul_left_comm r 24,Nat.mul_left_comm r 25,he] at hh
  exact shift_grid h (by omega) (by decide : 1 ≤ 5) (by decide) hx (by omega) hn

theorem shift_grid_three (h : Prior n) (hl : 525 ≤ s) (hx : 7 ≤ r)
    (ht : 3*i ≤ 10*j) (he : r*s=i) (hn : j < n) :
    a r*a s < a j := by
  have hh := Nat.mul_le_mul_left r (show 20*(s+25) ≤ 21*s by omega)
  rw [Nat.mul_left_comm r 20,Nat.mul_left_comm r 21,he] at hh
  exact shift_grid h (by omega) (by decide : 1 ≤ 7) (by decide) hx (by omega) hn

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shift_grid
#print axioms A211384Rounding.LastFall.shift_grid_two
#print axioms A211384Rounding.LastFall.shift_grid_three
