import A211384Track22ActualShiftFloor

/-!
# Two large jumps at a binary peak with widely separated prime scales
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem two_power_pitch (hr : r.Prime) (hk : 2^k < 2*z) :
    K 2 (r*2^k) ≤ a (4*z) := by
  have hh := Nat.dvd_trans (binary_pitch_power hr k) (residual_dvd ..)
  have ht := Nat.le_of_dvd
    (q_pos (by decide : 0 < 2) (Nat.pow_pos (n:=k) (by decide : 0 < 2))) hh
  have ha := Nat.le_mul_of_pos_right (Q 2 (2^k)) (positive
    (Nat.pow_pos (n:=k) (by decide : 0 < 2)))
  rw [quot] at ha
  exact (ht.trans ha).trans (term_mono (by omega))

theorem half_grid (h : Prior n) (hz : 313 ≤ z)
    (hs : 4*z*z ≤ s) (hn : s < n) : a (2*z)*a (4*z) < a s := by
  have hi := Nat.mul_le_mul_left (2*z) (show 4*z+25 ≤ 7*z by omega)
  apply shift_grid h (by omega) (by decide : 1 ≤ 7) (by decide) (by omega) _ hn
  exact (Nat.mul_le_mul_left 2 hi).trans (by
    rw [show 2*(2*z*(7*z))=7*(4*z*z) by
      rw [show 4=2*2 by decide];ac_rfl]
    exact Nat.mul_le_mul_left _ hs)

theorem isolated_extra (h : Peak 2 q z) (hp : z.Prime) (hz : 313 ≤ z)
    (hq : 8*z < q) (hd : Q 2 (q*z) < c) (hc : c ≤ Q 2 z)
    (hw : ¬repeatJump 2 z c ((q*z-1)/2)) :
    ∃ s, q*z=2*s+1 ∧ a z < a (2*s)-a (2*s-1) ∧ Q 2 (2*s) < Q 2 (2*s-1) ∧
      (a z < a s-a (s-1) ∨
      ∃ j, s < j ∧ j < 2*s ∧ Q 2 j < Q 2 (j-1) ∧
        a z < a j-a (j-1) ∧ a z < modulus j) := by
  obtain ⟨s,hy,hs,_,hh,hc',hu,hg,hd',_⟩ := binary_middle_or_even h hp hz (by omega) hd hc hw
  obtain ⟨k,r,hf,hr,_,hk,_⟩ := isolated_power h hp hz hq hd hc hw
  have hl := Nat.mul_lt_mul_of_pos_right hq hp.pos
  rw [show 8*z*z=2*(4*z*z) by rw [←Nat.mul_assoc 2,←Nat.mul_assoc]] at hl
  have ha := half_grid h.before hz (by omega : 4*z*z ≤ s) (by rw [Nat.mul_assoc];omega)
  have hx : K 2 s ≤ a (4*z) := by
    rw [show s=r*2^k by omega]
    exact two_power_pitch hr hk
  have hv := half_rate h.base (by omega) hd' hu hh hc hx ha.le
  have hw' := shifted_cost (by decide : 0 < 2) (by omega) hu hd'
    (by omega : 2*z ≤ 2*s) hc
  exact ⟨s,hy,hw'.1,hd'.trans_le hu,fast_half (by omega) hd' hc'
    ((Nat.mul_le_mul_right _ hh).trans hv.le) hv.le⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.two_power_pitch
#print axioms A211384Rounding.LastFall.half_grid
#print axioms A211384Rounding.LastFall.isolated_extra
