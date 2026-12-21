import A211384Track22FiniteOrbitSourceCost
import A211384Track22FiniteCofaceReflectCut

/-!
# An uncancelled multiplier at each step of a divisor chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_source_edge (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hd : 0<d) (hl : 24*i*d≤q) (hx : 1<r) (he : z=d*(r*x)) :
    a (z-1)^(i-2)<residual (cofaceFree q z (r*x)) (cofaceFree q z x) := by
  have hv := Nat.pos_of_mul_pos_left (show 0<d*(r*x) by omega)
  have ha := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  exact orbit_source_cost (Nat.pos_of_mul_pos_left hv) hv
    (Nat.zero_lt_of_lt h.pair.right.large) (by omega)
    (h.orbit_source_window (by omega) hp hq hw hd hl hx he) ha hi

theorem orbit_source_force (hq : IsPrime q) (hx : 0<x) (hy : 0<y)
    (hd : y∣z) (hn : y<2^n) (hb : 0<b)
    (he : b^n<residual (cofaceFree q z y) (cofaceFree q z x)) :
    ∃ u,0<u ∧ u∣y ∧ ¬u∣x ∧ ¬originPiece q (a z) u∣b := by
  have hp := Nat.zero_lt_of_lt hq.large
  have h₁ := positive (Nat.mul_pos hp hy)
  by_contra! hv
  have hh : a (q*y)∣b^n*(cofaceFree q z x*a z) := by
    apply origin_chain_pay hq hy hn (Nat.dvd_mul_left_of_dvd (divides hd) _)
    intro u hu ht
    by_cases hl : u∣x
    · have h₃ := Nat.dvd_trans (divides (Nat.mul_dvd_mul_left q hl))
        ((residual_spec (v:=a z) (positive (Nat.mul_pos hp hx))).mp (Nat.dvd_refl _))
      exact origin_piece_zero hp hu h₃ b
    exact Nat.dvd_trans (origin_piece_drop hp hu (Nat.dvd_mul_left ..)) (hv _ hu ht hl)
  rw [←Nat.mul_assoc] at hh
  have h₄ := (residual_spec h₁).mpr hh
  exact Nat.not_le_of_gt he (Nat.le_of_dvd (Nat.pow_pos hb)
    ((residual_spec (coface_free_pos hp hy)).mpr h₄))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_source_edge
#print axioms A211384Rounding.orbit_source_force
