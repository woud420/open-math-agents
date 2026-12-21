import A211384Track22FiniteOrbitForkRun

/-!
# One small divisor cannot cover the large jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_fork_exclude (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q)
    (hj : 2≤ i) (ht : 0<t) (hl : t≤a (z-1)^(i-2))
    (hx : 0<x) (ha : 5*x≤4*y) :
    ¬cofaceFree q z y∣t*cofaceFree q z x := by
  have h₂ := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₂
  have h₃ := h.orbit_fork_run hi hp hq hw hd hg he (u:=q*x)
    (by rw [Nat.mul_left_comm 5,Nat.mul_left_comm 4];exact Nat.mul_le_mul_left _ ha)
  have hy := Nat.pos_of_mul_pos_left (show 0<d*y by omega)
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have h₄ := orbit_source_cost hx hy hq' (by omega) h₃ h₂ (by omega)
  intro hu
  have h₅ := Nat.le_of_dvd ht ((residual_spec (coface_free_pos hq' hy)).mpr hu)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_fork_exclude
