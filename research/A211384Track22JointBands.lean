import A211384Track22JointProject

/-!
# Excluding bands just below every divisor multiple in a simultaneous reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.joint_band (h : Peak p q (r*x)) (hr : 1<r)
    (hp : p≠2) (hx : 0<x) (hz : 3≤r*x)
    (hs : share p q (r*x) (a (r*x-1)+2))
    (hf : (test p q (r*x)).fits (proposal a (r*x) 1 (r*x)))
    (hl : q<p*r) : q*x<p*(r*x-1) := by
  have hm := Nat.mul_lt_mul_of_pos_right hl hx
  rw [Nat.mul_assoc p r] at hm
  apply Nat.lt_of_not_ge
  intro he
  have hu := h.joint_fall hr (.inl hp) hx hz hs hf
    (by have := h.pair.left.large;omega : 0<p) (.inl hp) he
  have := (h.crossing hz).joint_close hs
  have := term_mono (by omega : q*x≤p*(r*x)-1)
  omega

theorem Peak.joint_bands (h : Peak p q z) (hp : p≠2) (hz : 3≤z)
    (hs : share p q z (a (z-1)+2)) (hf : (test p q z).fits (proposal a z 1 z))
    (hd : r∣z) (hl : q<p*r) : p*r*z>q*z+p*r := by
  obtain ⟨x,he⟩ := hd
  subst z
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hr := Nat.pos_of_mul_pos_right (by omega : 0<r*x)
  have hh : q*x<p*(r*x-1) := by
    by_cases ht : r=1
    · subst r
      simp only [Nat.one_mul,Nat.mul_one] at *
      have hj := (h.crossing hz).triple_reset hs hf
      have hv := (h.symm.crossing hz).reset hj.2.2.2 hj.2.2.1
        (proposal_pos (a:=a) (i:=x) (d:=1) (z:=x))
      exact (h.symm.crossing hz).joint_separated (share_swap hs) hv h.pair.left hl
    exact h.joint_band (by omega) hp hx hz hs hf hl
  have hi := Nat.mul_lt_mul_of_pos_left hh hr
  rw [Nat.mul_left_comm r q x,Nat.mul_left_comm r p,
    Nat.mul_sub r (r*x) 1,Nat.mul_one,Nat.mul_sub,←Nat.mul_assoc p r] at hi
  omega

theorem Peak.joint_prime_gap (h : Peak p q z) (hp : p≠2) (hz : 3≤z)
    (hs : share p q z (a (z-1)+2)) (hf : (test p q z).fits (proposal a z 1 z))
    (hl : q<p*z) : q<p*(z-1) := by
  have := h.joint_bands hp hz hs hf (Nat.dvd_refl _) hl
  apply Nat.lt_of_mul_lt_mul_right (a:=z)
  rw [Nat.mul_sub p z 1,Nat.mul_one,Nat.sub_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_band
#print axioms A211384Rounding.Peak.joint_bands
#print axioms A211384Rounding.Peak.joint_prime_gap
