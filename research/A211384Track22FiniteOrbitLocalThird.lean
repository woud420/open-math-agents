import A211384Track22FiniteOrbitLocalRest

/-!
# The remaining multipliers after deleting any factor at least three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_third_fit (hi : 2≤ i) (hq : 32*i^2≤q)
    (he : z=r*x) (hr : 3≤r) :
    2^1*(q*x+3*(i*(z-1)))≤q*z+i*(z-1) := by
  have hh := Nat.le_self_pow (by decide : (2:Nat)≠0) i
  have hl := Nat.mul_le_mul_right (z-1) (by omega : 15*i≤q)
  have ht := Nat.mul_le_mul_left q (Nat.sub_le z 1)
  have hu := Nat.mul_le_mul_left q (show 3*x≤z by rw [he];exact Nat.mul_le_mul_right _ hr)
  rw [Nat.mul_left_comm q] at hu
  rw [Nat.mul_assoc] at hl
  omega

theorem Peak.orbit_third (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 32*i^2≤p) (hq : 32*i^2≤q)
    (hw : 8*i≤z-1) (he : z=r*x) (hr : 3≤r) :
    a (z-1)^(i-2)*Nat.gcd (a (q*x)) (a z)≤trimFuel q z x := by
  obtain ⟨ha,_,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₀ := h.modulus_square_high hz hs hf hh
  rw [←ha] at h₀
  have hd : x∣z := ⟨r,he.trans (Nat.mul_comm ..)⟩
  have hl := h.orbit_local_rest hi hp hq (by omega : z-1<z)
    (by rw [show z-(z-1)=1 by omega,Nat.mul_one];exact hw)
    hd (orbit_third_fit hi hq he hr) h₀.le (by omega) hb
  rwa [Nat.mul_one] at hl

theorem Peak.orbit_third_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 32*i^2≤p) (hq : 32*i^2≤q)
    (hw : 8*i≤z-1) (he : z=r*x) (hr : 3≤r)
    (hl : trimFuel q z x<a (z-1)^(i-2)*Nat.gcd (a (q*x)) (a z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge (h.orbit_third hz hs hf hh hi hp hq hw he hr) hl

end A211384Rounding
#print axioms A211384Rounding.orbit_third_fit
#print axioms A211384Rounding.Peak.orbit_third
#print axioms A211384Rounding.Peak.orbit_third_descent
