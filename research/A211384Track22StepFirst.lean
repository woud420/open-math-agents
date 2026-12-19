import A211384Track22StepOrigin

/-!
# The first rounded multiple forces a reset at the top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem step_upper {U V : Nat} (hw : 2*m≤w) (hw₀ : 0<w) (hu : U*w≤u*(w+2))
    (hv : V*w≤y) (hx : x*m≤u*y) :
    m*(U*V*w+x)≤(m+2)*(u*y) := by
  have hh : m*U≤(m+1)*u := by
    apply Nat.le_of_mul_le_mul_right _ hw₀
    have h₁ := Nat.mul_le_mul_left m hu
    rw [Nat.mul_left_comm m u,Nat.mul_add,Nat.mul_comm m 2] at h₁
    rw [Nat.mul_assoc,Nat.succ_mul,Nat.add_mul,Nat.mul_assoc m u,Nat.mul_left_comm m u]
    exact Nat.le_trans h₁ (by rw [Nat.mul_add];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _)
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_assoc (m*U),Nat.succ_mul (m+1)]
  exact Nat.add_le_add (by rw [←Nat.mul_assoc (m+1)];exact Nat.mul_le_mul hh hv)
    (by rwa [Nat.mul_comm m x])

theorem Peak.step_first (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ht : (test p q z).first (a (z-1)+2)<2*K p z) :
    slots p q z=1 ∧ a (p*q*z)=modulus (p*q*z) := by
  have hc := h.crossing (by omega)
  have hk := pitch_pos hc.hp (by omega : 0<z)
  have hd := pitch_pos hc.hq (by omega : 0<z)
  have he := reset_quotient (hc.ridge_reset (by omega) hs hf).1
  have hg : G p q z∣K p z := by rw [←he];exact Nat.gcd_dvd_left ..
  have hh := (Test.oneSided_previous hs hk hd hc.left_positive (by omega) hf hc.valid).1
  simp only [test] at hh
  have hu : Q p (z-1)*a (z-1)≤K p z*(a (z-1)+2) := by
    rw [quot]
    refine Nat.le_trans (term_mono (prev_index hc.hp (by omega))) ?_
    exact Nat.le_of_not_lt fun hl => Nat.not_le_of_lt ht
      (ridge_large_side hk (by omega) hg (Nat.le_of_lt hl))
  have hw := above (by omega : 1<z-1)
  have hx := h.step_origin (by omega)
  rw [he] at hx
  have hi := step_upper (by omega : 2*12≤a (z-1)) (by omega) hu
    (by rw [quot];exact term_mono (prev_index hc.hq (by omega)) :
      Q q (z-1)*a (z-1)≤a (q*z-1)) (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hx)
  apply hc.step_top
  apply Nat.le_of_not_lt
  intro hj
  have hv := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hh (by decide : 0<12))
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hi)
  rw [show 12*(T p q z*(K p z*(2*a (q*z-1))))=24*T p q z*(K p z*a (q*z-1)) by
    rw [show 24=12*2 by decide];ac_rfl,←Nat.mul_assoc (G ..),Nat.mul_comm _ (12+2)] at hv
  have := Nat.lt_of_mul_lt_mul_right hv
  have := hc.step_slots hj
  omega

end A211384Rounding
#print axioms A211384Rounding.step_upper
#print axioms A211384Rounding.Peak.step_first
