import A211384Track22FiniteOrbitRangeArithmetic

/-!
# Applying all repeated jumps to the common multiple at once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_range_strong (h : Peak p p (r*s*x)) (hz : 27≤r*s*x)
    (hs : (test p p (r*s*x)).oneSided (a (r*s*x-1)+2))
    (hf : (test p p (r*s*x)).fits (a (r*s*x-1)+2))
    (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1))
    (hr : 1<r) (hl : r<s) (hm : 3*s≤p)
    (hi : 0< i) (hp : 24*(i*i)≤p)
    (hc : p≤x) (he : OriginTriangleFit p r s) :
    a (r*s*x)^(2*i+1)*a (p*x)<28*orbitTriangleRange p r s x^2*a (r*s*x-1)^(2*i) := by
  have hp' := h.pair.left.large
  have hx : p<r*s*x := lt_of_le_of_lt hc (lt_index (by
    have := Nat.le_mul_of_pos_right r (show 0<s by omega)
    omega) (by omega))
  have h₁ : a (r*s*x)^i*a (p*(r*s*x))≤a (r*s*x-1)^i*a (p*p*(s*x)) := by
    rw [Nat.mul_assoc r]
    apply Peak.origin_bridge_even _ (by rwa [Nat.mul_assoc r] at hx) hr hi hp (by omega)
    rwa [Nat.mul_assoc r] at h
  have h₃ : a (r*s*x)^i*a (p*(r*s*x))≤a (r*s*x-1)^i*a (p*p*(r*x)) := by
    rw [Nat.mul_comm r s,Nat.mul_assoc s]
    apply Peak.origin_bridge_even _ (by rwa [Nat.mul_comm r s,Nat.mul_assoc s] at hx)
      (by omega) hi hp hm
    rwa [Nat.mul_comm r s,Nat.mul_assoc s] at h
  have ha := (h.tall_either hz hs hf hh).elim id id
  obtain ⟨_,hu,_⟩ := h.step_resets (by omega) (by omega) hs hf
  unfold TallJump at ha
  rw [←hu] at ha
  have hj : p*(r*s*x-1)≤p*(r*s*x)-1 := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hd := le_trans (Nat.mul_le_mul_left _ (term_mono hj)) ha.le
  exact orbit_range_arithmetic (positive (by omega))
    (h.orbit_range_bridge hr (by omega) hh) (le_trans
      (Nat.mul_le_mul_left _ (h.orbit_three_fit hc he))
      (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hd)) h₁ h₃

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_range_strong
