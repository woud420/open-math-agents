import A211384Track22FiniteGreedyOriginWideBridgeProduct

/-!
# An amplified bound on all three gcds up to one third of the repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_bridge_scale (hy : 36≤y) (hx : y^3<36*x)
    (hh : x^n<4*b*y^n) :
    y^n<4*b := by
  apply Nat.lt_of_mul_lt_mul_right (a:=y^n)
  have h₁ : y*y≤x := Nat.le_of_mul_le_mul_right
    (le_trans (le_of_eq (by ring : y*y*y=y^3))
      (le_trans hx.le (le_trans (Nat.mul_le_mul_right _ hy) (le_of_eq (Nat.mul_comm ..))))) (by omega)
  rw [←Nat.mul_pow]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left h₁ _) hh

theorem Peak.origin_bridge_strong (h : Peak p p (r*s*x)) (hz : 27≤r*s*x)
    (hs : (test p p (r*s*x)).oneSided (a (r*s*x-1)+2))
    (hf : (test p p (r*s*x)).fits (a (r*s*x-1)+2))
    (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1))
    (hr : 1<r) (hl : r<s) (hm : 3*s≤p)
    (hi : 0< i) (hp : 24*(i*i)≤p)
    (hc : p≤x) (he : OriginTriangleFit p r s) :
    a (r*s*x-1)^(2*i+1)<4*originTriangle p r s x := by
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
  have h₄ := h.origin_bridge_product hr (by omega) hh hc he h₁ h₃
  have ha := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  rw [Nat.two_mul]
  exact origin_bridge_scale (by have := step_base_size (by omega : 26≤r*s*x);omega)
    ha h₄

end A211384Rounding
#print axioms A211384Rounding.origin_bridge_scale
#print axioms A211384Rounding.Peak.origin_bridge_strong
