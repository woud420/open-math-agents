import A211384Track22FiniteOrbitRangePay

/-!
# A direct growth lower bound on the lcm of the three gcds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_range_top (h : Peak p p (r*s*x)) (hz : 27≤r*s*x)
    (hs : (test p p (r*s*x)).oneSided (a (r*s*x-1)+2))
    (hf : (test p p (r*s*x)).fits (a (r*s*x-1)+2))
    (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1))
    (hr : 1<r) (hl : r<s) (hm : 3*s≤p)
    (hi : 0< i) (hp : 24*(i*i)≤p)
    (hc : p≤x) (he : OriginTriangleFit p r s) :
    a (r*s*x-1)^(3*i+2)<orbitTriangleRange p r s x^2 := by
  have hy := (h.high_slot (by omega) hs hf hh).1
  have hv := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hv
  have h₁ := above (by omega : 1<r*s*x-1)
  have h₂ := Nat.le_mul_of_pos_left i hi
  have h₃ := Nat.mul_le_mul (show 24≤p by omega) hc
  have h₄ := above (by omega : 1<p*x)
  exact orbit_range_pay (by omega) (by omega) hv (h.orbit_range_strong hz hs hf hh
    hr hl hm hi hp hc he)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_range_top
