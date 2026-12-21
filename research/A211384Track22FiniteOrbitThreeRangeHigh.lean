import A211384Track22FiniteOrbitThreeRange

/-!
# A lower bound for the lcm independent of overlap between the pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_range_charge (h : Peak p p (r*s*x))
    (hr : r≤p) (hs : s≤p) (hp : p≤x) (hf : OriginTriangleFit p r s)
    (hz : 27≤r*s*x)
    (hd : a (r*s*x-1)*a (p*(r*s*x-1))≤7*a (p*(r*s*x))) :
    a (r*s*x)*a (p*x)<7*a (r*s*x-1)*orbitTriangleRange p r s x^2 := by
  have hv := h.orbit_three_range hr hs
  have ha := lt_of_lt_of_le hv (Nat.mul_le_mul_left _ (h.orbit_three_fit hp hf))
  have hb := Nat.mul_lt_mul_of_pos_left ha (positive (by omega : 0<r*s*x-1))
  have he := Nat.mul_le_mul_right (orbitTriangleRange p r s x^2 * a (r*s*x-1)^2) hd
  apply Nat.lt_of_mul_lt_mul_left (a:=a (p*(r*s*x))*a (r*s*x-1))
  nlinarith only [hb,he]

theorem Peak.orbit_range_high (h : Peak p p (r*s*x)) (hz : 27≤r*s*x)
    (hs : (test p p (r*s*x)).oneSided (a (r*s*x-1)+2)) (hf : (test p p (r*s*x)).fits (a (r*s*x-1)+2))
    (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1))
    (hr : r≤p) (ht : s≤p) (hp : p≤x) (he : OriginTriangleFit p r s) :
    a (r*s*x-1)^2*a (p*x)<252*orbitTriangleRange p r s x^2 := by
  have h₀ := h.pair.left.large
  have ha := (h.tall_either hz hs hf hh).elim id id
  obtain ⟨hx,hu,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hv := h.equal_cube hz hs hf hh
  rw [←hx] at hv
  unfold TallJump at ha
  rw [←hu] at ha
  have hj : p*(r*s*x-1)≤p*(r*s*x)-1 := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hd := le_trans (Nat.mul_le_mul_left _ (term_mono hj)) ha.le
  have hg := h.orbit_range_charge hr ht hp he hz hd
  apply Nat.lt_of_mul_lt_mul_left (a:=a (r*s*x-1))
  have hk := Nat.mul_le_mul_right (a (p*x)) hv.le
  nlinarith only [hk,hg]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_range_charge
#print axioms A211384Rounding.Peak.orbit_range_high
