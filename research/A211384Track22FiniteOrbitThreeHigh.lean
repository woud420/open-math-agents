import A211384Track22FiniteOrbitThreeCharge

/-!
# A quadratic lower bound on the three shared quotient factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_three_high (h : Peak p p (r*s*x)) (hz : 27≤r*s*x)
    (hs : (test p p (r*s*x)).oneSided (a (r*s*x-1)+2)) (hf : (test p p (r*s*x)).fits (a (r*s*x-1)+2))
    (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1))
    (hr : r≤p) (ht : s≤p) (hp : p≤x) (he : OriginTriangleFit p r s) :
    a (r*s*x-1)^2*a (p*x)<252*originTriangle p r s x := by
  have h₀ := h.pair.left.large
  have ha := (h.tall_either hz hs hf hh).elim id id
  obtain ⟨hx,hu,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hv := h.equal_cube hz hs hf hh
  rw [←hx] at hv
  unfold TallJump at ha
  rw [←hu] at ha
  have hj : p*(r*s*x-1)≤p*(r*s*x)-1 := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hd := le_trans (Nat.mul_le_mul_left _ (term_mono hj)) ha.le
  have hg := h.orbit_three_charge hr ht hp he hz hd
  apply Nat.lt_of_mul_lt_mul_left (a:=a (r*s*x-1))
  have hk := Nat.mul_le_mul_right (a (p*x)) hv.le
  nlinarith only [hk,hg]

theorem Peak.orbit_three_meeting (h : Peak p p (r*s*x)) (hz : 27≤r*s*x)
    (hs : (test p p (r*s*x)).oneSided (a (r*s*x-1)+2)) (hf : (test p p (r*s*x)).fits (a (r*s*x-1)+2))
    (hh : a (r*s*x-1)<2*(slots p p (r*s*x)+1))
    (hr : IsPrime r) (ht : IsPrime s) (hl : r<s) (hu : s<p)
    (hp : p≤x) (he : OriginTriangleFit p r s)
    (hb : 252*(Nat.lcmUpto b^((p*p*x).log2+2))^3≤a (r*s*x-1)^2*a (p*x)) :
    OriginTriangleTwin p r s x b := by
  have hv := h.pair.left.large
  exact origin_triangle_meet h.pair.left hr ht hl hu (by omega)
    (Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hb (h.orbit_three_high hz hs hf hh
      (by omega) hu.le hp he)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_three_high
#print axioms A211384Rounding.Peak.orbit_three_meeting
