import A211384Track22FiniteGreedyOriginWideTriangleLow

/-!
# Descent for a repeated side below thirty-seven in the absence of a large common multiplier power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginTwin.foreign (h : OriginTwin p r x b) (hn : p*r*x=n) (hp : 0<p)
    (hh : 0<n) :
    ∃ j,j∣n ∧ j<n ∧ OriginSharedForeign n j b := by
  obtain ⟨t,w,u,v,ht,hw,hb,hu,hu',_,hv',ha,hc,hm,hm',_⟩ := h
  have h₁ : p*u∣n := by
    rw [←hn,Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left_of_dvd hu' _)
  have h₂ : r*v∣n := by
    rw [←hn,Nat.mul_comm p r,Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left_of_dvd hv' _)
  have h₃ := Nat.lt_of_le_of_ne (Nat.le_of_dvd hh h₂) (fun h'=>ha (h' ▸ h₁))
  exact ⟨r*v,h₂,h₃,p*u,t,w,⟨Nat.mul_pos hp hu,h₁,ha,hc⟩,ht,hw,hb,hm,hm'⟩

theorem OriginTriangleAt.foreign (h : OriginTriangleAt p z r s b)
    (hp : 0<p) (hz : 0<z) :
    OriginAnyCollision p z b := by
  obtain ⟨x,hx,h₁⟩ := h
  subst z
  have hn := Nat.mul_pos (Nat.mul_pos hp hp) hz
  have hr := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hz)
  have hs := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hz)
  rcases h₁ with h₁|h₁|h₁
  · exact h₁.foreign (by ac_rfl) hr hn
  · exact h₁.foreign (by ac_rfl) hs hn
  exact h₁.foreign (by ac_rfl) hs hn

theorem Peak.origin_triangle_low_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (he : ¬EightFactors z) (hp : p<37)
    (hb : 36*(Nat.lcmUpto b^((p*p*z).log2+2))^3≤a (z-1))
    (hl : ¬OriginAnyCollision p z b) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc⟩ := h.origin_triangle_low hz hs hf hh he hp hb
  exact hl (hc.foreign (Nat.zero_lt_of_lt h.pair.left.large) (by omega))

end A211384Rounding
#print axioms A211384Rounding.OriginTwin.foreign
#print axioms A211384Rounding.OriginTriangleAt.foreign
#print axioms A211384Rounding.Peak.origin_triangle_low_descent
