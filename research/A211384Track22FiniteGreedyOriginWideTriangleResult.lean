import A211384Track22FiniteGreedyOriginWideTriangleMeet

/-!
# Two short primes force a large collision or a smaller failure
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginTriangleAt (p z r s b : Nat) :=
  ∃ x, z=r*s*x ∧ OriginTriangleTwin p r s x b

theorem Peak.origin_triangle_at (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hr : r∈z.primeFactors) (ht : s∈z.primeFactors)
    (hl : r<s) (hm : s<p) (hc : p≤z/(r*s)) (he : OriginTriangleFit p r s)
    (hb : 36*(Nat.lcmUpto b^((p*p*(z/(r*s))).log2+2))^3≤a (z-1)) :
    OriginTriangleAt p z r s b := by
  have hr' := joint_orbit_factor hr
  have hs' := joint_orbit_factor ht
  obtain ⟨x,hx⟩ := (hr'.coprime hs' hl.ne).mul_dvd_of_dvd_of_dvd hr'.dvd hs'.dvd
  subst z
  have hp := h.pair.left
  have hr' := hr'.prime
  have hs' := hs'.prime
  have ht' := Nat.mul_pos (Nat.zero_lt_of_lt hr'.large) (Nat.zero_lt_of_lt hs'.large)
  rw [Nat.mul_div_cancel_left _ ht'] at hc hb
  have ha := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  have h₁ := h.origin_triangle_high (by omega) hm.le hc he
  have h₂ := lt_trans ha (Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0<36))
  rw [Nat.pow_succ _ 2,Nat.mul_comm _ (a (r*s*x-1)),←Nat.mul_assoc 36] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  refine ⟨x,rfl,origin_triangle_meet hp hr' hs' hl hm (by have := hp.large;omega) ?_⟩
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hb h₃)

theorem Peak.origin_triangle_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z)
    (hr : r∈z.primeFactors) (ht : s∈z.primeFactors)
    (hl : r<s) (hm : s<p) (hc : p≤z/(r*s)) (he : OriginTriangleFit p r s)
    (hb : 36*(Nat.lcmUpto b^((p*p*(z/(r*s))).log2+2))^3≤a (z-1))
    (hv : ¬OriginTriangleAt p z r s b) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=>hv
    (h.origin_triangle_at hz hs hf hh hr ht hl hm hc he hb)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_triangle_at
#print axioms A211384Rounding.Peak.origin_triangle_descent
