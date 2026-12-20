import A211384Track22FiniteCornerHeight

/-!
# The four reduced denominators after the actual greedy choice
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerEdges (p q z i j t : Nat) :=
  ∀ r s, 1<r → 1<s → r∣z/i → s∣z/j →
    ∃ w, z=r*(s*w) ∧ t∣lossDiv p r (q*(s*w)) ∧ t∣lossDiv q s (p*(r*w)) ∧
      t∣lossDiv r s (p*(q*w))

theorem corner_edge (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (h : u∣requirement p q z) (ht : t∣residual u (multiplier (p*q*z))) :
    t∣lossDiv p q z := by
  rw [need_greedy hp hq hz]
  have hv := requirement_pos hp hq hz
  exact Nat.dvd_trans ht (corner_strip_pair hv (Nat.pos_of_dvd_of_pos h hv) h)

theorem corner_edges (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (he : CornerRectangle p q z i j u)
    (ht : t∣residual u (multiplier (p*q*z))) :
    CornerEdges p q z i j t := by
  intro r s hr hs hd hv
  obtain ⟨w,hw,h₁,h₂,h₃⟩ := he r s hr hs hd hv
  subst z
  have hy := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hz)
  have hr' := Nat.zero_lt_of_lt hr
  have hs' := Nat.zero_lt_of_lt hs
  refine ⟨w,rfl,corner_edge hp hr' (Nat.mul_pos hq (Nat.mul_pos hs' hy)) h₁ ?_,
    corner_edge hq hs' (Nat.mul_pos hp (Nat.mul_pos hr' hy)) h₂ ?_,
    corner_edge hr' hs' (Nat.mul_pos hp (Nat.mul_pos hq hy)) h₃ ?_⟩
  all_goals
    convert ht using 3
    ac_rfl

theorem corner_settled (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hb : CornerLower p q z b)
    (ht : t∣cornerKept p q z (b*b*multiplier (p*q*z)) i j) (hh : 1<t) :
    Nat.lcm i j=z ∧ CornerEdges p q z i j t := by
  have hu := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi hj) (requirement_pos hp hq hz)
  have hv := Nat.dvd_trans ht (Nat.gcd_dvd_left ..)
  rw [cornerAfter,residual_cancel hu] at hv
  have h₁ := Nat.dvd_trans hv (residual_dvd ..)
  have he : Nat.lcm i j=z := by
    by_contra hn
    have ha := Nat.dvd_trans (corner_common hp hq hz hb.1 hi hj hn) (Nat.dvd_mul_left b b)
    have hc : t∣1 := Nat.dvd_trans h₁ ((residual_spec hu).mpr (by rw [Nat.one_mul];exact ha))
    exact Nat.ne_of_gt hh (Nat.eq_one_of_dvd_one hc)
  exact ⟨he,corner_edges hp hq hz (corner_rectangle hp hq hz hi hj hb he (Nat.dvd_refl _)) hv⟩

end A211384Rounding
#print axioms A211384Rounding.corner_edge
#print axioms A211384Rounding.corner_edges
#print axioms A211384Rounding.corner_settled
