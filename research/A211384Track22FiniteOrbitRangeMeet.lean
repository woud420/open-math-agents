import A211384Track22FiniteOrbitRangeTop

/-!
# One small prime power allowance for the combined lcm
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_range_meet (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hl : r<s) (hm : s<p) (hx : 0<x)
    (hh : Nat.lcmUpto b^((p*p*x).log2+2)<orbitTriangleRange p r s x) :
    OriginTriangleTwin p r s x b := by
  have hp' := hp.large
  have hr' := hr.large
  have hs' := hs.large
  have h₁ {u v t : Nat} (hu : IsPrime u) (hv : IsPrime v) (he : u≠v)
      (ht : 0<t) (hc : t≤p*p*x) (hn : ¬OriginTwin u v t b) :
      G u v t∣Nat.lcmUpto b^((p*p*x).log2+2) := by
    have hd := of_not_not fun h'=>hn (origin_raised_pair hu hv he ht h')
    have hk : t.log2≤(p*p*x).log2 := by
      rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
      exact Nat.log_mono_right hc
    exact Nat.dvd_trans hd (pow_dvd_pow _ (by omega))
  by_contra! hn
  unfold OriginTriangleTwin at hn
  push Not at hn
  have h₂ := h₁ hr hp (by omega) (by positivity : 0<p*(s*x))
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm.le)) hn.1
  have h₃ := h₁ hs hp (by omega) (by positivity : 0<p*(r*x))
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) hn.2.1
  have h₄ := h₁ hs hr (by omega) (by positivity : 0<p*p*x) le_rfl hn.2.2
  exact Nat.not_le_of_gt hh (Nat.le_of_dvd (Nat.pow_pos (Nat.lcmUpto_pos b))
    (Nat.lcm_dvd h₂ (Nat.lcm_dvd h₃ h₄)))

end A211384Rounding
#print axioms A211384Rounding.orbit_range_meet
