import A211384Track22FiniteGreedyOriginWideTriangleFit

/-!
# Large common prime powers at incomparable multipliers from two short deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_triangle_high (h : Peak p p (r*s*x))
    (hr : r≤p) (hs : s≤p) (hp : p≤x) (hf : OriginTriangleFit p r s) :
    a (r*s*x)<originTriangle p r s x*a (r*s*x-1)^2 := by
  apply Nat.lt_of_mul_lt_mul_left (a:=a (p*(r*s*x)))
  exact lt_of_lt_of_le (h.origin_triangle hr hs) (le_trans
    (Nat.mul_le_mul_left _ (h.origin_triangle_fit hp hf)) (le_of_eq (by ac_rfl)))

def OriginTriangleTwin (p r s x b : Nat) :=
  OriginTwin r p (p*(s*x)) b ∨ OriginTwin s p (p*(r*x)) b ∨ OriginTwin s r (p*p*x) b

theorem origin_triangle_meet (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hl : r<s) (hm : s<p) (hx : 0<x)
    (hh : (Nat.lcmUpto b^((p*p*x).log2+2))^3<originTriangle p r s x) :
    OriginTriangleTwin p r s x b := by
  have hp' := hp.large
  have hr' := hr.large
  have hs' := hs.large
  have h₁ {u v t : Nat} (hu : IsPrime u) (hv : IsPrime v) (he : u≠v)
      (ht : 0<t) (hc : t≤p*p*x) (hn : ¬OriginTwin u v t b) :
      G u v t≤Nat.lcmUpto b^((p*p*x).log2+2) := by
    have hd := of_not_not fun h'=>hn (origin_raised_pair hu hv he ht h')
    have hk : t.log2≤(p*p*x).log2 := by
      rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
      exact Nat.log_mono_right hc
    apply le_trans (Nat.le_of_dvd (Nat.pow_pos (Nat.lcmUpto_pos b)) hd)
    exact Nat.pow_le_pow_right (Nat.lcmUpto_pos _) (by omega)
  unfold OriginTriangleTwin
  by_contra! hn
  have h₂ := h₁ hr hp (by omega) (by positivity : 0<p*(s*x))
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm.le)) hn.1
  have h₃ := h₁ hs hp (by omega) (by positivity : 0<p*(r*x))
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) hn.2.1
  have h₄ := h₁ hs hr (by omega) (by positivity : 0<p*p*x) le_rfl hn.2.2
  exact Nat.not_le_of_gt hh (le_trans (Nat.mul_le_mul (Nat.mul_le_mul h₂ h₃) h₄)
    (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_triangle_high
#print axioms A211384Rounding.origin_triangle_meet
