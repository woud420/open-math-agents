import A211384BridgeGcdBound

/-!
# Ruling out simultaneous small quotients

The two quotient relations imply that X is close to m²H³/(J²ct) on
the scale H². Cubic separation gives an obstruction whenever all four
coefficients c,t,J,m are small.
-/

namespace A211384Bridge.SharedHalf
set_option maxHeartbeats 2200000

variable {X H K e c J t m M : ℕ}

private theorem error (hh : 1<H) (hj : 0<J)
    (hj' : J≤M) (hc' : c≤M) (ht' : t≤M) (hm' : m≤M)
    (hx : X+K=K*(c*e)+1) (ha : e*t+(H+1)=H*K)
    (hb : J*(c*K+t)=(H+1)*m) :
    2*(J^2*c*t)*X ≤ 2*m^2*H^3 + 64*M^4*H^2 ∧
    2*m^2*H^3 ≤ 2*(J^2*c*t)*X + 64*M^4*H^2 := by
  have hH : 0<H := by omega
  have hM : 0<M := by omega
  have h₀ : t*J^2*c*X + 2*m*J*t*H*(H+1) + J*(c*(H+1)+t)*m*(H+1) =
      m^2*H^3 + m^2*(2*H^2+H) + J^2*t^2*H + J^2*t*(c*(H+1)+t) + J^2*c*t := by
    linear_combination t*J^2*c*hx + J^2*c^2*K*ha +
      H*(J*c*K+m*(H+1))*hb - (H*J*t+J*(c*(H+1)+t))*hb
  have h₁ : H+1 ≤ 2*H := by omega
  have h₂ : c*(H+1)+t ≤ 3*M*H := by
    linarith only [Nat.mul_le_mul hc' h₁,ht',Nat.le_mul_of_pos_right M hH]
  have h₃ : 2*m*J*t*H*(H+1) ≤ 4*M^4*H^2 := by
    calc
      _ ≤ 2*M*M*M*H*(2*H) := by gcongr
      _ = 4*M^3*H^2 := by ring
      _ ≤ _ := by gcongr;omega
  have h₄ : J*(c*(H+1)+t)*m*(H+1) ≤ 6*M^4*H^2 := by
    calc
      _ ≤ M*(3*M*H)*M*(2*H) := by gcongr
      _ = 6*M^3*H^2 := by ring
      _ ≤ _ := by gcongr;omega
  have h₅ : m^2*(2*H^2+H) ≤ 3*M^4*H^2 := by
    calc
      _ ≤ M^2*(3*H^2) := by gcongr; nlinarith
      _ = 3*M^2*H^2 := by ring
      _ ≤ _ := by gcongr;omega
  have h₆ : J^2*t^2*H ≤ M^4*H^2 := by
    rw [show M^4=M^2*M^2 by ring]
    exact Nat.mul_le_mul (by gcongr) (Nat.le_self_pow (by decide) _)
  have h₇ : J^2*t*(c*(H+1)+t) ≤ 3*M^4*H^2 := by
    calc
      _ ≤ M^2*M*(3*M*H) := by gcongr
      _ = 3*M^4*H := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have h₈ : J^2*c*t ≤ M^4*H^2 := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hH 2))
    rw [show M^4=M^2*M*M by ring]
    gcongr
  constructor <;> linarith only [h₀,h₃,h₄,h₅,h₆,h₇,h₈,Nat.zero_le (J^2*c*t),
    Nat.zero_le (m^2*(2*H^2+H)),Nat.zero_le (J^2*t^2*H),Nat.zero_le (J^2*t*(c*(H+1)+t)),
    Nat.zero_le (2*m*J*t*H*(H+1)),Nat.zero_le (J*(c*(H+1)+t)*m*(H+1)),Nat.zero_le (M^4*H^2)]

theorem avoid (hh : 1<H) (hj : 0<J) (hc : 0<c) (ht : 0<t) (hm : 0 < m)
    (hj' : J≤M) (hc' : c≤M) (ht' : t≤M) (hm' : m≤M)
    (hx : X+K=K*(c*e)+1) (ha : e*t+(H+1)=H*K)
    (hb : J*(c*K+t)=(H+1)*m) (hv : Avoid X H) : H < (64*M^4)^100 := by
  by_contra! hs
  have hM : 0<M := by omega
  have h₀ : 2*m^2≤64*M^4 := by
    exact Nat.mul_le_mul (by decide) ((Nat.pow_le_pow_left hm' _).trans
      (Nat.pow_le_pow_right hM (by decide)))
  have h₁ : J^2*c*t ≤ 64*M^4 := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0<64))
    rw [show M^4=M^2*M*M by ring]
    gcongr
  have h₂ := error hh hj hj' hc' ht' hm' hx ha hb
  exact (hv _ _ _ (by positivity) (by positivity) h₀ h₁ hs).elim h₂.2.not_gt h₂.1.not_gt

#print axioms avoid

end A211384Bridge.SharedHalf
