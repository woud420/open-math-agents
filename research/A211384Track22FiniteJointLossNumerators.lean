import A211384Track22FiniteJointLossShelfDescent
import A211384Track22CofaceInterval

/-!
# Three normalized increases of the same pair at different bases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointGains (p q r s w : Nat) :=
  Nat.gcd (riseNum p s w) (Nat.gcd (riseNum p s (q*w)) (riseNum p s (r*w)))

def jointFive (p q r s w : Nat) :=
  Nat.lcm (lossDiv p q w)
    (Nat.lcm (Nat.lcm (lossDiv p q (s*w)) (lossDiv p q (r*w)))
      (Nat.lcm (lossDiv p r (q*w)) (lossDiv q s (p*w))))

theorem joint_route_three {y' : Nat} (hx : 0<x) (hy : 0<y) (hy' : 0<y') :
    residual x z∣residual x y*residual y y'*residual y' z := by
  rw [Nat.mul_assoc]
  exact Nat.dvd_trans (residual_route hx hy) (Nat.mul_dvd_mul_left _ (residual_route hy hy'))

theorem joint_gain_route (hp : 0<p) (hq : 0<q) (hr : 1<r) (hs : 1<s) (hw : 0<w)
    (ha : lossDiv p q w∣b) (hb : lossDiv p q (s*w)∣b)
    (hc : lossDiv p q (r*w)∣b) (hd : lossDiv p r (q*w)∣b) :
    residual (cornerRaw p q (r*(s*w)) (s*w) (r*w)) (b^2)∣jointGains p q r s w := by
  have hx := Nat.mul_pos (Nat.zero_lt_of_lt hs) hw
  have hy := Nat.mul_pos (Nat.zero_lt_of_lt hr) hw
  have hz := Nat.mul_pos (Nat.zero_lt_of_lt hr) hx
  have h₀ : r*w∣r*(s*w) := Nat.mul_dvd_mul_left r (Nat.dvd_mul_left ..)
  have hl : r*w<r*(s*w) := by rw [Nat.mul_left_comm];exact lt_index hs hy
  have h₁ := coface_lift hp hq hx hy (Nat.dvd_mul_left ..) (dvd_refl _) hz hy
    (dvd_refl _) h₀ hl
  have h₂ := corner_raw_direct hp hq hx hy (Nat.dvd_mul_left ..) h₀ hl
  have hv := Nat.pos_of_dvd_of_pos (residual_dvd (a (p*(s*w))*a (q*(r*w)))
    (a (r*(s*w))*modulus (p*q*(r*(s*w)))))
    (Nat.mul_pos (positive (Nat.mul_pos hp hx)) (positive (Nat.mul_pos hq hy)))
  have hs₀ := q_pos hp hx
  have hq₀ := q_pos hp (Nat.mul_pos hq hw)
  have hq₁ := q_pos hp (Nat.mul_pos hq hx)
  rw [Nat.mul_left_comm q r] at h₂
  rw [jointGains,Nat.pow_two]
  apply Nat.dvd_gcd
  · apply (residual_spec hv).mpr
    apply Nat.dvd_trans h₂
    apply Nat.dvd_trans (joint_route_three hs₀ (q_pos hp hw) hq₀)
    rw [Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul ha hd)
  apply Nat.dvd_gcd
  · apply (residual_spec hv).mpr
    apply Nat.dvd_trans h₂
    apply Nat.dvd_trans (joint_route_three hs₀ hq₁ hq₀)
    rw [Nat.mul_comm (residual (Q p (s*w)) _), Nat.mul_assoc]
    unfold riseNum
    rw [Nat.mul_left_comm s q]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul hb hd)
  apply (residual_spec hv).mpr
  apply Nat.dvd_trans h₁
  apply Nat.dvd_trans (residual_route (q_pos hp hz) (q_pos hp hy))
  unfold riseNum
  rw [Nat.mul_left_comm s r]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_right_of_dvd hc _)

end A211384Rounding
#print axioms A211384Rounding.joint_route_three
#print axioms A211384Rounding.joint_gain_route
