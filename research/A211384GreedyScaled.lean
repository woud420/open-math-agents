import A211384GreedyStep

/-!
# The part r of E not inherited by Y

Scale Y and P by r before applying the congruence. The quantity
d is the scaled difference (P-Y)*r/E.
-/

namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem scaled {r c f G H E t d : ℕ}
    (hr : 0<r) (hc : 0<c) (ht : 0<t) (hh : 0<H) (hd : 0<d)
    (he : E=c*f+G) (hg : c∣G)
    (hv : f*t+d ∣ d*((E*(f*t)+r)*H+r))
    (hs : d*(d*G*H+r*(H+1)+c*d^2*H)≤f) :
    d*(t*(G*H))=t*(r*(H+1))+c*d^2*H ∧
    H∣t*r ∧ d*G*H≤(d+1)*(r*(H+1)) := by
  have hm : d*(d*(t*(G*H))) ≡ d*(t*(r*(H+1))+c*d^2*H) [MOD f*t+d] := by
    have h₀ : d*((E*(f*t)+r)*H+r)*t+d*(d*(t*(G*H)))=
        (f*t+d)*(d*H*(c*f*t+G*t-c*d))+d*(t*(r*(H+1))+c*d^2*H) := by
      have h₁ := Nat.le_mul_of_pos_left (c*d^2*H) hd
      have h₂ := Nat.le_mul_of_pos_right (c*d) hh
      have h₃ := Nat.le_mul_of_pos_right f ht
      have h₄ := Nat.le_mul_of_pos_left (f*t) hc
      have h₅ := Nat.mul_le_mul_left d (show c*d^2*H≤d*G*H+r*(H+1)+c*d^2*H by omega)
      rw [he]
      zify [show c*d≤c*f*t+G*t by nlinarith only [hs,h₁,h₂,h₃,h₄,h₅,Nat.zero_le (G*t)]]
      ring
    have h₁ := (dvd_mul_of_dvd_left hv t).modEq_zero_nat.add_right (d*(d*(t*(G*H))))
    rw [h₀,zero_add] at h₁
    have h₂ := (dvd_mul_right (f*t+d) (d*H*(c*f*t+G*t-c*d))).modEq_zero_nat.add_right
      (d*(t*(r*(H+1))+c*d^2*H))
    rw [zero_add] at h₂
    exact h₁.symm.trans h₂
  have h₁ := Nat.mul_le_mul_right t hs
  have h₂ := Nat.le_mul_of_pos_right (d*(c*d^2*H)) ht
  have h₃ := hm.eq_of_lt_of_lt
    (by nlinarith only [h₁,hd,Nat.zero_le (d*t*(r*(H+1))),Nat.zero_le (d*t*(c*d^2*H))])
    (by nlinarith only [h₁,hd,h₂,Nat.zero_le (d*d*t*(G*H))])
  have h := Nat.eq_of_mul_eq_mul_left hd h₃
  refine ⟨h,?_,?_⟩
  · have h₄ : H ∣ d*(t*(G*H)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left ..) _) _
    rw [h, ←mul_assoc t r, mul_add (t*r), mul_one,add_right_comm] at h₄
    exact (Nat.dvd_add_right (dvd_add (dvd_mul_left ..) (dvd_mul_left ..))).mp h₄
  rw [mul_left_comm d t,←mul_assoc d G H] at h
  have h₄ : r*(H+1)<d*G*H := Nat.lt_of_mul_lt_mul_left (show t*(r*(H+1))<t*(d*G*H) by
    have : 0<c*d^2*H := by positivity
    omega)
  let J := d*G*H-(r*(H+1))
  have hj : 0<J := Nat.sub_pos_of_lt h₄
  have h₅ : J∣c*d^2*H := ⟨t,by unfold J;rw [mul_comm _ t, Nat.mul_sub,h];omega⟩
  have h₆ : J∣G*d^2*H := h₅.trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul hg dvd_rfl) dvd_rfl)
  have h₇ : J∣d*(r*(H+1)) := by
    rw [show G*d^2*H=d*(d*G*H) by ring,show d*G*H=J+(r*(H+1)) by unfold J;omega,mul_add] at h₆
    exact (Nat.dvd_add_right (dvd_mul_left ..)).mp h₆
  have : J≤d*(r*(H+1)) := Nat.le_of_dvd (Nat.mul_pos hd (Nat.mul_pos hr (Nat.succ_pos H))) h₇
  rw [add_mul,one_mul];unfold J at this;omega

#print axioms scaled
end A211384Greedy
