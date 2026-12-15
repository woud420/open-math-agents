import A211384ProngPairConclusion

/-!
# A cubic estimate for the balanced alternative K=L+3

Put d=t(D−1)=mF+h. For small h this gives mE≤tD≤ mE+h.
The quadratic D²+2E=DE+3E²+1 forces m²< mt+3t².
The gap is an integer, so multiplication by E² gives E≤5hm.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem balanced_norm {D E F m h t : ℕ}
    (hf : 32≤F) (hE : E=F+1) (hD : D^2+2*E=D*E+3*E^2+1)
    (ht : t*(D-1)=m*F+h)
    (hh : 0<h) (hm : 0< m) (hm' : m≤h) (hf' : h≤F) :
    E≤5*h*m := by
  have h₀ : 2*E≤D := by
    by_contra! hn
    nlinarith only [hn,hD,hE,hf,Nat.mul_le_mul_right D hn.le,
      Nat.mul_le_mul_right E hn.le,Nat.mul_le_mul_left E (by omega : 32≤E)]
  have h₁ : t*D=m*F+h+t := by
    rw [Nat.mul_sub,mul_one] at ht
    have := Nat.le_mul_of_pos_right t (show 0<D by omega)
    omega
  have h₂ : t≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*F)
    have h₃ := Nat.mul_le_mul_left t (show 2*F≤D-1 by omega)
    have h₄ := Nat.le_mul_of_pos_left F hm
    rw [ht] at h₃
    rw [mul_left_comm m];omega
  have ht₀ : 0<t := Nat.pos_of_mul_pos_right (by omega : 0<t*(D-1))
  have h₃ : m*E≤t*D := by rw [hE,mul_add,mul_one];omega
  have h₄ : t*D≤ m*E+h := by rw [hE,mul_add,mul_one];omega
  have h₅ : m^2< m*t+3*t^2 := by
    by_contra! hn
    have h₆ := Nat.mul_le_mul_right (E^2) hn
    have h₇ := Nat.mul_le_mul h₃ (show t*E≤t*D by exact Nat.mul_le_mul_left t (by omega))
    have h₈ := Nat.mul_le_mul_left (m*E) h₃
    have h₉ := Nat.mul_le_mul_left (t*E) h₃
    have h₁₀ := Nat.mul_le_mul h₃ (show m*E-t*E≤t*D-t*E by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at h₁₀
    have h₁₁ := congrArg (fun x => t^2*x) hD
    have h₁₂ := Nat.mul_le_mul_right (t^2) (show 2≤E by omega)
    have h₁₃ : 0<t^2 := by positivity
    have h₁₄ : t*E≤ m*E := Nat.mul_le_mul_right _ h₂
    have h₁₅ : t*E≤t*D := Nat.mul_le_mul_left _ (by omega)
    have h₁₆ := Nat.sub_add_cancel (Nat.mul_le_mul_left (m*E) h₁₄)
    have h₁₇ := Nat.sub_add_cancel (Nat.mul_le_mul_left (t*D) h₁₅)
    nlinarith only [h₆,h₁₀,h₁₁,h₁₂,h₁₃,h₁₆,h₁₇]
  have h₆ := Nat.mul_le_mul_right (E^2) (show m^2+1≤ m*t+3*t^2 by omega)
  have h₇ := Nat.pow_le_pow_left h₄ 2
  have h₈ := Nat.mul_le_mul_left (t*E) h₃
  have h₉ := congrArg (fun x => t^2*x) hD
  have h₁₀ := Nat.mul_le_mul_right E (Nat.mul_le_mul (h₂.trans hm') h₂)
  have h₁₁ := Nat.mul_le_mul_left h (show h≤ m*E from
    (show h≤E by omega).trans (Nat.le_mul_of_pos_left _ hm))
  apply Nat.le_of_mul_le_mul_right _ (show 0<E by omega)
  nlinarith only [h₆,h₇,h₈,h₉,h₁₀,h₁₁,Nat.zero_le (t^2)]

#print axioms balanced_norm
end A211384Prong
