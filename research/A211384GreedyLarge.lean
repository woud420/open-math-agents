import A211384GreedyTransfer

/-!
# Descent with arbitrary common factor

The carry gives H dividing t when r is coprime to H. The same
identity bounds H in terms of r and the scaled increment d.
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem bound {H G c d t r : ℕ}
    (hc : c≤G) (ht : 0<t)
    (hr : 0<r) (hcp : H.Coprime r)
    (he : d*(t*(G*H))=t*(r*(H+1))+c*d^2*H)
    (h₀ : H∣t*r) :
    H≤r+(r+1)*d := by
  have h₁ := Nat.le_of_dvd ht (hcp.dvd_of_dvd_mul_right h₀)
  have h₂ : r<d*G := by
    by_contra! hn
    have h₃ := Nat.mul_le_mul_right (t*H) hn
    nlinarith only [h₃,he,Nat.mul_pos ht hr,Nat.zero_le (c*d^2*H)]
  have h₃ : d*G*H≤r*(H+1)+c*d^2 := by
    apply Nat.le_of_mul_le_mul_right _ ht
    nlinarith only [he,Nat.mul_le_mul_left (c*d^2) h₁]
  have h₄ := Nat.mul_le_mul_left d hc
  have h₅ := Nat.mul_le_mul_left r (show r+1≤d*G by omega)
  have h₆ : c*d^2+(r+1)*d*r≤(r+1)*d*(d*G) := by
    nlinarith only [Nat.mul_le_mul_left d h₄,Nat.mul_le_mul_left d h₅]
  by_contra! hn
  have h₇ := mul_pos (sub_pos.mpr (show (r:ℤ)+(r+1)*d<H by exact_mod_cast hn))
    (sub_pos.mpr (show (r:ℤ)<d*G by exact_mod_cast h₂))
  have h₈ := Nat.mul_le_mul_left r (show r+1≤d*G by omega)
  zify at h₈ h₃ h₆
  nlinarith only [h₇,h₈,h₃,h₆]

#print axioms bound
end A211384Greedy
