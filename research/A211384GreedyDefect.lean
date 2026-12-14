import A211384GreedyQuotient

/-!
# An exact congruence on the two doubling quotients

K=Y/F, W=P/E, Q=P-Y. Put J=(K-W)QH-K(H+1).
Then P divides crdJ, without any smallness assumption.
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem defect {E Y P K W Q H r c t d : ℕ}
    (hP : P=W*E) (hQ : P=Y+Q) (hK : E*t=c*r*K) (hd : r*Q=E*d)
    (hv : P∣Y*((Y+1)*H+1)) :
    c*r*d*(K*Q*H) ≡ c*r*d*(W*Q*H+K*(H+1)) [MOD P] := by
  have h₀ : P∣Q*((Y+1)*H+1) := by
    have h₁ := dvd_mul_right P ((Y+1)*H+1)
    conv_rhs at h₁ => rw [hQ,add_mul]
    exact (Nat.dvd_add_right hv).mp h₁
  have h₁ : c*r*d*K=r*t*Q := by
    symm
    linear_combination t*hd + d*hK
  have h₂ : c*r*d*(K*Q*H)+r*t*(Q*((Y+1)*H+1))=
      r*t*(Q*H)*P+c*r*d*K*(H+1) := by
    rw [hQ]
    linear_combination (Q*H)*h₁ - (H+1)*h₁
  have h₃ : P∣c*r*d*(W*Q*H) := by
    refine ⟨c*d^2*H,?_⟩
    rw [hP]
    linear_combination c*d*W*H*hd
  have h₄ := (dvd_mul_of_dvd_right h₀ (r*t)).modEq_zero_nat.add_left (c*r*d*(K*Q*H))
  rw [h₂,add_zero] at h₄
  have h₅ := (dvd_mul_left P (r*t*(Q*H))).modEq_zero_nat.add_right (c*r*d*K*(H+1))
  rw [zero_add] at h₅
  rw [mul_add (c*r*d),←mul_assoc _ K]
  have h₆ := h₃.modEq_zero_nat.add_right (c*r*d*K*(H+1))
  rw [zero_add] at h₆
  exact (h₄.symm.trans h₅).trans h₆.symm

def diff (a b : ℕ) := a-b+(b-a)

theorem short_defect {P K W Q H r c d : ℕ}
    (hc : 0<c) (hr : 0<r) (hd : 0<d)
    (he : c*r*d*(K*Q*H) ≡ c*r*d*(W*Q*H+K*(H+1)) [MOD P])
    (hs : c*r*d*diff (K*Q*H) (W*Q*H+K*(H+1))<P) :
    K*Q*H=W*Q*H+K*(H+1) := by
  unfold diff at hs
  have h₀ := Nat.mul_pos (Nat.mul_pos hc hr) hd
  rw [mul_add,Nat.mul_sub,Nat.mul_sub] at hs
  apply Nat.eq_of_mul_eq_mul_left h₀
  rcases le_total (c*r*d*(K*Q*H)) (c*r*d*(W*Q*H+K*(H+1))) with h|h
  · by_contra! hn
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne h hn))
      ((Nat.modEq_iff_dvd' h).mp he)
    omega
  by_contra! hn
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne h (Ne.symm hn)))
    ((Nat.modEq_iff_dvd' h).mp he.symm)
  omega

#print axioms defect
#print axioms short_defect
end A211384Greedy
