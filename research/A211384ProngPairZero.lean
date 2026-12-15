import A211384ProngPairQuad

/-!
# The second zero factor

If hK=mB then B=z(mF+h)+2 forces zm≤3, and E divides (h−m)(z(h−m)+2).
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem zero_int {K F E L B m z h : ℤ}
    (hE : E=F+1) (hB : L*E=K*F+B)
    (he : E∣K*(m*F+h)) (hb : B=z*(m*F+h)+2) :
    E∣(h-m)*(z*(h-m)+2) := by
  have hn := dvd_sub he (dvd_mul_left E (m*K))
  rw [show K*(m*F+h)-m*K*E=K*(h-m) by rw [hE];ring] at hn
  have hr := dvd_add hn (dvd_mul_left E ((h-m)*(L-K-z*m)))
  rwa [show K*(h-m)+(h-m)*(L-K-z*m)*E=(h-m)*(z*(h-m)+2) by
    rw [hE] at hB ⊢
    linear_combination (h-m)*hB+(h-m)*hb] at hr

theorem zero_case {K F E L B m z h : ℕ}
    (hh : 2≤h) (hf : 32≤F) (hE : E=F+1) (hB : L*E=K*F+B)
    (hb' : B≤3*E+1) (hm : 0< m) (hm' : m≤3*h)
    (hk : h*K=z*m^2*F+z*m*h+2*m)
    (he : E∣K*(m*F+h)) (h₀ : h*K=m*B)
    (hlarge : 41*h^2<E) :
    h=m ∨ z*h+2=z*m := by
  have hb : B=z*(m*F+h)+2 := Nat.eq_of_mul_eq_mul_left hm (by nlinarith only [hk,h₀])
  have hz : z≤3 := by
    have h₁ := Nat.le_mul_of_pos_right z hm
    by_contra! hn
    have h₂ := Nat.mul_le_mul_right F (show 4≤z*m by omega)
    rw [mul_assoc] at h₂
    rw [mul_add z] at hb
    omega
  have hd := zero_int (K:=(K:ℤ)) (F:=(F:ℤ)) (E:=(E:ℤ)) (L:=(L:ℤ))
    (B:=(B:ℤ)) (m:=(m:ℤ)) (h:=(h:ℤ)) (z:=(z:ℤ)) (by exact_mod_cast hE)
    (by exact_mod_cast hB) (by exact_mod_cast he) (by exact_mod_cast hb)
  let r : ℤ := (h:ℤ)-m
  have h₁ : r.natAbs≤2*h := by unfold r;omega
  have h₂ : ((z:ℤ)*r+2).natAbs≤7*h := by
    have h₃ := Int.natAbs_add_le ((z:ℤ)*r) 2
    rw [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs=2 from rfl] at h₃
    have h₄ := Nat.mul_le_mul hz h₁
    omega
  have hn := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast,Int.natAbs_mul] at hn
  have h₃ : r*((z:ℤ)*r+2)=0 := by
    by_contra! hy
    have h₄ := Int.natAbs_pos.mpr hy
    rw [Int.natAbs_mul] at h₄
    have h₅ := (Nat.le_of_dvd h₄ hn).trans (Nat.mul_le_mul h₁ h₂)
    nlinarith only [h₅,hlarge]
  rcases mul_eq_zero.mp h₃ with h₃|h₃
  · left;unfold r at h₃;omega
  right
  unfold r at h₃
  rw [mul_sub] at h₃
  omega

#print axioms zero_case
end A211384Prong
