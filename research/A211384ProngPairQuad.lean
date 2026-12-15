import A211384ProngPairRise

/-!
# A quadratic bound using both endpoint divisibilities

With B=D+1 and E=F+1 the upper terms imply E∣(h−m)K and LE∣F(hK−mB).
The first power of E in the second expression divides hK−mB.
Thus LE²∣(hK−mB)(h−m)B, which gives E≤41h² unless one factor vanishes.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem rectangular {K F E L B m h : ℤ}
    (hE : E=F+1) (hB : L*E=K*F+B)
    (h₁ : E∣K*(m*F+h)) (h₂ : L*E∣(m*F+h)*(K*F)) :
    L*E^2∣(h*K-m*B)*((h-m)*B) := by
  have hu : E∣h*K-m*B := by
    have hn := dvd_sub h₁ (dvd_mul_left E (m*L))
    rwa [show K*(m*F+h)-m*L*E=h*K-m*B by linear_combination -m*hB] at hn
  have hv : E∣(h-m)*K := by
    have hn := dvd_sub h₁ (dvd_mul_left E (m*K))
    rwa [show K*(m*F+h)-m*K*E=(h-m)*K by rw [hE];ring] at hn
  have hfu : L*E∣F*(h*K-m*B) := by
    have hn := dvd_sub h₂ (dvd_mul_left (L*E) (m*F))
    rwa [show (m*F+h)*(K*F)-m*F*(L*E)=F*(h*K-m*B) by
      linear_combination -m*F*hB] at hn
  have hp := dvd_sub
    (mul_dvd_mul (dvd_mul_right (L*E) (h-m)) hu)
    (mul_dvd_mul hfu hv)
  rw [mul_assoc L E E,←sq] at hp
  rwa [show L*E*(h-m)*(h*K-m*B)-F*(h*K-m*B)*((h-m)*K)=(h*K-m*B)*((h-m)*B)
    by linear_combination (h-m)*(h*K-m*B)*hB] at hp

theorem either_zero {K F E L B m h : ℕ}
    (hh : 2≤h) (hf : 32≤F) (hE : E=F+1) (hB : L*E=K*F+B)
    (hb : 0<B) (hb' : B≤3*E+1) (hm : 0< m) (hm' : m≤3*h)
    (hk : m^2*F≤h*K)
    (h₁ : E∣K*(m*F+h)) (h₂ : L*E∣(m*F+h)*(K*F))
    (hlarge : 41*h^2<E) :
    h=m ∨ h*K=m*B := by
  have hr := rectangular (K:=(K:ℤ)) (F:=(F:ℤ)) (E:=(E:ℤ)) (L:=(L:ℤ))
    (B:=(B:ℤ)) (m:=(m:ℤ)) (h:=(h:ℤ)) (by exact_mod_cast hE)
    (by exact_mod_cast hB) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  let U : ℤ := (h:ℤ)*K-(m:ℤ)*B
  let V : ℤ := ((h:ℤ)-m)*B
  have hd : L*E^2∣U.natAbs*V.natAbs := by
    rw [←Int.natAbs_mul]
    have hn := Int.natAbs_dvd_natAbs.mpr hr
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_natCast] at hn
    exact hn
  have h₃ : m*F≤h*K := (Nat.mul_le_mul_right F
    (Nat.le_self_pow (by decide : (2:ℕ)≠0) m)).trans hk
  have h₄ : m*B≤5*(h*K) := by
    have := Nat.mul_le_mul_left m (show B≤5*F by omega)
    rw [mul_left_comm] at this
    omega
  have hu : U.natAbs≤5*(h*K) := by unfold U;omega
  have hv : V.natAbs≤2*h*(4*E) := by
    unfold V
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (by omega) (by omega)
  by_contra! hn
  have hu' : 0<U.natAbs := by
    apply Int.natAbs_pos.mpr
    unfold U
    exact sub_ne_zero.mpr (by exact_mod_cast hn.2)
  have hv' : 0<V.natAbs := by
    apply Int.natAbs_pos.mpr
    unfold V
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn.1)) (by omega)
  have h₅ := (Nat.le_of_dvd (Nat.mul_pos hu' hv') hd).trans (Nat.mul_le_mul hu hv)
  rw [sq E,←mul_assoc,hB,show 5*(h*K)*(2*h*(4*E))=K*(40*h^2)*E by ring] at h₅
  have h₆ := Nat.le_of_mul_le_mul_right h₅ (by omega : 0<E)
  have h₇ := Nat.mul_le_mul_left K (show 40*h^2≤F by omega)
  omega

#print axioms rectangular
#print axioms either_zero

end A211384Prong
