import A211384BridgePowerTwist
import A211384ABCFineScale
import A211384ABCPellUpperCube

/-!
# The exact upper cube and the lower sixth power

The quotient of 2m²+1−4m by H−1 has small height. Clearing it
leaves a cubic and a sextic, with the same independent variable m.
-/

namespace A211384Bridge.UpperPower
open A211384ABC OAI.NumberTheory.ABC Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 10000000000000

variable {E H X Y m d j I c N r : ℕ}

theorem lower_equation (hh : 1<H) (hm : 4 ≤ m) (he : E+1=m*H)
    (hx : X=Y+1) (hv : X*H+1=(H+1)*E^2)
    (hd : 0<d) (hi : d*(Y*H+1)=(H-1)*I*c^6) :
    ∃ j : ℕ, 0<j ∧ (H-1)*j+d*(4*m)=d*(2*m^2+1) ∧
      j*E+4*d*m^2+j=2*d*m^3+(j+d)*m ∧
      d*I*c^6+d*d*(2*m+1)=d*(d*((E+m)^2+m^2)+j) := by
  have hu : Y*H+1+H=(H+1)*E^2 := by rw [←hv,hx];ring
  have hh₀ : H-1+1=H := by omega
  have h₀ : (H-1)*(I*c^6+d*(2*m+1))+d*(4*m)=
      (H-1)*(d*((E+m)^2+m^2))+d*(2*m^2+1) := by
    rw [mul_add,←mul_assoc (H-1) I,←hi]
    linear_combination d*hu + d*(2*E+2*m)*he - 2*d*he + d*(2*m+1)*hh₀ - d*((E+m)^2+m^2)*hh₀
  have h₁ : d*(4*m)<d*(2*m^2+1) := Nat.mul_lt_mul_of_pos_left (by nlinarith) hd
  have h₂ : d*((E+m)^2+m^2)<I*c^6+d*(2*m+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=H-1)
    omega
  let j := I*c^6+d*(2*m+1)-d*((E+m)^2+m^2)
  have hj : 0<j := Nat.sub_pos_of_lt h₂
  have hj' : I*c^6+d*(2*m+1)=d*((E+m)^2+m^2)+j := by unfold j;omega
  have h₃ : (H-1)*j+d*(4*m)=d*(2*m^2+1) := by
    rw [hj',mul_add] at h₀
    omega
  refine ⟨j,hj,h₃,?_,?_⟩
  · linear_combination j*he + m*h₃ - m*j*hh₀
  linear_combination d*hj'

theorem denominator_size (hn : 100≤N) (hn' : N^100000000≤H) (hh : 1<H)
    (he : E+1=m*H) (he₀ : 0<E) (hxl : E^2≤X) (hxu : X≤N*H^3)
    (hd : d≤N) (hj : (H-1)*j+d*(4*m)=d*(2*m^2+1))
    (hl : 48*L H<100*L m) (hm : 0 < m) :
    j≤N^4 ∧ (N^4)^1000000 ≤ m := by
  have hn₀ : 0<N := by omega
  have hh₀ : 0<H := by omega
  have h₁ : m^2≤4*N*H := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hh₀ 2)
    calc
      m^2*H^2 = (E+1)^2 := by rw [←mul_pow,←he]
      _ ≤ (2*E)^2 := by gcongr;omega
      _ = 4*E^2 := by ring
      _ ≤ 4*(N*H^3) := Nat.mul_le_mul_left _ (hxl.trans hxu)
      _ = _ := by ring
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0<H-1 by omega)
    have h₂ : H≤2*(H-1) := by omega
    have h₃ : 0<N*H := by positivity
    calc
      _ ≤ d*(2*m^2+1) := by omega
      _ ≤ N*(9*(N*H)) := by
        apply Nat.mul_le_mul hd
        rw [mul_assoc 4] at h₁
        omega
      _ = H*(9*N^2) := by ring
      _ ≤ 2*(H-1)*(9*N^2) := by gcongr
      _ = (H-1)*(18*N^2) := by ring
      _ ≤ _ := by
        rw [show N^4=N^2*N^2 by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith))
  by_contra! h
  have h₂ := lmono hm h.le
  have h₃ := lmono (pow_pos hn₀ _) hn'
  rw [lpow,lpow] at h₂
  rw [lpow] at h₃
  norm_num at h₂ h₃
  linarith only [hl,h₂,h₃,lpos hh]

end A211384Bridge.UpperPower
