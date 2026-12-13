import A211384BoxProducts
import A211384BoxUpper

/-!
# Upper half-index restriction for arbitrary square multipliers

Suppose p=2q−1 and q are odd primes, X=a(p), E=a(q),
X−1=K(E−1), a(p+1)=LE, and a(p²−1)=(X−1)(XH+1).
When 2≤K<E the recurrence gives L=K+d for d=0,1,2.
Put R = K(HK−H−1)/E. A necessary divisibility is

    L ∣ (R−Hd²)(R−Hd²−d(H+1)).

Away from the roots this puts E² below 49 H² K³. The identities
generalize the H=1 arguments in A211384ExactHalf and A211384ExactVieta.
-/

namespace A211384BoxHalf
open Filter SuperGrowth A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1200000

protected theorem first {E F X K L H : ℕ}
    (hE : E = F+1) (hX : X = K*F+1) (hK : 2 ≤ K) (hH : 2 ≤ H)
    (hdiv : L*E ∣ K*F*(X*H+1)) :
    ∃ R : ℕ, 0 < R ∧ E*R + K*(H+1) = H*K^2 := by
  have hc : E.Coprime F := by
    rw [hE,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have h₁ : E ∣ K*(X*H+1) := by
    have h₂ := (dvd_mul_left E L).trans hdiv
    rw [mul_right_comm] at h₂
    exact hc.dvd_of_dvd_mul_right h₂
  have he : K*(X*H+1)+K*(H*K-(H+1)) = E*(H*K^2) := by
    have h₃ : H+1 ≤ H*K := by nlinarith
    rw [← mul_add,show X*H+1+(H*K-(H+1)) = E*(K*H) by
      have h₄ : X*H+1+H*K = E*(K*H)+(H+1) := by rw [hX,hE]; ring
      omega]
    ring
  have h₂ : E ∣ K*(H*K-(H+1)) := (Nat.dvd_add_right h₁).mp (by rw [he]; exact dvd_mul_right ..)
  obtain ⟨R,hR⟩ := h₂
  have hk : H+1 < H*K := by nlinarith
  have hr : 0 < R := Nat.pos_of_mul_pos_left (show 0 < E*R by
    rw [← hR]
    exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hk))
  refine ⟨R,hr,?_⟩
  rw [← hR,← mul_add,Nat.sub_add_cancel hk.le]
  ring

theorem relation {E F X K L H R d : ℕ}
    (hE : E = F+1) (hX : X = K*F+1)
    (hdiv : L*E ∣ K*F*(X*H+1)) (hR : E*R + K*(H+1) = H*K^2) (hd : L = K+d) :
    ∃ P : ℤ, P*L = (H:ℤ)*d^2*E + R - 2*H*d^2 - d*(H+1) := by
  obtain ⟨w,hw⟩ := hdiv
  have h₀ : (K:ℤ)*F*(X*H+1) = L*E*w := by exact_mod_cast hw
  have h₁ : (X:ℤ) = K*F+1 := by exact_mod_cast hX
  have h₂ : (E:ℤ)*R+K*(H+1)=H*K^2 := by exact_mod_cast hR
  have h₃ : (L:ℤ)=K+d := by exact_mod_cast hd
  have h₄ : (E:ℤ)=F+1 := by exact_mod_cast hE
  have hm : (L:ℤ)*w = H*K^2*E+R-2*H*K^2+K*(H+1) := by
    apply mul_left_cancel₀ (show (E:ℤ) ≠ 0 by omega)
    linear_combination -h₀ + (K*F*H:ℤ)*h₁ - h₂ +
      (-H*K^2*(E+F-1)-K*(H+1):ℤ)*h₄
  refine ⟨w-((K:ℤ)-d)*H*(E-2)-(H+1),?_⟩
  linear_combination hm + (-(K-d)*H*(E-2)-(H+1):ℤ)*h₃

theorem polynomial {E F X K L H R d : ℕ}
    (hE : E = F+1) (hX : X = K*F+1)
    (hdiv : L*E ∣ K*F*(X*H+1)) (hR : E*R + K*(H+1) = H*K^2) (hd : L = K+d) :
    (L:ℤ) ∣ ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1)) := by
  obtain ⟨P,hP⟩ := relation hE hX hdiv hR hd
  have h₁ : (E:ℤ)*R+K*(H+1)=H*K^2 := by exact_mod_cast hR
  have h₂ : (L:ℤ)=K+d := by exact_mod_cast hd
  refine ⟨P*R - (H:ℤ)*d^2*(H*(K-d)-(H+1)),?_⟩
  linear_combination -R*hP - H*d^2*h₁ + H*d^2*(H*(K-d)-(H+1))*h₂


theorem small {E K H R : ℕ} (hK : K ≤ 28*H^2) (hR : E*R+K*(H+1)=H*K^2) (hr : 0 < R)
    (hK₀ : 0 < K) : E < 784*H^5 := by
  have h₁ := Nat.le_mul_of_pos_right E hr
  have h₂ : 0 < K*(H+1) := by positivity
  have h₃ := Nat.mul_le_mul_left H (Nat.pow_le_pow_left hK 2)
  have ht : H*(28*H^2)^2 = 784*H^5 := by ring
  omega

theorem estimate {E K L H R d : ℕ} (hK : 28*H^2 < K) (hH : 2 ≤ H)
    (hR : E*R+K*(H+1)=H*K^2) (hd : L = K+d) (hd' : d ≤ 2)
    (h : (L:ℤ) ∣ ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1)))
    (hn : ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1)) ≠ 0) : E^2 < H^2*K^3 := by
  have hx := Int.natAbs_le_of_dvd_ne_zero h hn
  rw [Int.natAbs_natCast,Int.natAbs_mul] at hx
  have ha : H*d^2 ≤ 4*H := by
    rw [mul_comm 4]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd' 2)
  have hb := Nat.mul_le_mul_right (H+1) hd'
  have he : (H:ℤ)*d^2 ≤ 4*H := by exact_mod_cast ha
  have hf : (d:ℤ)*(H+1) ≤ 2*(H+1) := by exact_mod_cast hb
  have he₀ : (0:ℤ) ≤ H*d^2 := by positivity
  have hf₀ : (0:ℤ) ≤ d*(H+1) := by positivity
  have h₁ : K ≤ R^2 := by
    by_cases hr : 4*H ≤ R
    · have h₂ : ((R:ℤ)-H*d^2).natAbs ≤ R := by omega
      have h₃ : ((R:ℤ)-H*d^2-d*(H+1)).natAbs ≤ R := by omega
      exact (show K ≤ L by omega).trans (hx.trans (by rw [sq R]; exact Nat.mul_le_mul h₂ h₃))
    have h₂ : ((R:ℤ)-H*d^2).natAbs ≤ 4*H := by omega
    have h₃ : ((R:ℤ)-H*d^2-d*(H+1)).natAbs ≤ 7*H := by omega
    have h₄ := hx.trans (Nat.mul_le_mul h₂ h₃)
    rw [show 4*H*(7*H)=28*H^2 by ring] at h₄
    omega
  have hp : 0 < K*(H+1) := Nat.mul_pos (by omega) (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=K)
  calc
    E^2*K ≤ E^2*R^2 := Nat.mul_le_mul_left _ h₁
    _ = (E*R)^2 := (mul_pow ..).symm
    _ < (H*K^2)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ = H^2*K^3*K := by ring

theorem roots {E F K L H R d : ℕ}
    (hE : E = F+1) (hR : E*R+K*(H+1)=H*K^2) (hd : L = K+d)
    (h : ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1)) = 0) (hr : 0 < R) :
    0 < d ∧ ((R=H*d^2 ∧ H ∣ K ∧ (L:ℤ) ∣ (H:ℤ)*d^2*F-d*(H+1)) ∨
      (R=H*d^2+d*(H+1) ∧ L ∣ R*F)) := by
  have hd₀ : 0 < d := by
    by_contra! he
    have : d = 0 := by omega
    simp [this,hr.ne'] at h
  refine ⟨hd₀,?_⟩
  have h₁ : (E:ℤ)*R + K*(H+1) = H*K^2 := by exact_mod_cast hR
  have h₂ : (L:ℤ) = K+d := by exact_mod_cast hd
  have h₃ : (E:ℤ) = F+1 := by exact_mod_cast hE
  rcases mul_eq_zero.mp h with hz|hz
  · have ha : R = H*d^2 := by exact_mod_cast sub_eq_zero.mp hz
    have hb : H ∣ K := by
      have hh := (show H ∣ H*K^2 from dvd_mul_right ..)
      rw [← hR,ha,mul_add K,mul_one,← add_assoc] at hh
      exact (Nat.dvd_add_right (dvd_add (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
        (dvd_mul_left ..))).mp hh
    refine .inl ⟨ha,hb,?_⟩
    have h₄ : (L:ℤ) ∣ (H:ℤ)*d^2*F - d*(H+1) := by
      refine ⟨(H:ℤ)*(K-d)-(H+1),?_⟩
      linear_combination h₁ + (-(H*(K-d)-(H+1)):ℤ)*h₂ - R*h₃ - (F+1)*hz
    exact_mod_cast h₄
  have ha : R = H*d^2 + d*(H+1) := by
    rw [sub_eq_zero,sub_eq_iff_eq_add,add_comm] at hz
    exact_mod_cast hz
  refine .inr ⟨ha,?_⟩
  have h₄ : (L:ℤ) ∣ (R:ℤ)*F := by
    refine ⟨(H:ℤ)*(K-d)-(H+1),?_⟩
    linear_combination h₁ + (-(H*(K-d)-(H+1)):ℤ)*h₂ - R*h₃ - hz
  exact_mod_cast h₄
