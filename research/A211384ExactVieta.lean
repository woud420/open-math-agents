import A211384ExactHalf

/-!
# A second descent at the upper half-index

For p+1=2q, E=a(q), K=a(p−1)/(E−1), L=a(p+1)/E, d=L−K, define
R = K(K−2)/E. There is an integer P with

    P L = d² E + R − 2d² − 2d.
    T = P R − d²(K−d−2)
    L T = (R−d²)(R−d²−2d)
    R ∣ (T−d³)(T−d²(d+2)).

For d=1 these are the first two steps of a constant linear recurrence.
-/

namespace A211384ExactVieta
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 2200000

private theorem first {X E K L R d : ℕ}
    (hE : 0 < E) (hX : X+K = K*E+1)
    (hR : E*R + 2*K = K^2) (hd : L=K+d)
    (hdiv : L*E ∣ X^2-1) (hx : 0 < X) :
    ∃ P : ℤ, P*L = (d : ℤ)^2*E + R - 2*d^2 - 2*d := by
  obtain ⟨w,hw⟩ := hdiv
  have h₀ : (X : ℤ)^2 = L*E*w+1 := by
    have h₀ : X^2 = L*E*w+1 := by rw [← hw,Nat.sub_add_cancel (Nat.one_le_pow _ _ hx)]
    exact_mod_cast h₀
  have h₁ : (X : ℤ)+K=K*E+1 := by exact_mod_cast hX
  have h₂ : (E : ℤ)*R+2*K=K^2 := by exact_mod_cast hR
  have h₃ : (L : ℤ)=K+d := by exact_mod_cast hd
  have hm : (L : ℤ)*w = K^2*E+R-2*K^2+2*K := by
    apply mul_left_cancel₀ (show (E : ℤ) ≠ 0 by omega)
    linear_combination -h₀ + (X + K*E - K + 1 : ℤ)*h₁ - h₂
  refine ⟨w - ((K:ℤ)-d)*(E-2) - 2,?_⟩
  linear_combination hm + (-(K-d)*(E-2)-2 : ℤ)*h₃

private theorem descent {E K L R d P : ℤ}
    (hR : E*R + 2*K = K^2) (hd : L=K+d)
    (hP : P*L = d^2*E + R - 2*d^2 - 2*d) :
    let T := P*R - d^2*(K-d-2)
    L*T = (R-d^2)*(R-d^2-2*d) ∧
    R ∣ (T-d^3)*(T-d^2*(d+2)) := by
  dsimp
  constructor
  · linear_combination R*hP + d^2*hR - d^2*(K-d-2)*hd
  refine ⟨P^2*R - 2*P*d^2*(K-1) + d^4*E,?_⟩
  linear_combination -d^4*hR

theorem vieta {X E K L R d : ℕ}
    (hE : 0 < E) (hX : X+K = K*E+1)
    (hR : E*R + 2*K = K^2) (hd : L=K+d)
    (hdiv : L*E ∣ X^2-1) (hx : 0 < X) :
    ∃ P T : ℤ, P*L = (d : ℤ)^2*E + R - 2*d^2 - 2*d ∧
      T = P*R - d^2*((K : ℤ)-d-2) ∧
      L*T = (R-(d : ℤ)^2)*(R-d^2-2*d) ∧
      (R : ℤ) ∣ (T-d^3)*(T-d^2*(d+2)) := by
  obtain ⟨P,hP⟩ := first hE hX hR hd hdiv hx
  exact ⟨P,_,hP,rfl,descent (by exact_mod_cast hR) (by exact_mod_cast hd) hP⟩

end A211384ExactVieta
