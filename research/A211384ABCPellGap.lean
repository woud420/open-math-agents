import A211384ABCPellReverse
import A211384ABCPellData

/-!
# The half-index recurrence for an arbitrary increment

Let E=a(q), F=a(q−1), G=E−F. For p=2q−1 prime we still have
a(p−1)=KF and a(p+1)=LE. Whenever L≥K, write d=L−K. Division by
E of K F ((K F+1)H+1) yields an integer R=G K (HGK−H−1)/E.
Eliminating E gives the same recurrence as in the prime case with
A=HGd², B=A+d(H+1), c=HGd.
-/

namespace A211384ABC
open A211384BoxHalf

set_option maxHeartbeats 1800000

theorem gap_relation {E F G X K L H d : ℕ}
    (he : E=F+G) (hx : X=K*F+1) (hg : 0<G) (hk : 2≤K) (hh : 2≤H)
    (hdiv : L*E ∣ K*F*(X*H+1)) (hl : L=K+d) :
    ∃ (R : ℕ) (P : ℤ), 0<R ∧ E*R+G*K*(H+1)=H*G^2*K^2 ∧
      P*L=(H:ℤ)*d^2*E+R-2*H*G*d^2-d*(H+1) := by
  obtain ⟨w,hw⟩ := hdiv
  have h₁ : (K:ℤ)*F*(X*H+1)=L*E*w := by exact_mod_cast hw
  have h₂ : (X:ℤ)=K*F+1 := by exact_mod_cast hx
  have h₃ : (E:ℤ)=F+G := by exact_mod_cast he
  have h₄ : (L:ℤ)=K+d := by exact_mod_cast hl
  let R : ℤ := L*w-H*K^2*((E:ℤ)-2*G)-K*(H+1)
  have h : (E:ℤ)*R+G*K*(H+1)=H*G^2*K^2 := by
    unfold R
    linear_combination -h₁ + (K*F*H:ℤ)*h₂ +
      (-H*K^2*(E+F-G)-K*(H+1):ℤ)*h₃
  have h₅ : 2≤G*K := hk.trans (Nat.le_mul_of_pos_left K hg)
  have h₆ : G*K*(H+1) < H*G^2*K^2 := by
    rw [mul_assoc H,← mul_pow,sq,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
  have h₇ : 0 < R := by
    have h₈ : (G:ℤ)*K*(H+1)<H*G^2*K^2 := by exact_mod_cast h₆
    exact pos_of_mul_pos_right (by omega : 0 < (E:ℤ)*R) (by positivity)
  obtain ⟨R',hR⟩ := Int.eq_ofNat_of_zero_le h₇.le
  rw [hR] at h h₇
  refine ⟨R',w-((K:ℤ)-d)*H*(E-2*G)-(H+1),by omega,by exact_mod_cast h,?_⟩
  rw [← hR]
  unfold R
  linear_combination (-(K-d)*H*(E-2*G)-(H+1):ℤ)*h₄

theorem gap_pair {E G H d K L R P : ℤ}
    (hd : L=K+d) (hR : E*R+G*K*(H+1)=H*G^2*K^2)
    (hP : P*L=H*d^2*E+R-2*H*G*d^2-d*(H+1)) :
    let A := H*G*d^2
    let B := A+d*(H+1)
    let c := H*G*d
    L*(P*R-c^2*L+(A+B)*c)=(R-A)*(R-B) := by
  dsimp
  linear_combination R*hP+H*d^2*hR+
    (-H^2*G^2*d^2*(L+K+d)+(H*G*d^2+(H*G*d^2+d*(H+1)))*(H*G*d))*hd

theorem gap_value {E G H d K L X V : ℤ}
    (hd : L=K+d) (hx : X=K*(E-G)+1) (hv : V=X*H+1) :
    let A := H*G*d^2
    let B := A+d*(H+1)
    let c := H*G*d
    A*(d*V+c*L+H*d^2*E)=c*L*(H*d^2*E)+A*B := by
  dsimp
  rw [hv,hx,hd]
  ring

theorem gap_reverse {L R P c A B α J : ℤ} {i : ℕ}
    (hc : 0<c) (hz : x L R P A B c (i+2)=0)
    (hα : x L R P A B c (i+1)=α*c^i) (hp : P*L=J+R-A-B) :
    ∃ z : ℕ → ℤ, z 0=0 ∧ z 1=c*α ∧
      (∀ j : ℕ, z (j+2)=P*z (j+1)-c^2*z j+(A+B)*c^(j+2)) ∧
      z (i+3)=J*c^(i+3) ∧ z (i+3-1)=L*c^(i+3) := by
  -- Only the sum of the two coefficients enters the recurrence. Moving
  -- the first coefficient to one lets the terminal value be arbitrary.
  have h (n : ℕ) : x L R P 1 (A+B-1) c n=x L R P A B c n := by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more j h₁ h₂ =>
      simp only [x,h₁,h₂,show 1+(A+B-1)=A+B by ring]
  obtain ⟨z,h₀,h₁,hr,hE,hL⟩ := reverse_orbit (A:=1) (B:=A+B-1) (E:=J) hc
    ((h _).trans hz) ((h _).trans hα) (by linear_combination hp)
  rw [show 1+(A+B-1)=A+B by ring] at hr
  rw [one_mul] at hE
  exact ⟨z,h₀,h₁,hr,hE,hL⟩

end A211384ABC

#print axioms A211384ABC.gap_relation
#print axioms A211384ABC.gap_reverse
