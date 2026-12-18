import A211384Direct22Divisor

/-!
# Forcing equality without computing either terminal term

Set A=a(2d−2), X=a(d), J=M(2d−1). A failed equality
T=mK requires either J+1 or mA/X large compared to X−m,
after clearing any denominator of A/(X−m). Under the size bounds, integral
divisibility characterizes equality.
-/

namespace A211384Direct22
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {K T m r s z c : ℕ}

/-- The two equations in the adjacent terms imply
X(T−mK)=(X−m)T−mA. -/
theorem scaled (ha : 0<A) (h : A+T=K*X) (hm : m≤X) (hc : X-m∣c*A)
    (ht : 0<T) (hp : 0<c)
    (hu : c*T<X) (hl : c*A*m≤X*(X-m)) :
    T=K*m := by
  have h₀ : 0<X-m := by
    by_contra! hh
    have h₃ : X-m=0 := by omega
    rw [h₃,zero_dvd_iff] at hc
    rcases mul_eq_zero.mp hc with h'|h'
    · omega
    omega
  have h₁ : c*((X-m)*T)+c*K*m*X=c*A*m+c*T*X := by
    calc
      _ = c*((X-m)*T)+c*(K*X)*m := by ring
      _ = c*((X-m)*T)+c*(A+T)*m := by rw [h]
      _ = c*A*m+c*T*((X-m)+m) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hm]
  have h₂ : X-m∣c*K*(X-m) := dvd_mul_left ..
  have h₃ := Nat.dvd_sub h₂ hc
  have h₄ := Nat.dvd_sub hc h₂
  have h₅ : c*K*(X-m)+c*(K*m)=c*A+c*T := by
    rw [←mul_assoc c K m,←mul_add,Nat.sub_add_cancel hm,mul_assoc,←h,mul_add]
  rcases lt_trichotomy T (K*m) with hh|hh|hh
  · have h₆' := Nat.mul_lt_mul_of_pos_left hh hp
    have h₆ := Nat.le_of_dvd (by omega : 0<c*A-c*K*(X-m)) h₄
    have h₇ := Nat.mul_le_mul_right X (show X-m+c*T≤c*K*m by rw [mul_assoc];omega)
    rw [add_mul,mul_comm (X-m)] at h₇
    have := Nat.mul_pos hp (Nat.mul_pos h₀ ht)
    omega
  · exact hh
  have h₆' := Nat.mul_lt_mul_of_pos_left hh hp
  have h₆ := Nat.le_of_dvd (by omega : 0<c*K*(X-m)-c*A) h₃
  have h₇ : 0<K := Nat.pos_of_mul_pos_right (show 0<K*X by omega)
  have h₈ := Nat.mul_le_mul_right m (show 1≤c*K from Nat.mul_pos hp h₇)
  rw [one_mul,mul_assoc] at h₈
  omega


theorem scaled_force (hd : 3≤d) (hu : Bad (2*d))
    (hm : m≤a d) (hp : 0<c)
    (hs : a d-m∣c*a (2*(d-1)))
    (ht : c*(M (2*d-1)+1)<a d)
    (hl : c*a (2*(d-1))*m≤a d*(a d-m)) :
    rise d=mult 2 d*m ∧ a d-m∣a (2*(d-1)) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := data hd hu
  have h₃ := scaled (pos _ (by omega : 0<2*(d-1))) h₀ hm hs
    (by omega) hp ((Nat.mul_le_mul_left c h₂).trans_lt ht) hl
  rw [prior_eq hu] at h₀ h₃
  exact ⟨h₃,⟨mult 2 d,by rw [mul_comm (a d-m),Nat.mul_sub (mult 2 d)];omega⟩⟩

theorem criterion (hd : 3≤d) (hu : Bad (2*d))
    (hm : m≤a d) (hp : 0<c)
    (ht : c*(M (2*d-1)+1)<a d)
    (hl : c*a (2*(d-1))*m≤a d*(a d-m)) :
    rise d=mult 2 d*m ↔ a d-m∣c*a (2*(d-1)) := by
  refine ⟨?_,fun hs => (scaled_force hd hu hm hp hs ht hl).1⟩
  intro h
  have h₀ := (data hd hu).1
  rw [prior_eq hu,h] at h₀
  exact dvd_mul_of_dvd_right ⟨mult 2 d,by rw [mul_comm (a d-m),Nat.mul_sub (mult 2 d)];omega⟩ _

end A211384Direct22
#print axioms A211384Direct22.scaled_force
#print axioms A211384Direct22.criterion
