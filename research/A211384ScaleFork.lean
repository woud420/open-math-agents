import A211384ScaleMinima
import A211384ScaleSurge

/-!
# Dilation drops and constraints on a first violating pair

At a threshold pair (u,v) the greedy multiplier B=a(u)/M(u)
satisfies P(B−1)<a(v) and B<gcd(a(u),a(v)).
If u=p^(k+1) is a prime power then Q_p(p^k)>p by the dilation
drop. The two bounds together imply Pp<a(v).
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 1200000

variable {x y u v i j P m k d e p B K : ℕ}

theorem Threshold.multiplier (h : Threshold x y P) (hp : 1≤P)
    (hb : a x=B*K) (hj : incrementAt x≤K) :
    B<(a x).gcd (a y) ∧ P*(B-1)<a y ∧ (K≤a y → P*B<a y) := by
  have h₀ := h.gap_bound hp
  have h₁ := h.factor hp
  have h₂ := h.left
  have h₃ := h.right
  have h₄ : 0<K := (incrementAt_pos h₂).trans_le hj
  have h₅ : a x≤a (x-1)+K := by unfold incrementAt at hj;omega
  refine ⟨?_,?_,?_⟩
  · have h₆ := Nat.mul_pos hp (Nat.gcd_pos_of_pos_left (a y) (pos _ h₂))
    have h₇ := h₁.2.1.trans (Nat.mul_le_mul_right _ hj)
    have h₈ : a x<K*(a x).gcd (a y) := by omega
    rw [mul_comm K] at h₈
    rw [hb] at h₈ ⊢
    exact Nat.lt_of_mul_lt_mul_right h₈
  · have h₆ : (B-1)*K≤a (x-1)+a y := by rw [Nat.sub_mul,one_mul];omega
    have h₇ := (Nat.mul_le_mul_left P h₆).trans_lt
      (h₀.1.trans_le (Nat.mul_le_mul_left _ hj))
    rw [←mul_assoc] at h₇
    exact Nat.lt_of_mul_lt_mul_right h₇
  intro hk
  have h₆ := (Nat.mul_le_mul_left P (show a x≤a (x-1)+a y by omega)).trans_lt
    (h₀.1.trans_le (Nat.mul_le_mul_left _ hj))
  rw [hb,←mul_assoc] at h₆
  exact Nat.lt_of_mul_lt_mul_right h₆

theorem Threshold.greedy_bound (h : Threshold x y P) (hp : 1<P) :
    let B := a (x-1)/M x+1
    B<(a x).gcd (a y) ∧ P*(B-1)<a y ∧ (M x≤a y → P*B<a y) := by
  have h₀ := h.large hp.le
  have h₁ := h.toBelow.two hp.le
  have hx : 3≤x := by
    by_contra! hh
    have h₂ : incrementAt x=2 := by rw [show x=2 by omega];decide
    omega
  exact h.multiplier hp.le (recurrence x hx) (greedy x hx)

theorem Threshold.power (h : Threshold x y P) (hp : 1<P)
    (hp' : p.Prime) (hx : x=p^(k+1)) :
    p<mult p (p^k) ∧ P*p<a y ∧
    mult p (p^k)<(a x).gcd (a y) ∧ P*(mult p (p^k)-1)<a y ∧
    (p^k≤y → P*mult p (p^k)<a y) := by
  have h₀ := h.large hp.le
  have h₁ := h.toBelow.two hp.le
  have h₂ : 3≤x := by
    by_contra! hh
    have h₃ : incrementAt x=2 := by rw [show x=2 by omega];decide
    omega
  have h₃ : incrementAt x≤a (p^k) := (greedy x h₂).trans (by
    rw [hx];exact Nat.le_of_dvd (pos _ (pow_pos hp'.pos k)) (proper_power hp'))
  have h₄ := h.drop (hx.trans (pow_succ' p k)) hp'.two_le
  have h₅ := (mult_lower (Nat.mul_pos (pow_pos hp'.pos k) h.right) p).trans_lt h₄
  have h₆ : a x=mult p (p^k)*a (p^k) := by rw [hx,pow_succ',mult_eq p _]
  obtain ⟨h₇,h₈,h₉⟩ := h.multiplier hp.le h₆ h₃
  exact ⟨h₅,(Nat.mul_le_mul_left P (show p≤mult p (p^k)-1 by omega)).trans_lt h₈,
    h₇,h₈,fun ho => h₉ (increasing.monotone ho)⟩

end A211384Global
#print axioms A211384Global.Threshold.power
#print axioms A211384Global.Threshold.greedy_bound
