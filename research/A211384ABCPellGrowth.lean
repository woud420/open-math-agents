import Mathlib.Tactic

/-!
# Size bounds for the reversed half-index recurrence

At a stopping root, scale the reversed recurrence by powers of c.
Every step then multiplies the scaled value by a factor between P/2
and 2P. The single extra factor P in the height hypothesis absorbs
all powers of 2, so the estimates are uniform in the depth m.
-/

namespace A211384ABC

set_option maxHeartbeats 1600000

private theorem pell_step {z : ℕ → ℤ} {P c A B α : ℤ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c) (hα : α=A ∨ α=B)
    (hp : 8*c^2 ≤ P) (h₀ : z 0=0) (h₁ : z 1=c*α)
    (hz : ∀ i : ℕ, z (i+2)=P*z (i+1)-c^2*z i+(A+B)*c^(i+2)) (n : ℕ) :
    0 ≤ z n ∧ z n ≤ z (n+1) ∧ c^(n+1) ≤ z (n+1) ∧
      P^n ≤ 2^n*z (n+1) ∧ z (n+1) ≤ (2*P)^n*(c*α) := by
  have hP : 0 ≤ P := (show 0 ≤ 8*c^2 by positivity).trans hp
  have hc₀ : 0<c := by omega
  induction n with
  | zero =>
    have hα' : 1 ≤ α := by omega
    have ht := le_mul_of_one_le_right hc₀.le hα'
    simp only [h₀,h₁,pow_zero,Nat.zero_add,pow_one,one_mul]
    omega
  | succ n ih =>
    obtain ⟨hn,hn',hc',hl,hu⟩ := ih
    have hn₁ : 0 ≤ z (n+1) := hn.trans hn'
    have h₂ : 2*c^2*z n ≤ P*z (n+1) :=
      mul_le_mul (by nlinarith) hn' hn hP
    have h₃ : 0 ≤ (A+B)*c^(n+2) := mul_nonneg (by omega) (by positivity)
    have h₄ : (A+B)*c^(n+2) ≤ P*z (n+1) := by
      rw [pow_succ',← mul_assoc]
      exact mul_le_mul (by nlinarith) hc' (by positivity) hP
    have h₅ : 0 ≤ c^2*z n := by positivity
    have h₆ : P*z (n+1) ≤ 2*z (n+2) := by rw [hz]; linarith only [h₂,h₃]
    have h₇ : z (n+2) ≤ 2*P*z (n+1) := by rw [hz]; linarith only [h₄,h₅]
    have h₈ := mul_le_mul_of_nonneg_right (show 2*c ≤ P by nlinarith) hn₁
    have h₉ : c*z (n+1) ≤ z (n+2) := by linarith only [h₆,h₈]
    refine ⟨hn₁,(le_mul_of_one_le_left hn₁ (by omega : 1 ≤ c)).trans h₉,?_,?_,?_⟩
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hc' hc₀.le).trans h₉
    · rw [pow_succ',pow_succ']
      calc
        _ ≤ P*(2^n*z (n+1)) := mul_le_mul_of_nonneg_left hl hP
        _ = 2^n*(P*z (n+1)) := by ring
        _ ≤ 2^n*(2*z (n+2)) := mul_le_mul_of_nonneg_left h₆ (by positivity)
        _ = _ := by ring
    rw [pow_succ',mul_assoc]
    exact h₇.trans (mul_le_mul_of_nonneg_left hu (by positivity))

theorem pell_growth {z : ℕ → ℤ} {P c A B α m E L K X F : ℕ}
    (hc : 2 ≤ c) (ha : 0<A) (hab : A<B) (hb : B≤4*c) (hα : α=A ∨ α=B)
    (hm : 3 ≤ m) (hp : (100*c)^(100*m) < P)
    (h₀ : z 0=0) (h₁ : z 1=(c:ℤ)*α)
    (hz : ∀ i : ℕ, z (i+2)=(P:ℤ)*z (i+1)-(c:ℤ)^2*z i+
      ((A:ℤ)+B)*(c:ℤ)^(i+2))
    (he : z m=(A:ℤ)*E*(c:ℤ)^m) (hl : z (m-1)=(L:ℤ)*(c:ℤ)^m)
    (hF : z m ≤ (c:ℤ)*(P+2*c)*B*(F:ℤ)^2)
    (hx : X=K*(E-1)+1) (hk : K≤L) :
    P^(m-3) ≤ F^2 ∧ X ≤ P^(2*m+2) := by
  have hc₀ : 0 < c := by omega
  have hp₀ : 0 < P := by omega
  have hp₁ : (100*c)^2 ≤ P :=
    (Nat.pow_le_pow_right (by positivity) (by omega : 2 ≤ 100*m)).trans hp.le
  have hp₂ : 8*c^2 ≤ P := by nlinarith
  have hp₃ : 2*c ≤ P := by nlinarith
  have hα' : c*α ≤ (100*c)^2 := by
    have : α ≤ 4*c := by omega
    nlinarith
  have hsmall : 2^(m-1)*(100*c)^2 ≤ P := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ 100*c) _)).trans
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by positivity) (by omega)).trans hp.le
  have hh := pell_step (P:=(P:ℤ)) (c:=(c:ℤ)) (A:=(A:ℤ)) (B:=(B:ℤ)) (α:=(α:ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hp₂) h₀ h₁ hz (m-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hh
  obtain ⟨_,hmono,_,hlo,hup⟩ := hh
  have hz' : z m ≤ (P:ℤ)^m := by
    apply hup.trans
    suffices h : (2*P)^(m-1)*(c*α) ≤ P^m by exact_mod_cast h
    rw [mul_pow,mul_right_comm]
    have h := (Nat.mul_le_mul_left (2^(m-1)) hα').trans hsmall
    apply (Nat.mul_le_mul_right _ h).trans
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hk' : K ≤ P^m := by
    apply hk.trans
    apply (Nat.le_mul_of_pos_right L (pow_pos hc₀ m)).trans
    rw [hl] at hmono
    exact_mod_cast hmono.trans hz'
  have he' : E ≤ P^m := by
    apply (Nat.le_mul_of_pos_left E ha).trans
    apply (Nat.le_mul_of_pos_right (A*E) (pow_pos hc₀ m)).trans
    rw [he] at hz'
    exact_mod_cast hz'
  constructor
  · have h₀' := hlo.trans (mul_le_mul_of_nonneg_left hF (by positivity))
    have h₁' : P^(m-1) ≤ 2^(m-1)*(c*(P+2*c)*B*F^2) := by exact_mod_cast h₀'
    have h₂' : 2^(m-1)*(2*c*B) ≤ P :=
      (Nat.mul_le_mul_left _ (by nlinarith : 2*c*B ≤ (100*c)^2)).trans hsmall
    have h₃' : P^(m-1) ≤ P^2*F^2 := by
      calc
        _ ≤ 2^(m-1)*(c*(P+2*c)*B*F^2) := h₁'
        _ ≤ 2^(m-1)*(c*(2*P)*B*F^2) := by gcongr; omega
        _ = (2^(m-1)*(2*c*B))*P*F^2 := by ring
        _ ≤ P*P*F^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂')
        _ = _ := by ring
    rw [show m-1=2+(m-3) by omega,pow_add] at h₃'
    exact Nat.le_of_mul_le_mul_left h₃' (pow_pos hp₀ 2)
  have h₄ : K*(E-1) ≤ P^(2*m) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul hk' ((Nat.sub_le ..).trans he')
  have h₅ : P^(2*m) < P^(2*m+2) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end A211384ABC

#print axioms A211384ABC.pell_growth
