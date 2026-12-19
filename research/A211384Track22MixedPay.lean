import A211384Track22MixedFirst

/-!
# Paying the entire separated prefix of a list of prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.mixed_pack (h : Prior n) (ht : 1000≤t) (hn : 14*t<n)
    (hc : Q 2 (7*t)≤b) :
    Q 2 ((61*t+99)/100)*Q 2 ((56*t+99)/100)*Q 3 ((t+2)/3)≤b*Q 7 t := by
  let u := (61*t+99)/100
  let v := (56*t+99)/100
  let w := (t+2)/3
  have hu : 61*t≤100*u ∧ 100*u≤61*t+99 := by unfold u;omega
  have hv : 56*t≤100*v ∧ 100*v≤56*t+99 := by unfold v;omega
  have hw : t≤3*w ∧ 3*w≤t+2 := by unfold w;omega
  have h₁ := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<w)
    (.inl (by decide)) (by omega)
  have h₂ := h.row (by decide : 0<2) (by decide : 0<5) (by omega : 1<u)
    (.inr (by decide)) (by omega)
  have h₃ := h.row (by decide : 0<2) (by decide : 0<11) (by omega : 1<v)
    (.inr (by decide)) (by omega)
  have h₄ := Nat.mul_le_mul h₁ (term_mono hw.1)
  rw [quot] at h₄
  have h₅ := Nat.mul_le_mul h₂ (Nat.le_trans h₄ (term_mono (by omega : 3*(3*w)≤5*u)))
  rw [quot] at h₅
  have h₆ := Nat.mul_le_mul h₃ (Nat.le_trans h₅ (term_mono (by omega : 2*(5*u)≤11*v)))
  rw [quot] at h₆
  have h₇ := Nat.mul_le_mul_right (a (7*t)) hc
  rw [quot] at h₇
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_comm (Q 2 _),Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,quot]
  exact Nat.le_trans h₆ (Nat.le_trans (term_mono (by omega)) h₇)

theorem Prior.mixed_payment (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y)
    (hz : 2*y≤z) (ht : 42*z≤t) (hn : 14*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b) (hh : Q 2 (7*z)≤b)
    (hu : Q 2 t≤b) (hv : Q 2 (7*t)≤b) :
    Q 7 x^2*Q 7 y*Q 7 z≤b^14*Q 7 t := by
  have ha := h.mixed_x hx hy hz ht hn hc hf hg hh hu
  have hb := h.mixed_y (by omega) hz ht hn hf hh hu
  have hd := h.mixed_single (by omega) (by omega : 14*z≤t) (by omega) hg hu
  have he := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hd
  rw [Nat.mul_mul_mul_comm (b^8),Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add] at he
  have hf' := Nat.le_trans he (Nat.mul_le_mul_left _ (h.mixed_pack (by omega) hn hv))
  rw [←Nat.mul_assoc,←Nat.pow_succ] at hf'
  exact hf'

end A211384Rounding
#print axioms A211384Rounding.Prior.mixed_pack
#print axioms A211384Rounding.Prior.mixed_payment
