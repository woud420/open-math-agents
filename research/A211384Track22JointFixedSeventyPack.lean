import A211384Track22JointFixedSeventyEarly

/-!
# Sixteen tripling quotients fit across three copies at 71
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.seventy_late (h : Prior n) (ht : 10000≤t) (hv : v=(t+2)/3)
    (hn : 142*t<n) (hc : Q 2 t≤b) :
    Q 3 v^3*a (14*v)^2≤b^4*(a (142*t)*a t) := by
  have h₁ := (h.seventy_anchor ht hv hn hc).1
  have h₂ := Nat.mul_le_mul_right (a t) hc
  rw [quot] at h₂
  let j := (9*v+1)/2
  have hj : 9*v≤2*j ∧ 2*j≤9*v+1 := by unfold j;omega
  have hm := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<5*v) (.inr (by decide)) (by omega)
  have hn' := h.product (by decide : 0<2) (by decide : 0<7)
    (by omega : 1<j) (.inr (by decide)) (by omega)
  have hp := h.product (by decide : 0<6) (by decide : 0<13)
    (by omega : 1<5*v) (.inr (by decide)) (by omega)
  have hg : Q 3 v*a (14*v)≤b*a (30*v) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.mul_right_comm,Nat.mul_comm b,Nat.mul_assoc _ b]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans h₁ (term_mono (by omega : 9*v≤2*(5*v))))
      (term_mono (by omega : 14*v≤3*(5*v))))
    exact Nat.le_trans hm (Nat.mul_le_mul (term_mono (by omega))
      (Nat.le_trans (term_mono (by omega)) h₂))
  have hr : Q 3 v*a (30*v)≤b*a (65*v) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.mul_right_comm,Nat.mul_comm b,Nat.mul_assoc _ b]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans h₁ (term_mono (by omega : 9*v≤2*j)))
      (term_mono (by omega : 30*v≤7*j)))
    exact Nat.le_trans hn' (Nat.mul_le_mul (term_mono (by omega))
      (Nat.le_trans (term_mono (by omega)) h₂))
  have hs := Nat.le_trans (Nat.mul_le_mul_left _ hg)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_left_comm (Q 3 v) b _))
      (Nat.mul_le_mul_left _ hr))
  have hw := Nat.mul_le_mul hg hs
  rw [←Nat.mul_assoc b b,Nat.mul_mul_mul_comm b,←Nat.pow_two b,←Nat.pow_succ' (m:=b)] at hw
  apply Nat.le_trans _ (Nat.le_trans hw ?_)
  · rw [Nat.pow_succ (Q 3 v) 2,Nat.pow_two,Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.pow_succ b 3,Nat.mul_assoc (b^3)]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_left_comm b]
  exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 30*v≤6*(5*v)))
    (term_mono (by omega : 65*v≤13*(5*v)))) (Nat.le_trans hp
      (Nat.mul_le_mul (term_mono (by omega)) (Nat.le_trans (term_mono (by omega)) h₂)))

theorem Prior.fixed_seventy_pack (h : Prior n) (ht : 10000≤t) (hn : 142*t<n)
    (hc : Q 2 t≤b) :
    Q 3 ((t+2)/3)^16*a t^3≤b^10*a (142*t)^3 := by
  let v := (t+2)/3
  have ha := h.seventy_early ht (v:=v) rfl hn hc
  have hb := h.seventy_late ht (v:=v) rfl hn hc
  have hh := Nat.mul_le_mul_left (Q 3 v^3) ha
  rw [Nat.mul_left_comm _ (b^6), Nat.mul_left_comm _ (a (142*t)^2)] at hh
  have hs := Nat.le_trans hh (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_assoc _ (a t^3),←Nat.pow_succ (a t) 3,
    show 16=3+13 by decide,Nat.pow_add, Nat.mul_assoc (Q 3 _ ^ 3)]
  apply Nat.le_trans hs
  rw [show 10=6+4 by decide,Nat.pow_add,Nat.pow_succ (a (142*t)) 2]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.le_refl]

end A211384Rounding
#print axioms A211384Rounding.Prior.seventy_late
#print axioms A211384Rounding.Prior.fixed_seventy_pack
