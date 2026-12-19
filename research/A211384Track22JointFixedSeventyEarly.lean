import A211384Track22JointFixedSeventyAnchor

/-!
# Two copies of the first product estimate at 71
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.seventy_early (h : Prior n) (ht : 10000≤t) (hv : v=(t+2)/3)
    (hn : 142*t<n) (hc : Q 2 t≤b) :
    Q 3 v^13*a t^4≤b^6*(a (142*t)^2*a (14*v)^2) := by
  obtain ⟨h₁,_,h₃⟩ := h.seventy_anchor ht hv hn hc
  have hh := h.seventy_lower ht hv hn hc
  have h₄ := Nat.mul_le_mul_right (a t) hc
  rw [quot] at h₄
  let j := (9*v+1)/2
  have hj : 9*v≤2*j ∧ 2*j≤9*v+1 := by unfold j;omega
  have hk := h.product (by decide : 0<2) (by decide : 0<5)
    (by omega : 1<j) (.inr (by decide)) (by omega)
  have hp := h.product (by decide : 0<2) (by decide : 0<9)
    (by omega : 1<5*v+1) (.inr (by decide)) (by omega)
  have hq := h.product (by decide : 0<4) (by decide : 0<7)
    (by omega : 1<14*v) (.inr (by decide)) (by omega)
  have he : a (22*v)*Q 3 v ≤ b*a (2*(5*j)) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.mul_assoc,Nat.mul_comm b,Nat.mul_assoc _ b,Nat.mul_comm (a (22*v))]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans h₁ (term_mono (by omega : 9*v≤2*j)))
      (term_mono (by omega : 22*v≤5*j)))
    exact Nat.le_trans hk (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega)) h₄))

  have hr : Q 3 v*a (2*(5*j))≤b*a (95*v) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.mul_right_comm,Nat.mul_comm b,Nat.mul_assoc _ b]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans h₁ (term_mono (by omega : 9*v≤2*(5*v+1))))
      (term_mono (by omega : 2*(5*j)≤9*(5*v+1))))
    exact Nat.le_trans hp (Nat.mul_le_mul (term_mono (by omega))
      (Nat.le_trans (term_mono (by omega)) h₄))

  have h₅ : Q 3 v^4*(a (22*v)*Q 3 v*a t)≤b^3*(a (142*t)*a (14*v)) := by
    have h₆ := Nat.le_trans (Nat.mul_le_mul_left _ he)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_left_comm (Q 3 v) b _))
        (Nat.mul_le_mul_left _ hr))
    have h₇ := Nat.mul_le_mul h₃ h₆
    rw [←Nat.mul_assoc b b, Nat.mul_mul_mul_comm b, ←Nat.pow_two b,←Nat.pow_succ' (m:=b)] at h₇
    apply Nat.le_trans _ (Nat.le_trans h₇ ?_)
    · rw [Nat.pow_succ (Q 3 v) 3]
      exact Nat.le_of_eq (by ac_rfl)
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 56*v≤4*(14*v)))
      (term_mono (by omega : 95*v≤7*(14*v))))
    exact Nat.le_trans hq (Nat.mul_le_mul_right _ (term_mono (by omega)))
  have hv' := Nat.pow_le_pow_left h₅ 2
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow (a (22*v)),Nat.mul_pow (b^3),
    Nat.mul_pow,←Nat.pow_mul b] at hv'
  apply Nat.le_trans _ hv'
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)))
  rw [←Nat.pow_mul,show 13=4*2+(3+2) by decide,Nat.pow_add,Nat.pow_add (Q 3 v) 3,show 4=2+2 by decide,Nat.pow_add (a t)]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.le_refl]

end A211384Rounding
#print axioms A211384Rounding.Prior.seventy_early
