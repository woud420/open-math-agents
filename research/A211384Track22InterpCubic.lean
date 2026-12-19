import A211384Track22InterpTop

/-!
# A cubic obstruction using the quotient at the endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem interp_cubic_aux {U R X Y : Nat} (hj : 0<j) (hm : 0<m)
    (hb : k*X≤R*Y) (hs : m*U≤(j+1)*R)
    (hr : j*(2*v*(Y+2))<m*X) (ha : j*(z-2)<v*((z-2)+2*(j+1)))
    (hp : 0<k) (hu : 0<U) :
    k*U^2<2*R^3 ∨ k*(z-4)*U<4*R^2 := by
  have h₁ : j*(2*v*Y)<m*X :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) hr
  have h₂ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₁ hp)
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left m hb)
  rw [←Nat.mul_assoc j,←Nat.mul_assoc k,←Nat.mul_assoc m] at h₂
  have h₃ := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right h₂) hu
  have h₄ : k*v*U<R^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=j*2)
    rw [show j*2*(k*v*U)=k*(j*(2*v))*U by ac_rfl,Nat.pow_two]
    rw [Nat.mul_right_comm m R] at h₃
    refine Nat.lt_of_lt_of_le h₃ ?_
    rw [←Nat.mul_assoc (j*2)]
    exact Nat.mul_le_mul_right R (Nat.le_trans hs (Nat.mul_le_mul_right _ (by omega)))
  rcases step_half_count ha with h|h
  · left
    have h₅ := Nat.le_trans (Nat.le_mul_of_pos_left U hm)
      (Nat.le_trans hs (Nat.mul_le_mul_right R (by omega : j+1≤2*v)))
    have h₆ := Nat.mul_lt_mul_of_pos_right h₄ (Nat.pos_of_mul_pos_left
      (Nat.lt_of_lt_of_le hu h₅))
    rw [Nat.pow_two U,Nat.pow_succ R 2]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (Nat.mul_le_mul_right U h₅))
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_lt_mul_of_pos_left h₆ (by decide : 0<2))
  right
  have h₅ := Nat.mul_le_mul_right U (Nat.mul_le_mul_left k (by omega : z-4≤4*v))
  rw [Nat.mul_left_comm k 4,Nat.mul_assoc 4] at h₅
  omega

def CubicWindow (p q z k : Nat) :=
  Q p z≤2*Q p (q*z) ∨
    (k*Q p z^2<2*Q p (q*z)^3 ∨ k*(z-4)*Q p z<4*Q p (q*z)^2)

theorem Peak.cubic_window (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hk : 0<k) (ha : k*a z≤Q p (q*z)*a (z-1)) : CubicWindow p q z k := by
  have hc := h.crossing (by omega)
  have ht := hc.loss_slots
  have hp := hc.hp
  have hq := hc.hq
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p)
    (by omega : 0<q)) (by omega : 0<z))
  have hj := Nat.lt_of_lt_of_le hm hc.slots_ge
  rcases h.step_branch hz hs hf with ⟨he,he'⟩|⟨v,_,h₁,h₂⟩
  · rw [he,he',Nat.one_mul] at ht
    exact .inl ht
  exact .inr (interp_cubic_aux hj hm ha ht h₂ h₁ hk (q_pos (by omega) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.interp_cubic_aux
#print axioms A211384Rounding.Peak.cubic_window
