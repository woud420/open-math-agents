import A211384Track22FiniteJointLossMildCover

/-!
# Pairing two projected charges at odd shifts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_mild_stack (h : Prior n) (hx : 0<x) (hn : p*x≤n) (hp : 5≤p)
    (ho : ¬2∣p)
    (hi : i∣x) (hj : j∣x) (hm : 0<m) (ha : 3*m< i) (hb : p*i≤m*j) :
    jointMildQ p 3 x i*jointMildQ p 3 x j*a (3*(x/j))≤a (p*x-1) := by
  have hi' := Nat.pos_of_dvd_of_pos hi hx
  have hj' := Nat.pos_of_dvd_of_pos hj hx
  have hk := Nat.div_pos (Nat.le_of_dvd hx hi) hi'
  have he : p*(3*(x/j))≤m*(3*(x/i)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hi' hj')
    calc
      i*j*(p*(3*(x/j))) = (p*i)*(3*(j*(x/j))) := by ac_rfl
      _ ≤ (m*j)*(3*(i*(x/i))) := by
        rw [Nat.mul_div_cancel' hi,Nat.mul_div_cancel' hj]
        exact Nat.mul_le_mul_right _ hb
      _ = _ := by ac_rfl
  have hh : m*(3*(x/i))<x := by
    rw [←Nat.mul_assoc,Nat.mul_comm m 3]
    exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right ha hk) (Nat.mul_div_cancel' hi)
  have hl := Nat.mul_lt_mul_of_pos_left hh (by omega : 0<p)
  unfold jointMildQ
  rw [Nat.mul_assoc,quot]
  exact h.origin_join (by omega) (by omega) hm (.inl ho) he (by omega) (by omega)

theorem Prior.joint_mild_short (h : Prior n) (hx : 0<x) (hn : 7*x≤n)
    (hd : 13∣x) (hi : 17∣x) (hj : j∣x) (hl : 19≤j) :
    jointMildQ 7 3 x 17*a (3*(x/17))*(jointMildQ 7 3 x j*a (3*(x/j)))≤
      a (7*x-1)*a (3*(x/13)) := by
  have h₁ := Nat.mul_div_cancel' hd
  have h₂ := Nat.mul_div_cancel' hi
  have h₃ := Nat.mul_div_cancel' hj
  have h₄ := Nat.le_mul_of_pos_right 13 (Nat.div_pos (Nat.le_of_dvd hx hd) (by decide : 0<13))
  have h₅ := Nat.mul_le_mul_right (x/j) hl
  have h₇ := h.product (by decide : 0<6) (by decide : 0<5) (by omega : 1<3*(x/13))
    (.inr (by decide)) (by omega)
  unfold jointMildQ
  rw [quot,quot]
  exact le_trans (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
    (le_trans h₇ (Nat.mul_le_mul_right _ (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild_stack
#print axioms A211384Rounding.Prior.joint_mild_short
