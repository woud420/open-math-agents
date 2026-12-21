import A211384Track22FiniteJointLossOrbitFullCost

/-!
# A large last divisor forces the eleven thirds bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_full_last_aux (hc : u≤x*y) (hx : x^2≤b^7) (hy : y^6≤b) :
    u^3≤b^11 := by
  have h₁ := Nat.pow_le_pow_left hc 6
  rw [Nat.mul_pow,show x^6=(x^2)^3 by ring] at h₁
  have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_left hx 3) hy
  by_contra! h
  apply Nat.not_le_of_lt (Nat.pow_lt_pow_left h (by decide : (2:Nat)≠0))
  exact le_trans (le_of_eq (by ring)) (le_trans h₁ (le_trans h₂ (le_of_eq (by ring))))

theorem Prior.joint_full_last (h : Prior n) (o : JointFull z p r s t u v w) (hn : z≤n)
    (hm : a z=modulus z) (ha : a (2*z)=modulus (2*z)) (hj : 2*p^6≤w) :
    a (2*z)^3≤a (z-1)^11 := by
  obtain ⟨x,hx,hd⟩ := o.decomp
  have hp := o.hl
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  have hw := o.hw
  have hq := (joint_orbit_factor o.fp).prime
  have h₁ := h.joint_orbit_five hq
    (joint_orbit_factor o.fr).prime (joint_orbit_factor o.fs).prime
    (joint_orbit_factor o.ft).prime (joint_orbit_factor o.fu).prime (joint_orbit_factor o.fv).prime
    hp hr hs ht hu hv (Nat.mul_pos (by omega : 0<w) hx) hd hn
  have h₂ := o.cost hx hd hm ha
  unfold SpanDoubleCost at h₂
  rw [Nat.mul_right_comm _ (a _) (Q p _)] at h₂
  refine joint_full_last_aux h₂ (le_trans (Nat.le_mul_of_pos_left _ ?_) h₁) ?_
  · repeat' first | apply Nat.mul_pos | apply Nat.pow_pos | apply positive | omega
  let i := r*(s*(t*(u*(v*x))))
  have hi : 0< i := by unfold i;repeat' first | apply Nat.mul_pos | omega
  have he : z=p*w*i := by rw [hd];unfold i;ac_rfl
  have h₃ : 2*p^6<p*w := lt_of_le_of_lt hj (lt_index (by omega) (by omega))
  have h₄ := Nat.mul_lt_mul_of_pos_right h₃ hi
  rw [←he,Nat.mul_comm 2, Nat.mul_assoc] at h₄
  have h₅ := h.tie_lift_repeat (by omega : 0<p) (odd_prime_not_even hq (by omega))
    (by omega : 1<2*i) (by decide : 0<1) (t:=6) (by rw [Nat.one_mul];omega)
  rw [Nat.one_mul] at h₅
  exact le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<2*i)))
    (le_trans h₅ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_last
