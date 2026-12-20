import A211384Track22FiniteJointLossStripC

/-!
# The remainder of the base modulus needs seven large prime-power components
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Finset Nat}

theorem joint_strip_upper (hx : 0<x) (hm : a (15*x)=modulus (15*x))
    (he : JointFloor x 7 e) (hd : 0<d) (hv : C 3 5 x∣d*(∏ r∈e,jointCharges x r)) :
    a (15*x)*a x≤a (5*x)*a (3*x)*(d*(∏ r∈e,jointCharges x r)) := by
  have hg : 0<G 3 5 x := Nat.gcd_pos_of_pos_left _ (q_pos (by decide) hx)
  have ht := Nat.le_of_dvd (Nat.mul_pos hd (Finset.prod_pos (fun r hr=>q_pos
    (by decide) (tie_mass_div (he _ hr).1).1))) hv
  have h₁ := Nat.mul_le_mul_right (a x)
    (Nat.mul_le_mul ht (Nat.le_mul_of_pos_left (L 3 5 x) hg))
  rw [face_pair_mul (by decide) (by decide) hx,show 3*(5*x)=15*x by omega,
    pair_eq,Nat.mul_assoc (Q 3 x),quot,Nat.mul_assoc,
    Nat.mul_right_comm (Q 3 x),quot,Nat.mul_comm (a (3*x))] at h₁
  rw [hm,Nat.mul_comm (a (5*x)*_)]
  exact h₁

theorem Prior.joint_strip_seven (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (ho : ¬2∣15*x) (hm : a (15*x)=modulus (15*x))
    (hh : a (15*x-1)^2<a (15*x))
    (hr : a (15*x-1)<6*(Q 2 (5*x)*Q 2 (3*x)))
    (hd : 0<d) (hu : d≤a (x/9)) :
    7≤(residual (C 3 5 x) d).primeFactors.card := by
  by_contra! ht
  obtain ⟨e,he,hl,hv⟩ := joint_strip_support (by omega : 0<x) ho hd (by omega)
  have h₁ := joint_strip_upper (by omega) hm he hd hv
  have h₂ := h.joint_strip_bound hn hx he hl hu
  have h₃ := A211384Rounding.joint_peel_square (positive (by omega)) (positive (by omega))
    (positive (by omega)) h₁ h₂ (quot 2 (5*x)) (P:=Q 2 (5*x)) (Q:=Q 2 (3*x))
    (by rw [quot,show 2*(3*x)=6*x by omega]) (term_mono (by omega))
  apply Nat.not_lt_of_ge h₃
  rw [Nat.pow_two (a (15*x-1)^2)]
  exact Nat.mul_lt_mul_of_lt_of_le hh (Nat.pow_le_pow_left hr.le _)
    (Nat.pow_pos (lt_of_lt_of_le (positive (by omega)) hr.le))

end A211384Rounding
#print axioms A211384Rounding.joint_strip_upper
#print axioms A211384Rounding.Prior.joint_strip_seven
