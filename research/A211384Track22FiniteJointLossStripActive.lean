import A211384Track22FiniteJointLossStripSelected

/-!
# The interval obstruction applies to every cover of the residual modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_panel_select (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (hm : a (15*x)=modulus (15*x))
    (hh : a (15*x-1)^2<a (15*x))
    (hr : a (15*x-1)<6*(Q 2 (5*x)*Q 2 (3*x)))
    {e : Finset Nat} (he : e⊆rungBand (5*x) 5)
    (hd : 0<d) (hu : d≤a (jointRest x))
    (hv : C 3 5 x∣d*(∏ r∈e,jointCharges x r)) :
    JointPanelOn x e := by
  by_contra! ht
  have hl : JointFloor x 7 e := fun _ hr=>joint_peel_floor x _ (he hr)
  have h₁ := joint_strip_upper (by omega) hm hl hd hv
  have h₂ := (Nat.mul_le_mul_right (a (6*x)^2) (Nat.mul_le_mul_left 36
    (Nat.mul_le_mul_right _ hu))).trans (h.joint_panel_select_bound hn hx he ht)
  have h₃ := A211384Rounding.joint_peel_square (positive (by omega)) (positive (by omega))
    (positive (by omega)) h₁ h₂ (quot 2 (5*x)) (P:=Q 2 (5*x)) (Q:=Q 2 (3*x))
    (by rw [quot,show 2*(3*x)=6*x by omega]) (term_mono (by omega))
  apply Nat.not_lt_of_ge h₃
  rw [Nat.pow_two (a (15*x-1)^2)]
  exact Nat.mul_lt_mul_of_lt_of_le hh (Nat.pow_le_pow_left hr.le _)
    (Nat.pow_pos (lt_of_lt_of_le (positive (by omega)) hr.le))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_panel_select
