import A211384Track22FiniteJointLossTwinPair

/-!
# Three more interpolation bounds with the doubled common divisor retained
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointR (x : Nat) := (4*x+6)/7

theorem Prior.joint_twin_shift (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (hi : 1< i) (he : r*i=5*x) :
    (13≤r → Q 3 i * a x ≤ a (4*x)) ∧
    (19≤r → Q 3 i * a (jointR x) ≤ a (2*jointH x)) ∧
    (27≤r → Q 3 i * a (x/11) ≤ a (jointR x)) := by
  unfold jointH jointR
  refine ⟨?_,?_,?_⟩
  · intro hr
    exact h.joint_shift hn hi he (by decide : 0<1) (by decide : 0<1)
      (k:=1) (b:=4) (j:=4*r/15) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · intro hr
    exact h.joint_shift hn hi he (by decide : 0<5) (by decide : 0<5)
      (k:=3) (b:=12) (j:=4*r/25) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  intro hr
  exact h.joint_shift hn hi he (by decide : 0<11) (by decide : 0<7)
    (k:=1) (b:=4) (j:=4*r/105) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem joint_next_27 (hr : Nat.Prime r) (hl : 23<r) : 27≤r := by
  have := (joint_next hr (by decide) (by decide) hl).1
  have := odd_prime_not_even (prime_iff.mpr hr) (by omega)
  have : r≠25 := by rintro rfl; exact (by decide : ¬Nat.Prime 25) hr
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_twin_shift
#print axioms A211384Rounding.joint_next_27
