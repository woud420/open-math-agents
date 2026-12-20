import A211384Track22FiniteJointLossRatios
import A211384Track22FiniteReturnPayPair

/-!
# Interpolation on the prime deletions above five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointH (x : Nat) := (6*x+4)/5

def jointJ (x : Nat) := (2*x+4)/5

def jointK (x : Nat) := (2*x+2)/3

theorem Prior.joint_shift (h : Prior n) (hn : 15*x≤n)
    (hi : 1< i) (he : r*i=5*x)
    (ha : 0<c) (hb : 0<d) (hc : c*u≤k*x) (hd : b*x≤d*w)
    (hw : w≤15*x-1) (hj : 0<j) (hl : r*k≤5*c*j) (hu : 15*d*j≤r*b) :
    Q 3 i*a u≤a w := by
  have hh := Nat.mul_le_mul_right i hl
  have hg := Nat.mul_le_mul_right i hu
  rw [Nat.mul_right_comm r k,he,
    show 5*x*k=5*(k*x) by ac_rfl,Nat.mul_assoc 5 c j,Nat.mul_assoc 5,
    Nat.mul_assoc c] at hh
  rw [Nat.mul_right_comm r b,he,
    show 15*d*j*i=5*(d*(3*(j*i))) by ring,
    show 5*x*b=5*(b*x) by ac_rfl] at hg
  have hh' := Nat.le_of_mul_le_mul_left hh (by decide : 0<5)
  have hg' := Nat.le_of_mul_le_mul_left hg (by decide : 0<5)
  have h₁ := Nat.le_of_mul_le_mul_left (le_trans hc hh') ha
  have h₂ := Nat.le_of_mul_le_mul_left (le_trans hg' hd) hb
  have := Nat.mul_pos hj (by omega : 0< i)
  exact h.origin_join (by decide : 0<3) hi hj (.inl (by decide)) h₁ h₂ (by omega)

theorem Prior.joint_outer (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (hi : 1< i) (he : r*i=5*x) :
    (7≤r → Q 3 i * a (jointH x) ≤ a (5*x)) ∧
    (11≤r → Q 3 i * a (jointK x) ≤ a (3*x)) ∧
    (13≤r → Q 3 i * a (jointJ x) ≤ a (2*jointH x)) := by
  unfold jointH jointK jointJ
  refine ⟨?_,?_,?_⟩
  · intro hr
    exact h.joint_shift hn hi he (by decide : 0<4) (by decide : 0<1)
      (k:=5) (b:=5) (j:=r/3) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · intro hr
    exact h.joint_shift hn hi he (by decide : 0<10) (by decide : 0<1)
      (k:=7) (b:=3) (j:=r/5) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  intro hr
  exact h.joint_shift hn hi he (by decide : 0<2) (by decide : 0<5)
    (k:=1) (b:=12) (j:=4*r/25) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem Prior.joint_inner (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (hi : 1< i) (he : r*i=5*x) :
    (17≤r → Q 3 i * a (x/8) ≤ a x) ∧
    (19≤r → Q 3 i * a (x/8) ≤ a (2*jointJ x)) ∧
    (23≤r → Q 3 i * a (x/9) ≤ a (jointK x)) := by
  unfold jointK jointJ
  refine ⟨?_,?_,?_⟩
  · intro hr
    exact h.joint_shift hn hi he (by decide : 0<8) (by decide : 0<1)
      (k:=1) (b:=1) (j:=r/15) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · intro hr
    exact h.joint_shift hn hi he (by decide : 0<8) (by decide : 0<5)
      (k:=1) (b:=4) (j:=4*r/75) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  intro hr
  exact h.joint_shift hn hi he (by decide : 0<9) (by decide : 0<3)
    (k:=1) (b:=2) (j:=2*r/45) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_shift
#print axioms A211384Rounding.Prior.joint_outer
#print axioms A211384Rounding.Prior.joint_inner
