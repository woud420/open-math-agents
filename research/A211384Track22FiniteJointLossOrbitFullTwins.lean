import A211384Track22FiniteJointLossOrbitFull5High

/-!
# Two doubled deletions charged to a third intersection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointFiveAt (x i : Nat) := 2*(x/i)
def jointFiveQ (x i : Nat) := Q 5 (jointFiveAt x i)

theorem joint_full_at (hx : 0<x) (hd : i∣x) :
    1<jointFiveAt x i ∧ i*jointFiveAt x i=2*x := by
  have hi : 0< i := Nat.pos_of_dvd_of_pos hd hx
  have := Nat.div_pos (Nat.le_of_dvd hx hd) hi
  unfold jointFiveAt
  rw [Nat.mul_left_comm,Nat.mul_div_cancel' hd]
  omega

theorem joint_full_at_le (hx : 0<x) (hi : i∣x) (hj : j∣x) (hv : 5*j≤m*i) :
    5*jointFiveAt x i≤m*jointFiveAt x j := by
  have hi' := (joint_full_at hx hi).2
  have hj' := (joint_full_at hx hj).2
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos
    (Nat.pos_of_dvd_of_pos hi hx) (Nat.pos_of_dvd_of_pos hj hx))
  calc
    i*j*(5*jointFiveAt x i) = 5*j*(i*jointFiveAt x i) := by ac_rfl
    _ ≤ m*i*(j*jointFiveAt x j) := by rw [hi',hj'];exact Nat.mul_le_mul_right _ hv
    _ = _ := by ac_rfl

theorem Prior.joint_full_twins (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : i∣x) (hj : j∣x) (hd : d∣x)
    (hk : 0<k) (hm : 0<m) (ho : ¬2∣k ∨ ¬2∣m)
    (h₁ : 5*d≤k*i) (h₂ : 5*d≤m*j) (h₃ : 2*(k*m)<5*d) :
    jointFiveQ x i*a (jointFiveAt x i)*(jointFiveQ x j*a (jointFiveAt x j))≤
      a (5*x-1)*a (jointFiveAt x d) := by
  obtain ⟨hy,he⟩ := joint_full_at hx hd
  have h₄ := Nat.mul_lt_mul_of_pos_right h₃ hx
  rw [Nat.mul_comm 2,Nat.mul_assoc,Nat.mul_assoc 5] at h₄
  have h₅ : k*(m*jointFiveAt x d)<5*x := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    rw [Nat.mul_left_comm d k,Nat.mul_left_comm d m,he,Nat.mul_left_comm d 5,
      ←Nat.mul_assoc k m]
    exact h₄
  unfold jointFiveQ
  rw [quot,quot]
  exact le_trans (Nat.mul_le_mul (term_mono (joint_full_at_le hx hi hd h₁))
    (term_mono (joint_full_at_le hx hj hd h₂)))
    (le_trans (h.product hk hm hy ho (by omega)) (Nat.mul_le_mul_right _ (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_twins
