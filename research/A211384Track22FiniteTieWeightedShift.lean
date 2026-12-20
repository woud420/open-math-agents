import A211384Track22FiniteTieWeightedFour

/-!
# Applying three shifted intervals with the extra polynomial cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_weight_three_shift (h : Prior n)
    (hr : 3≤r) (hs : 3≤s) (hu : 1<u) (hy : 0<y)
    (hn : v<n) (hl : TiePaid n (2*(r*(s*(u*y)))) x) (hd : 5*(2*(r*(s*(u*y))))≤6*v)
    (hv : SmallLane r s u k m) (hj : 0<j) (ho : ¬2∣j) (hh : 2*(j*s)≤k*u) (hw : u≤80000*j) :
    Q 2 (s*(u*y))*Q 2 (r*(u*y))*Q 2 (r*(s*y))*(Q 2 (15*x)*(6*(2*(r*(s*(u*y))))^2))≤
      a v := by
  have h₁ := h.small_initial_shift hr hs hu hy hn (by omega) hj ho hh hv
  have h₂ := Nat.mul_le_mul_right (r*(s*y)) hw
  rw [Nat.mul_assoc,Nat.mul_left_comm u r,Nat.mul_left_comm u s] at h₂
  have h₃ : j*(r*(s*y))<n := by
    have h₄ := Nat.mul_le_mul_left r (Nat.mul_le_mul_right y hh)
    obtain ⟨_,_,_,_,_,h₅,h₆⟩ := hv
    have h₇ := Nat.mul_le_mul_right (u*y) h₅
    have h₈ := Nat.mul_le_mul_right (s*(u*y)) h₆
    rw [Nat.mul_assoc,Nat.mul_assoc k,Nat.mul_assoc j,Nat.mul_left_comm r 2,Nat.mul_left_comm r j,Nat.mul_left_comm r k] at h₄
    rw [Nat.mul_comm _ r,Nat.mul_assoc,Nat.mul_assoc 2,Nat.mul_left_comm r 2,Nat.mul_assoc m,Nat.mul_left_comm r k] at h₇
    rw [Nat.mul_assoc,Nat.mul_assoc 5] at h₈
    omega
  have ha := hl.1.1 _
    (by omega : 2*(r*(s*(u*y)))≤160000*(j*(r*(s*y)))) h₃
  exact Nat.le_trans (Nat.mul_le_mul_left _ ha) h₁

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_weight_three_shift
