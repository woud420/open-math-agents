import A211384Track22FiniteCofaceForwardDescent
import A211384Track22FiniteEqualModulus

/-!
# Keeping the fourth power in the short interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem forward_fourth {J X Y M L D : Nat} (hy : 6≤Y) (hs : Y<2*(J+1))
    (ha : J*Y^2<M*X) (hh : J*X<M*(X+L*D))
    (hl : 2*M≤J) :
    Y^4<16*M^2*L*D := by
  have hx : J*X<2*M*L*D := by
    have h₁ := Nat.mul_le_mul_right X hl
    rw [Nat.mul_add,←Nat.mul_assoc M L] at hh
    rw [Nat.mul_assoc] at h₁
    rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
    omega
  have hu : 0<J := by omega
  have hm : 0<M := Nat.pos_of_mul_pos_right (by omega : 0<M*X)
  have h₁ : Y^2≤8*J^2 := by
    have ht : 3≤J := by omega
    nlinarith [show Y≤2*J+1 by omega]
  calc
    _ = Y^2*Y^2 := by ring
    _ ≤ 8*J^2*Y^2 := Nat.mul_le_mul_right _ h₁
    _ = 8*(J*(J*Y^2)) := by ring
    _ < 8*(J*(M*X)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left ha hu) (by decide)
    _ = 8*M*(J*X) := by ring
    _ < 8*M*(2*M*L*D) := Nat.mul_lt_mul_of_pos_left hx (Nat.mul_pos (by decide) hm)
    _ = _ := by ring

theorem forward_narrow (hp : 11≤p) (hz : 27≤z) :
    3*forwardEnd p z≤4*(z-1) := by
  have hg := (forward_end (by omega : 5≤p) (by omega : 1<z)).2.1
  have hh := Nat.mul_le_mul_left 3 hg.le
  rw [Nat.mul_left_comm 3 (p-2)] at hh
  by_contra! hn
  have hi := Nat.mul_le_mul_left (p-2) hn
  rw [Nat.mul_succ,Nat.mul_left_comm (p-2) 4,Nat.mul_sub,Nat.mul_one,
    Nat.sub_mul p 2 z] at hi
  have hw := Nat.mul_le_mul_left (p-8) hz
  rw [Nat.mul_comm _ 27,Nat.sub_mul] at hw
  omega

end A211384Rounding
#print axioms A211384Rounding.forward_fourth
#print axioms A211384Rounding.forward_narrow
