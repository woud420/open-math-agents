import A211384Track22OriginFourthPower

/-!
# Sharing the power estimate across two bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem fourth_joint {A B C D R : Nat} (ha : 0<A)
    (hb : B^4≤R) (hc : C^(4*A)≤R^A) (hd : D≤B*C) : D^2≤R := by
  have ht : C^4≤R := by
    apply Nat.le_of_not_lt
    intro he
    rw [Nat.pow_mul] at hc
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_left he (by omega : A≠0)) hc
  have he : D^4≤R^2 := by
    apply Nat.le_trans (Nat.pow_le_pow_left hd _)
    rw [Nat.mul_pow,Nat.pow_two R]
    exact Nat.mul_le_mul hb ht
  apply Nat.le_of_not_lt
  intro hh
  rw [show 4=2*2 by decide,Nat.pow_mul] at he
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_left hh (by decide : 2≠0)) he

end A211384Rounding
#print axioms A211384Rounding.fourth_joint
