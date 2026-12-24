import A211384Track22RecoverSlowCount

/-!
# All but the strict quotient falls cost at most the growth at the doubled indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def badJump (p i : ℕ) :=
  if Q p i < Q p (i-1) then a i-a (i-1) else 0

theorem jump_cover (p i : ℕ) :
    a (p*i)*a (i+1) ≤ a (p*(i+1))*(a i+badJump p (i+1)) := by
  unfold badJump
  rw [Nat.add_sub_cancel]
  split
  · rw [Nat.add_sub_of_le (increases i).le]
    exact Nat.mul_le_mul_right _ (term_mono (Nat.mul_le_mul_left p (Nat.le_succ i)))
  rename_i hh
  have hg := Nat.mul_le_mul_right (a i*a (i+1)) (Nat.le_of_not_lt hh)
  rw [Nat.add_zero,←quot p i,←quot p (i+1)]
  convert hg using 1 <;> ac_rfl

theorem jump_cost (hx : 0 < x) (hp : 0 < p) (hy : x ≤ y) :
    a (p*x)*a y ≤ a (p*y)*(a x+∑ i ∈ Ioc x y, badJump p i) := by
  induction y,hy using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have hs : Ioc x (y+1) = insert (y+1) (Ioc x y) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hs,sum_insert (by simp),Nat.add_comm (badJump p _),←Nat.add_assoc]
    apply Nat.le_of_mul_le_mul_left _ (positive (Nat.mul_pos hp (show 0 < y by omega)))
    rw [Nat.mul_left_comm (a (p*y)),Nat.mul_left_comm (a (p*y)) (a (p*(y+1)))]
    apply (Nat.mul_le_mul_left _ (jump_cover p y)).trans
    rw [Nat.mul_left_comm (a (p*x))]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_add,Nat.mul_add (a (p*y))]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (term_mono (Nat.mul_le_mul_left p hy)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.jump_cover
#print axioms A211384Rounding.LastFall.jump_cost
