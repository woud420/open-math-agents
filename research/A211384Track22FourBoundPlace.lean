import A211384Track22FourBoundAdjust

/-!
# Two sevenfold transfers via the same odd multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_room (hx : 1000≤x) (hy : 50*x≤y) :
    ∃ d i, d≤2*x ∧ 7*x≤4*d ∧ 0<i ∧ ¬2∣i ∧ y≤3*(i*d) ∧ 18*(i*d)≤7*y := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<6*x) (by omega : 0<y)
  rw [Nat.mul_left_comm i 6] at h₁ h₂
  have hk := Nat.mul_le_mul_left i hx
  rw [Nat.mul_comm i 1000] at hk
  have ht : 100*(i*x)≤21*y := by omega
  obtain ⟨d,_,hd,hd'⟩ := ceil_mul (by omega : 0<3*i) (by omega : 0<y)
  rw [Nat.mul_comm d,Nat.mul_assoc] at hd hd'
  let e := max d ((7*x+3)/4)
  have hh : 7*x≤4*((7*x+3)/4) ∧ 4*((7*x+3)/4)≤7*x+3 := by omega
  have h₃ := Nat.mul_le_mul_left i hh.2
  rw [Nat.mul_left_comm i 4,Nat.mul_add,Nat.mul_left_comm i 7,Nat.mul_comm i 3] at h₃
  have h₄ : d≤2*x := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left i (show 2*x+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at this
    omega
  refine ⟨e,i,by unfold e;omega,by unfold e;omega,hi,ho,?_,?_⟩
  · exact Nat.le_trans hd (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_max_left ..)))
  unfold e
  by_cases he : d≤(7*x+3)/4
  · rw [Nat.max_eq_right he]
    omega
  rw [Nat.max_eq_left (by omega)]
  omega

end A211384Rounding
#print axioms A211384Rounding.fb_room
