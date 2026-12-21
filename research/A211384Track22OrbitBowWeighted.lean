import A211384Track22OrbitBowTransfer

/-!
# Testing a composite divisor with any positive inverse from opposite-side divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_weighted (hd : 3 ≤ d) {H C : Nat}
    (he : H*a d=C+1) (hb : b ∣ a (d-1)) (hc : b ∣ C)
    (hl : H*modulus d ≤ b) :
    H=1 ∧ a d=a (d-1)+1 := by
  have hh := Nat.pos_of_mul_pos_right (by omega : 0 < H*a d)
  have hg := gap (Nat.sub_le d 1)
  have h₁ := Nat.mul_le_mul_left H (step_le hd)
  rw [Nat.mul_add] at h₁
  have h₂ := Nat.mul_le_mul_left H (show a (d-1)+1 ≤ a d by omega)
  rw [Nat.mul_succ] at h₂
  have h₃ : C=H*a (d-1) := by
    apply Nat.le_antisymm _ (by omega)
    apply Nat.le_of_not_lt
    intro hm
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hm) (Nat.dvd_sub hc (Nat.dvd_mul_left_of_dvd hb H))
    omega
  have h₄ : H=1 := by omega
  rw [h₄,Nat.one_mul] at he h₃
  exact ⟨h₄,by omega⟩

theorem orbit_bow_weighted_gap (hd : 3 ≤ d) {H C : Nat}
    (he : H*a d=C+1) (hb : b ∣ a (d-1)) (hc : b ∣ C)
    (hn : a d ≠ a (d-1)+1) :
    b+1 ≤ H*(a d-a (d-1)) ∧ b < H*modulus d := by
  have hh := Nat.pos_of_mul_pos_right (by omega : 0 < H*a d)
  have hg := gap (Nat.sub_le d 1)
  have h₁ := Nat.mul_le_mul_left H (step_le hd)
  rw [Nat.mul_add] at h₁
  have h₂ := Nat.mul_le_mul_left H (show a (d-1)+2 ≤ a d by omega)
  rw [Nat.mul_add,Nat.mul_comm H 2] at h₂
  have := Nat.le_of_dvd (by omega : 0 < C-H*a (d-1)) (Nat.dvd_sub hc (Nat.dvd_mul_left_of_dvd hb H))
  rw [Nat.mul_sub]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_weighted
#print axioms A211384Rounding.orbit_bow_weighted_gap
