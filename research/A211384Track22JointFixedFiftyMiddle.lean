import A211384Track22JointFixedFiftyCube

/-!
# Cubic transfer across the intermediate gap at 53 and 59
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxHeartbeats 1100000 in
theorem Prior.fixed_fifty_middle (h : Prior n) (hpr : p=53 ∨ p=59)
    (hy : 10000≤y) (hz : p*y≤6*z) (hu : 2*z≤p*y) (hn : 2*(p*z)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (p*y)≤b) (hh : Q 2 z≤b) (hg : Q 2 (p*z)≤b) :
    Q p y^3≤b^10*Q p z^2 := by
  have hp : 53≤p := by omega
  have hp' : p≤59 := by omega
  let d := (p*y+4)/5
  have hd : p*y≤5*d ∧ 5*d≤p*y+4 := by unfold d;omega
  have h₁ := Nat.mul_le_mul_right y hp
  have h₂ := Nat.mul_le_mul_right y hp'
  have h₃ := Nat.mul_le_mul_left p (by omega : 8*y≤z)
  rw [Nat.mul_left_comm] at h₃
  have h₄ := Nat.mul_le_mul_right z hp
  have h₅ : p*y=53*y ∨ p*y=59*y := by rcases hpr with rfl|rfl <;> omega
  by_cases h₆ : z≤11*y
  · let e := (p*y+2)/3
    have he : p*y≤3*e ∧ 3*e≤p*y+2 := by unfold e;omega
    have := Nat.mul_le_mul_left p (by omega : 81*y≤10*z)
    rw [Nat.mul_left_comm,Nat.mul_left_comm p 10] at this
    apply h.fixed_fifty_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<3) (by decide : 0<16) (.inl (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_first hy (by omega) h₆ (by omega) hc hf hh (by omega)
  by_cases hz14 : z≤14*y
  · let e := (p*y+3)/4
    have he : p*y≤4*e ∧ 4*e≤p*y+3 := by unfold e;omega
    have := Nat.mul_le_mul_left p (by omega : 11*y≤z)
    rw [Nat.mul_left_comm] at this
    apply h.fixed_fifty_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<4) (by decide : 0<21) (.inr (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    rcases h₅ with h₅|h₅
    · exact h.fixed_fifth_product hy (by omega) hc hf
        (by decide : 0<7) (by decide : 0<7) (.inl (by decide))
        (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<8) (by decide : 0<7) (.inr (by decide))
      (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
  by_cases hz16 : z≤16*y
  · let e := (p*y+4)/5
    have he : p*y≤5*e ∧ 5*e≤p*y+4 := by unfold e;omega
    have := Nat.mul_le_mul_left p (by omega : 14*y≤z)
    rw [Nat.mul_left_comm] at this
    apply h.fixed_fifty_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<5) (by decide : 0<26) (.inl (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    rcases h₅ with h₅|h₅
    · exact h.fixed_fifth_product hy (by omega) hc hf
        (by decide : 0<6) (by decide : 0<9) (.inr (by decide))
        (by omega : 1<19*y/10) (by omega) (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<6) (by decide : 0<9) (.inr (by decide))
      (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
  by_cases hz21 : z≤21*y
  · let e := (p*y+5)/6
    have he : p*y≤6*e ∧ 6*e≤p*y+5 := by unfold e;omega
    have := Nat.mul_le_mul_left p (by omega : 16*y≤z)
    rw [Nat.mul_left_comm] at this
    apply h.fixed_fifty_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<6) (by decide : 0<31) (.inr (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<5) (by decide : 0<11) (.inl (by decide))
      (by omega : 1<max ((21*y+10)/11) ((p*y+29)/30)) (by omega) (by omega) (by omega) (by omega)
  by_cases hz26 : z≤26*y
  · let e := (p*y+7)/8
    have he : p*y≤8*e ∧ 8*e≤p*y+7 := by unfold e;omega
    have := Nat.mul_le_mul_left p (by omega : 21*y≤z)
    rw [Nat.mul_left_comm] at this
    apply h.fixed_fifty_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<8) (by decide : 0<41) (.inr (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<4) (by decide : 0<13) (.inr (by decide))
      (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
  let e := (p*y+9)/10
  have he : p*y≤10*e ∧ 10*e≤p*y+9 := by unfold e;omega
  have := Nat.mul_le_mul_left p (by omega : 26*y≤z)
  rw [Nat.mul_left_comm] at this
  apply h.fixed_fifty_cube hy h₁ h₂ hn (by omega) hc hf hg hd
    (by decide : 0<10) (by decide : 0<51) (.inr (by decide)) (by omega : 1<e)
    (by omega) (by omega) (by omega)
  exact h.fixed_fifth_product hy (by omega) hc hf
    (by decide : 0<3) (by decide : 0<15) (.inl (by decide))
    (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_fifty_middle
