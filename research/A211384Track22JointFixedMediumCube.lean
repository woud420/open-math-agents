import A211384Track22JointFixedFifthFit

/-!
# Uniform cubic estimate for medium ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxHeartbeats 900000 in
theorem Prior.fixed_medium_cube (h : Prior n) (hpr : p=41 ∨ p=47)
    (hy : 10000≤y) (hz : 8*y≤z) (hu : 2*z≤p*y) (hn : 2*(p*z)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (p*y)≤b) (hh : Q 2 z≤b) (hg : Q 2 (p*z)≤b) :
    Q p y^3≤b^10*Q p z^2 := by
  have hp : 41≤p := by omega
  have hp' : p≤47 := by omega
  let d := (p*y+4)/5
  have hd : p*y≤5*d ∧ 5*d≤p*y+4 := by unfold d;omega
  have h₁ := Nat.mul_le_mul_right y hp
  have h₂ := Nat.mul_le_mul_right y hp'
  have h₃ := Nat.mul_le_mul_left p hz
  rw [Nat.mul_left_comm] at h₃
  have h₄ := Nat.mul_le_mul_right z hp
  by_cases h₅ : z≤11*y
  · let e := (5*d+2)/3
    have he : 5*d≤3*e ∧ 3*e≤5*d+2 := by unfold e;omega
    apply h.fixed_fifth_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<3) (by decide : 0<15) (by decide) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_first hy h₁ h₅ (by omega) hc hf hh (by omega)
  by_cases h₆ : z≤13*y
  · let e := (p*y+3)/4
    let v := (p*y+23)/24
    have he : p*y≤4*e ∧ 4*e≤p*y+3 := by unfold e;omega
    have hv : p*y≤24*v ∧ 24*v≤p*y+23 := by unfold v;omega
    let u := max v ((13*y+6)/7)
    have hu' : v≤u ∧ 13*y≤7*u ∧ 42*u≤2*(p*y) ∧ u≤2*y := by unfold u;omega
    have := Nat.mul_le_mul_left p (show 11*y≤z from by omega)
    rw [Nat.mul_left_comm] at this
    apply h.fixed_fifth_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<4) (by decide : 0<21) (by decide) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<6) (by decide : 0<7) (.inr (by decide))
      (by omega : 1<u) (by omega) (by omega) (by omega) (by omega)
  by_cases h₇ : z≤16*y
  · have := Nat.mul_le_mul_left p (show 13*y≤z from by omega)
    rw [Nat.mul_left_comm] at this
    apply h.fixed_fifth_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<5) (by decide : 0<25) (by decide) (by omega : 1<d)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<5) (by decide : 0<8) (.inl (by decide))
      (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
  by_cases h₈ : z≤18*y ∨ p≥44 ∧ z≤22*y
  · let e := (p*y+5)/6
    have he : p*y≤6*e ∧ 6*e≤p*y+5 := by unfold e;omega
    have := Nat.mul_le_mul_left p (show 16*y≤z from by omega)
    rw [Nat.mul_left_comm] at this
    apply h.fixed_fifth_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<6) (by decide : 0<31) (by decide) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    rcases h₈ with h₈|⟨h₈,h₉⟩
    · exact h.fixed_fifth_product hy (by omega) hc hf
        (by decide : 0<4) (by decide : 0<9) (.inr (by decide))
        (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
    have := Nat.mul_le_mul_right y h₈
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<4) (by decide : 0<11) (.inr (by decide))
      (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
  by_cases h₉ : p≤41
  · let e := (5*d+6)/7
    have he : 5*d≤7*e ∧ 7*e≤5*d+6 := by unfold e;omega
    have hl := Nat.mul_le_mul_left p (show 18*y≤z from by omega)
    have := Nat.mul_le_mul_right y h₉
    rw [Nat.mul_left_comm] at hl
    apply h.fixed_fifth_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<7) (by decide : 0<35) (by decide) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<3) (by decide : 0<13) (.inl (by decide))
      (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
  let e := (p*y+7)/8
  have he : p*y≤8*e ∧ 8*e≤p*y+7 := by unfold e;omega
  have := Nat.mul_le_mul_left p (show 22*y≤z from by omega)
  rw [Nat.mul_left_comm] at this
  apply h.fixed_fifth_cube hy h₁ h₂ hn (by omega) hc hf hg hd
      (by decide : 0<8) (by decide : 0<41) (by decide) (by omega : 1<e)
    (by omega) (by omega) (by omega)
  exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<3) (by decide : 0<13) (.inl (by decide))
    (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_medium_cube
