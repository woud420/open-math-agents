import A211384Track22JointFixedSeventyCube

/-!
# Fitting six intermediate intervals at 71
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxHeartbeats 1100000 in
theorem Prior.fixed_seventy_middle (h : Prior n)
    (hy : 10000≤y) (hz : 71*y≤6*z) (hu : 2*z≤71*y) (hn : 2*(71*z)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (71*y)≤b) (_hh : Q 2 z≤b) (hg : Q 2 (71*z)≤b) :
    Q 71 y^3≤b^10*Q 71 z^2 := by
  let d := (71*y+4)/5
  have hd : 71*y≤5*d ∧ 5*d≤71*y+4 := by unfold d;omega
  by_cases hz14 : z≤14*y
  · let e := (71*y+3)/4
    have he : 71*y≤4*e ∧ 4*e≤71*y+3 := by unfold e;omega
    apply h.fixed_seventy_cube hy (by omega) (by omega) hn (by omega) hc hf hg hd
      (by decide : 0<4) (by decide : 0<21) (.inr (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<9) (by decide : 0<7) (.inl (by decide))
      (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
  by_cases hz16 : z≤16*y
  · let e := (71*y+4)/5
    have he : 71*y≤5*e ∧ 5*e≤71*y+4 := by unfold e;omega
    apply h.fixed_seventy_cube hy (by omega) (by omega) hn (by omega) hc hf hg hd
      (by decide : 0<5) (by decide : 0<26) (.inl (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<8) (by decide : 0<9) (.inr (by decide))
      (by omega : 1<19*y/10) (by omega) (by omega) (by omega) (by omega)
  by_cases hz21 : z≤21*y
  · let e := (71*y+5)/6
    have he : 71*y≤6*e ∧ 6*e≤71*y+5 := by unfold e;omega
    apply h.fixed_seventy_cube hy (by omega) (by omega) hn (by omega) hc hf hg hd
      (by decide : 0<6) (by decide : 0<31) (.inr (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<6) (by decide : 0<11) (.inr (by decide))
      (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
  by_cases hz25 : z≤25*y
  · let e := (71*y+7)/8
    have he : 71*y≤8*e ∧ 8*e≤71*y+7 := by unfold e;omega
    apply h.fixed_seventy_cube hy (by omega) (by omega) hn (by omega) hc hf hg hd
      (by decide : 0<8) (by decide : 0<41) (.inr (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<5) (by decide : 0<15) (.inl (by decide))
      (by omega : 1<18*y/10) (by omega) (by omega) (by omega) (by omega)
  by_cases hz32 : z≤32*y
  · let e := (71*y+8)/9
    have he : 71*y≤9*e ∧ 9*e≤71*y+8 := by unfold e;omega
    apply h.fixed_seventy_cube hy (by omega) (by omega) hn (by omega) hc hf hg hd
      (by decide : 0<9) (by decide : 0<46) (.inl (by decide)) (by omega : 1<e)
      (by omega) (by omega) (by omega)
    exact h.fixed_fifth_product hy (by omega) hc hf
      (by decide : 0<4) (by decide : 0<17) (.inr (by decide))
      (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)
  let e := (71*y+11)/12
  have he : 71*y≤12*e ∧ 12*e≤71*y+11 := by unfold e;omega
  apply h.fixed_seventy_cube hy (by omega) (by omega) hn (by omega) hc hf hg hd
    (by decide : 0<12) (by decide : 0<61) (.inr (by decide)) (by omega : 1<e)
    (by omega) (by omega) (by omega)
  exact h.fixed_fifth_product hy (by omega) hc hf
    (by decide : 0<3) (by decide : 0<21) (.inl (by decide))
    (by omega : 1<2*y) (by omega) (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_seventy_middle
