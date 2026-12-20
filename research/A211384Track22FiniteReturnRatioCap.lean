import A211384Track22FiniteReturnRatio

/-!
# A bound for all early doubling quotients from any approximate return
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_cap_down (h : Prior n) (hz : 11≤z) (hx : z≤x) (hn : 3*x≤n)
    (hk : Q 3 x≤k) : TriplingCap z k := by
  have hh := quotient_spacing (by omega : 0<x) (by decide : 0<1) (by decide : 1≤3)
  have hw := q_pos (by decide : 0<1) (by omega : 0<x)
  have h₁ := h.return_cap (by omega : 11≤x) hn (by omega) hk
  exact ⟨by omega,h₁.large,fun d hd he=>h₁.two d hd (by omega)⟩

theorem Peak.return_ratio_cap (h : Peak p q z) (hz : 11≤z) (hp : 3≤p)
    (hx : 0<x) (hu : 2*x≤z) (hd : x∣q*z) (hl : Q p z≤c*Q p x) :
    TriplingCap z (c*Q 30 x) := by
  have hq := h.pair.right.large
  have hq' := Nat.mul_le_mul_right z hq
  have hs (i y : Nat) (hi : 3≤ i) (hi' : i≤30) (hy : z≤y) (he : Q i y≤c*Q i x) :
      Q 3 y≤c*Q 30 x := by
    have h₁ := quotient_spacing (by omega : 0<y) (by decide : 0<3) hi
    have h₂ := quotient_spacing hx (by omega : 0< i) hi'
    exact le_trans (by omega : Q 3 y≤Q i y) (le_trans he (Nat.mul_le_mul_left _ (by omega)))
  by_cases ht : p≤30
  · have hn := Nat.mul_le_mul_right z (Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega : 0<q)))
    exact h.before.return_cap_down hz (le_refl _) hn (hs p z hp ht (le_refl _) hl)
  obtain ⟨w,hw⟩ := hd
  rw [Nat.mul_comm x w] at hw
  have hm := lt_of_lt_of_le h.loss hl
  rw [hw] at hm
  by_cases hf : w≤30
  · have hv : 3≤w := by
      by_contra! hb
      have := Nat.mul_le_mul_right x (by omega : w≤2)
      omega
    have hi := Nat.mul_le_mul_right x (by omega : w≤p)
    have hn : 3*(p*x)≤p*q*z := by
      rw [Nat.mul_assoc p,hw,Nat.mul_left_comm p]
      exact Nat.mul_le_mul_right _ hv
    have hh := Nat.mul_le_mul_right (Q w x) hm.le
    rw [ratio_swap hx,Nat.mul_right_comm c] at hh
    exact h.before.return_cap_down hz (by omega) hn (hs w _ hv hf (by omega)
      (Nat.le_of_mul_le_mul_right hh (q_pos (by omega) hx)))
  have hn : Prior (p*w*x) := by rw [Nat.mul_assoc,←hw,←Nat.mul_assoc];exact h.before
  obtain ⟨y,hy,hn',hk⟩ := hn.return_six_ratio hx (by omega) (by omega) hm.le
  have h₁ := Nat.mul_le_mul_right (w*x) (by omega : 6≤p)
  rw [←Nat.mul_assoc p] at hn'
  exact hn.return_cap_down hz (by omega) hn'.le
    (le_trans hk.le (Nat.mul_le_mul_left _ (by
      have := quotient_spacing hx (by decide : 0<6) (by decide : 6≤30)
      omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.return_cap_down
#print axioms A211384Rounding.Peak.return_ratio_cap
