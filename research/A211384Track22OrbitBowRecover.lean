import A211384Track22OrbitBowUniversal

/-!
# One prescribed trial suffices to detect a unit increment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_recover {X Y K F E T : Nat}
    (hx : X=Y+1) (hy : Y=K*F) (hd : b ∣ E)
    (hb : b ∣ X*T+1) (hf : F < E)
    (hk : 1 < K) (hl : 1 < b) :
    (K-1)*T%b=1 ↔ b ∣ K*(E-F-1) := by
  have ha := Nat.le_mul_of_pos_right K (Nat.sub_pos_of_lt hf)
  have he := Nat.mul_le_mul_left K (Nat.le_of_lt hf)
  have h₁ := orbit_bow_multiple hx hy hd hb (u:=K-1) rfl hf hk
  constructor
  · intro hu
    rw [hu,Nat.one_mul] at h₁
    rw [Nat.mul_sub K (E-F),Nat.mul_one,
      show K*(E-F)-K=K*(E-F)-1-(K-1) by omega]
    exact h₁.1
  intro hu
  have h₂ := Nat.dvd_mul_right_of_dvd hu T
  rw [Nat.mul_sub K (E-F),Nat.mul_one,Nat.mul_sub K E,Nat.sub_mul,Nat.sub_mul] at h₂
  have h₃ := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hd K) T
  have h₄ := Nat.dvd_sub h₃ (Nat.dvd_add h₂ hb)
  have h₅ : K*E*T-(K*E*T-K*F*T-K*T+(X*T+1))=(K-1)*T-1 := by
    have hw := Nat.mul_le_mul_right T he
    have hh := Nat.mul_le_mul_right T ha
    rw [Nat.mul_sub,Nat.sub_mul] at hh
    rw [hx,hy,Nat.succ_mul,Nat.sub_mul,Nat.one_mul]
    omega
  rw [h₅] at h₄
  have ht := orbit_bow_nonzero hb hl
  have hw := Nat.mul_pos (by omega : 0 < K-1) (by
    by_cases hf' : T=0
    · rw [hf',Nat.zero_mod] at ht;omega
    omega : 0 < T)
  obtain ⟨w,hw'⟩ := h₄
  rw [show (K-1)*T=1+b*w by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_recover
