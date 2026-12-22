import A211384Track22FinitePowerCubeEqual

/-!
# Exact growth at a cube without a power assumption on the terms

If a(p³)=Xa(p²) and a(p²) is coprime to X−1, then
a(p³−p)=Xa(p²−1). At a unit step the coprimality is automatic.
-/

namespace A211384Rounding.PowerLoss

variable {p m k D Z u v g : ℕ}

theorem cube_neighbors (hp : p.Prime) (hp₃ : 3 ≤ p)
    (ht : a (p^3) = a p * a (p^2))
    (hc : (a (p^2)).Coprime (a (p-1))) :
    a ((p-1)*p^2) = a (p-1)*a (p^2) ∧
    a (p*(p^2-1)) = a p*a (p^2-1) := by
  have h₁ := prev_exact hp hp₃ (Nat.pow_pos (n:=2) hp.pos) hc
    (by rw [←pow_succ',ht])
  have hl := Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
  rw [pow_one] at hl
  have h₂ := strict_index (show (p-1)*p^2 < p*(p^2-1) by
    rw [Nat.sub_mul,Nat.mul_sub,Nat.one_mul,Nat.mul_one]
    have := Nat.le_mul_of_pos_left (p^2) hp.pos
    omega)
  have h₃ := strict_index (show p*(p^2-1) < p^3 by
    rw [Nat.mul_sub,Nat.mul_one,←pow_succ']
    exact Nat.sub_lt (Nat.pow_pos hp.pos) hp.pos)
  obtain ⟨b,hb⟩ := divides (Nat.dvd_mul_left (p^2-1) p)
  rw [h₁,hb] at h₂
  rw [ht,hb] at h₃
  obtain ⟨h₄,h₅⟩ := square_bounds hp hp₃
  have h₆ := prime_step (prime_iff.mpr hp) hp₃
  have hb' : a p ≤ b := by
    by_contra! h
    have hle := Nat.mul_le_mul (show b ≤ a (p-1) by omega)
      (term_mono (Nat.sub_le (p^2) 1))
    rw [Nat.mul_comm (a (p^2-1))] at h₂
    exact h₂.not_ge hle
  refine ⟨h₁,?_⟩
  rw [hb,Nat.mul_comm _ b]
  by_cases h : b = a p
  · rw [h]
  have h₇ := Nat.mul_le_mul_right (a (p^2-1)) (show a p+1 ≤ b by omega)
  rw [Nat.add_mul,Nat.one_mul] at h₇
  rw [Nat.mul_comm _ b] at h₃
  have h₈ := Nat.mul_le_mul_left (a p) h₅
  rw [Nat.mul_add] at h₈
  have h₉ : a p * a p < a (p^2) ∨ a (p^2) = a p*a p := by
    obtain ⟨c,hc'⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
    have hl' := (strict_index (show p^2-1 < p^2 from Nat.sub_lt (Nat.pow_pos hp.pos) (by decide)))
    have h₁₀ := Nat.lt_of_mul_lt_mul_left ((h₄.trans hl').trans_eq hc')
    have hh := Nat.mul_le_mul_left (a p) (show a p ≤ c by omega)
    omega
  rcases h₉ with hr|hr
  · obtain ⟨c,hc'⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
    have h₁₀ := Nat.lt_of_mul_lt_mul_left (hr.trans_eq hc')
    have hh := Nat.mul_le_mul_left (a p) h₁₀
    rw [Nat.mul_succ] at hh
    omega
  · have h₁₀ := sq_jump hp.one_lt (by decide : 0 < 1)
      (hp.one_lt.trans (above hp.one_lt)) (by rw [Nat.one_mul])
      (by rw [h₆,Nat.add_sub_cancel,Nat.one_mul]) (by rw [Nat.one_mul,sq (a p),hr])
    rw [h₁₀,Nat.mul_add,Nat.mul_one] at h₃
    have := Nat.le_mul_of_pos_right (a p) (positive (by omega : 0 < p-1))
    omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_neighbors
