import A211384Track22OrbitBowException

/-!
# A modulus for the scale at any unit step above a prime and its predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_scale_factor (hp : IsPrime p) (hl : 3 ≤ p) (hd : p ∣ n)
    (hy : p-1 ∣ n-1) (hn : p < n) (hs : a n=a (n-1)+1) :
    ∃ T, 0 < T ∧ a n=a p*(a (p-1)*T+1) ∧
      a (n-1)=a (p-1)*(a p*T+1) ∧
      ∀ i, i ∣ n-1 → residual (a i) (a (p-1)) ∣ a p*T+1 := by
  obtain ⟨L,hL⟩ := divides hd
  obtain ⟨U,hU⟩ := divides hy
  have h₀ := prime_step hp hl
  have h₁ := gap (Nat.le_of_lt hn)
  have h₂ : 1 < L := by
    by_cases h : L ≤ 1
    · have := Nat.mul_le_mul_left (a p) h
      rw [Nat.mul_one] at this
      omega
    omega
  have h₃ := Nat.dvd_sub (Nat.dvd_mul_right (a (p-1)) U) (Nat.dvd_mul_right (a (p-1)) L)
  have h₄ : a (p-1)*L+L=a (p-1)*U+1 := by
    rw [h₀,Nat.succ_mul] at hL
    omega
  rw [show a (p-1)*U-a (p-1)*L=L-1 by omega] at h₃
  obtain ⟨T,hT⟩ := h₃
  have h₅ : U=a p*T+1 := by
    apply Nat.eq_of_mul_eq_mul_left (positive (by omega : 0 < p-1))
    rw [Nat.mul_succ,Nat.mul_left_comm (a (p-1)) (a p),←hT,Nat.mul_sub,Nat.mul_one]
    omega
  have h₆ := Nat.pos_of_mul_pos_left (by omega : 0 < a (p-1)*T)
  rw [h₅] at hU
  refine ⟨T,h₆,by rw [←hT,show L-1+1=L by omega];exact hL,hU,?_⟩
  intro i hi
  have h₇ := Nat.pos_of_dvd_of_pos hi (by omega : 0 < n-1)
  apply (residual_spec (positive h₇)).mpr
  rw [Nat.mul_comm,←hU]
  exact divides hi

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_scale_factor
