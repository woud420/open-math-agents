import A211384Track22FinitePowerCubeStrict

/-!
# Identities at the isolated endpoint D=X+1

Here a(p²)=X((X−1)H+1) and a(p²−1)=X(X−1)H.
Two neighbours of p² are multiples of p+1. Their common
factor XH has to be divisible by a(p+1).
-/

namespace A211384Rounding.PowerLoss

variable {p m H : ℕ}

theorem cube_endpoint (hp : p.Prime) (hp₇ : 7 ≤ p)
    (ht : a (p^3) = a p*a (p^2)) (hu : a (p^3) = a (p^3-1)+1)
    (hn : ¬Earlier (p^3)) (hj : a (cyclo p) = a (p*(p+1))+(a p+1)) :
    ∃ H, 0 < H ∧ a (p^2) = a p*((a p-1)*H+1) ∧
      a (p^2-1) = (a p-1)*(a p*H) ∧ a (p*(p+1)) = a p*(a p*H) ∧
      a (p+1) ∣ a p*H ∧ 3 ∣ H := by
  have hh := (cube_one_more hp hp₇ ht hu hn hj).2
  obtain ⟨he,hv,_⟩ := cube_exact_unit hp hp₇ ht hu hn
  have hx := hp.one_lt.trans (above hp.one_lt)
  have h₀ := prime_step (prime_iff.mpr hp) (by omega)
  have hc := cop_prev hx
  have hd := divides (show p-1 ∣ p^2-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd 2))
  rw [show a (p-1) = a p-1 by omega] at hd
  have hg := divides (dvd_pow_self p (by decide : 2 ≠ 0))
  rw [he] at hg
  obtain ⟨H,hH⟩ := hc.symm.mul_dvd_of_dvd_of_dvd hd
    ((Nat.dvd_add_iff_left (Nat.dvd_refl _)).mpr hg)
  rw [Nat.mul_assoc] at hH
  have h₁ := positive (Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)))
  rw [hH] at h₁
  have h₂ : a (p*(p+1)) = a p*(a p*H) := by
    rw [ht,he,Nat.mul_add,sq (a p),hh,hH,Nat.mul_left_comm] at hv
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a p-1) (Nat.add_right_cancel hv).symm
  have hd₁ := divides (show p+1 ∣ p^2-1 from ⟨p-1,by rw [←Nat.pow_two_sub_pow_two,one_pow]⟩)
  have hd₂ := divides (Nat.dvd_mul_left (p+1) p)
  rw [hH] at hd₁
  rw [h₂] at hd₂
  have hd₃ := Nat.dvd_gcd hd₁ hd₂
  rw [Nat.gcd_mul_right,hc.symm.gcd_eq_one,Nat.one_mul] at hd₃
  have h₂₃ := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have h₃ : 3 ∣ a p-1 := by
    rw [show 3=a 2 by decide,h₀,Nat.add_sub_cancel]
    exact divides h₂₃
  have h₄ : 3 ∣ a (p+1) := by rw [show 3=a 2 by decide];exact divides (by omega)
  exact ⟨H,Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left h₁),
    by rw [he,hH,Nat.mul_left_comm,Nat.mul_add,Nat.mul_one],hH,h₂,hd₃,
    (hc.symm.of_dvd_left h₃).dvd_of_dvd_mul_left (h₄.trans hd₃)⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_endpoint
