import A211384Track22FinitePowerBalanceFinal

/-!
# The common multiple just below the cube

At a unit step with a(p³)=XCS and a(p²−1)=g(C−1), use
p³−p=p(p²−1)=(p−1)(p²+p). If X is coprime to C−1,
then the quotient Z=a(p²+p)/X divides u(C−1) for a
positive integer u. For S<C this u is at most S.
-/

namespace A211384Rounding.PowerLoss

variable {X C S Z u g D t b p v : ℕ}

def cyclo (p : ℕ) := p*(p+1)+1

theorem cyclo_div (p : ℕ) : cyclo p ∣ p^3-1 := by
  refine ⟨p-1,?_⟩
  rw [cyclo,Nat.mul_sub,Nat.mul_one,show (p*(p+1)+1)*p = p^3+p*(p+1) by ring]
  omega

theorem cube_window (hp : 1 < p) (hc : 1 < C) (hs : S < C)
    (ha : a (p^3) = a p*(C*S)) (hb : a (p^2-1) = g*(C-1))
    (hcop : (a p).Coprime (C-1)) (hz : a (p*(p+1)) = a p*Z) :
    ∃ u, 0 < u ∧ u ≤ S ∧ Z ∣ u*(C-1) ∧ a (p^3-p) = a p*(u*(C-1)) := by
  have he : p^3-p = p*(p^2-1) := by rw [Nat.mul_sub,Nat.mul_one,← pow_succ']
  have hd : p*(p+1) ∣ p^3-p := by
    refine ⟨p-1,?_⟩
    rw [he,Nat.mul_assoc,← Nat.pow_two_sub_pow_two,one_pow]
  have hi : 0 < p^3-p := by
    rw [he]
    exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (one_lt_pow₀ hp (by decide : 2 ≠ 0)))
  have hd₁ := divides (show p^2-1 ∣ p^3-p from ⟨p,by rw [he,Nat.mul_comm]⟩)
  rw [hb] at hd₁
  have hd₂ := divides hd
  rw [hz] at hd₂
  obtain ⟨u,hu⟩ := hcop.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_trans (Nat.dvd_mul_right ..) hd₂)
    (Nat.dvd_trans (Nat.dvd_mul_left ..) hd₁)
  rw [Nat.mul_assoc,Nat.mul_comm (C-1)] at hu
  rw [hu] at hd₂
  have h₁ := positive hi
  have h₂ := strict_index (by omega : p^3-p < p^3)
  rw [hu] at h₁ h₂
  rw [ha] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left h₂
  refine ⟨u,Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left h₁),?_,
    Nat.dvd_of_mul_dvd_mul_left (positive (by omega : 0 < p)) hd₂,hu⟩
  by_contra! h
  have := Nat.mul_le_mul_right (C-1) (show S+1 ≤ u by omega)
  rw [Nat.succ_mul,Nat.mul_sub_one,Nat.mul_comm S] at this
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_window
