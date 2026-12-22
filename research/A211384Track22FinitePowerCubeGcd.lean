import A211384Track22FinitePowerCubeTerms

/-!
# The square jump pays for the overlap

The common term a(p(p−1)) is X(X−1)v. The integer v divides
a(p²)/X and also a(p²−1)/(X−1), so v divides the square jump.
At a unit step at p³ with Q_p(p²)=X, the jump at p² is
one or X. This argument requires no primality of X.
-/

namespace A211384Rounding.PowerLoss

variable {p v J H : ℕ}

theorem cube_overlap (hp : p.Prime) (hp₃ : 3 ≤ p)
    (ht : a (p^3) = a p * a (p^2))
    (hc : (a (p^2)).Coprime (a (p-1))) :
    ∃ v, 0 < v ∧ a (p*(p-1)) = a p * a (p-1) * v ∧
      a p * v ∣ a (p^2) ∧ a (p-1) * v ∣ a (p^2-1) ∧
      v ∣ a (p^2)-a (p^2-1) := by
  obtain ⟨h₁,h₂⟩ := cube_neighbors hp hp₃ ht hc
  have h₃ : (a p).Coprime (a (p-1)) := by
    rw [prime_step (prime_iff.mpr hp) hp₃]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  obtain ⟨v,hv⟩ := h₃.mul_dvd_of_dvd_of_dvd
    (divides (Nat.dvd_mul_right p (p-1))) (divides (Nat.dvd_mul_left (p-1) p))
  have hv₀ := positive (Nat.mul_pos hp.pos (by omega : 0 < p-1))
  rw [hv] at hv₀
  have hh := divides (Nat.mul_dvd_mul (dvd_pow_self p (by decide : 2 ≠ 0))
    (Nat.dvd_refl (p-1)))
  have hl := divides (Nat.mul_dvd_mul_left p
    (show p-1 ∣ p^2-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd 2)))
  rw [Nat.mul_comm (p^2),h₁,hv,Nat.mul_comm (a p),Nat.mul_assoc] at hh
  rw [h₂,hv,Nat.mul_assoc] at hl
  have he := (Nat.mul_dvd_mul_iff_left (positive (by omega : 0 < p-1))).mp hh
  have hf := (Nat.mul_dvd_mul_iff_left (positive hp.pos)).mp hl
  exact ⟨v,Nat.pos_of_mul_pos_left hv₀,hv,he,hf,Nat.dvd_sub
    ((Nat.dvd_mul_left ..).trans he) ((Nat.dvd_mul_left ..).trans hf)⟩

theorem cube_square_jump (hp : p.Prime) (hp₃ : 3 ≤ p)
    (ht : a (p^3) = a p*a (p^2)) (hu : a (p^3) = a (p^3-1)+1) :
    a (p^2) = a (p^2-1)+1 ∨ a (p^2) = a (p^2-1)+a p := by
  have hd : a (p-1) ∣ a (p^3-1) := divides
    (by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd 3))
  have hd' : a (p-1) ∣ a (p^2-1) := divides
    (by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd 2))
  have hh := dvd_mul_of_dvd_left (Nat.dvd_refl (a (p-1))) (a (p^2))
  have hx := prime_step (prime_iff.mpr hp) hp₃
  have hg := (square_bounds hp hp₃).2
  have hi := strict_index (show p^2-1 < p^2 from Nat.sub_lt (Nat.pow_pos hp.pos) (by decide))
  rw [hx,Nat.add_mul,Nat.one_mul] at ht
  have hl := Nat.dvd_sub (Nat.dvd_sub hd hh) hd'
  rw [show a (p^3-1) - a (p-1)*a (p^2) - a (p^2-1) = a (p^2)-(a (p^2-1)+1) by omega] at hl
  by_cases h : a (p^2) = a (p^2-1)+1
  · exact Or.inl h
  have := Nat.le_of_dvd (by omega : 0 < a (p^2)-(a (p^2-1)+1)) hl
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_overlap
#print axioms A211384Rounding.PowerLoss.cube_square_jump
