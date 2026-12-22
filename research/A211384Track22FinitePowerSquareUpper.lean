import A211384Track22FinitePowerSquareGaps

/-!
# The upper bound for a scaled earlier term

No assumption on the factorization of X is needed.
If the missing part of a(i) is at least X-a(i), then
Q(i,p) cannot strictly exceed a(i) below an exact square.
-/

namespace A211384Rounding.PowerLoss

variable {p s i k : ℕ}

def freePart (p i : ℕ) := a i / Nat.gcd (a i) (a p)

theorem free_dvd (hp : 0 < p) :
    freePart p i ∣ Q i p ∧ freePart p i ∣ a i :=
  ⟨reduced_dvd (positive hp) (by rw [quot];exact divides (Nat.dvd_mul_right ..)),
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)⟩

theorem free_upper (he : a (p^2) = a p^2) (hl : i < p)
    (hd : a p-a i ≤ freePart p i) : Q i p ≤ a i := by
  have ht := strict_index (Nat.mul_lt_mul_of_pos_right hl (by omega : 0 < p))
  rw [← sq p,he,sq,← quot i p] at ht
  have h := Nat.lt_of_mul_lt_mul_right ht
  obtain ⟨h₁,h₂⟩ := free_dvd (i:=i) (show 0 < p by omega)
  by_contra! hh
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) (Nat.dvd_sub h₁ h₂)
  omega

theorem free_small (hi : 0 < i) (hl : i < p)
    (hs : (a p-a i)^2 ≤ a i) : a p-a i ≤ freePart p i := by
  have hg := Nat.gcd_pos_of_pos_left (a p) (positive hi)
  have hg' := Nat.le_of_dvd (Nat.sub_pos_of_lt (strict_index hl))
    (Nat.dvd_sub (Nat.gcd_dvd_right (a i) (a p)) (Nat.gcd_dvd_left ..))
  apply Nat.le_of_mul_le_mul_right _ hg
  rw [freePart,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  exact (Nat.mul_le_mul_left _ hg').trans (by rwa [← sq])

theorem free_exact (he : a (p^2) = a p^2) (hl : i < p) (hi : 0 < i)
    (hc : (a i).Coprime (a p)) (ha : a p ≤ 2*a i) :
    a (i*p) = a i*a p := by
  have hb : freePart p i = a i := by rw [freePart,hc.gcd_eq_one,Nat.div_one]
  have hu := free_upper he hl (by omega)
  have hv := (free_dvd (i:=i) (show 0 < p by omega)).1
  rw [hb] at hv
  have := Nat.le_of_dvd (q_pos hi (by omega : 0 < p)) hv
  rw [← quot i p,show Q i p = a i by omega]

theorem forced_pair (he : a (p^2) = a p^2) (hs : s.Prime)
    (hs₃ : 3 ≤ s) (hl : s < p) (ha : a p+1 < 2*a s)
    (hc : (a (s-1)).Coprime (a p))
    (hd : a p-a s ≤ freePart p s) :
    a ((s-1)*p) = a (s-1)*a p ∧ a (s*p) = a s*a p := by
  have h := prime_step (prime_iff.mpr hs) hs₃
  have h₁ := free_exact he (show s-1 < p by omega) (by omega) hc (by omega)
  have h₂ := strict_index (Nat.mul_lt_mul_of_pos_right (show s-1 < s by omega)
    (show 0 < p by omega))
  rw [h₁,← quot s p] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  have h₄ := free_upper he hl hd
  exact ⟨h₁,by rw [← quot s p,show Q s p = a s by omega]⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.forced_pair
