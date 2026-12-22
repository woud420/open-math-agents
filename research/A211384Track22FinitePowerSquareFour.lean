import A211384Track22FinitePowerSquareConvexity

/-!
# Simultaneous quotient divisors on opposite sides

The entire row at a prime s is constrained on each side by
divisors of p-1 and p+1 respectively. This works for a composite
square root X if the two endpoint products at s are known.
-/

namespace A211384Rounding.PowerLoss

variable {p s t b c k u v : ℕ}

theorem opposite_rows (hp : p.Prime) (hp₃ : 3 ≤ p) (hs : s.Prime)
    (hs₃ : 3 ≤ s) (hl : s < p) (ha : a p+1 < 2*a s)
    (h₁ : a ((s-1)*p) = a (s-1)*a p) (h₂ : a (s*p) = a s*a p)
    (hb : b ∣ p-1) (hc : c ∣ p+1) :
    Q b s ∣ a p-1 ∧ Q c (s-1) ∣ a p+1 := by
  have h₃ := plateau_neighbor hs hs₃ hl ha h₁ h₂
  have h₄ := divides (Nat.mul_dvd_mul hc (dvd_refl (s-1)))
  rw [Nat.mul_comm (p+1),h₃,← quot c (s-1),Nat.mul_comm (a (s-1))] at h₄
  refine ⟨?_,Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0 < s-1)) h₄⟩
  have hx : a (s*(p-1)) = a s*a (p-1) := by
    have h₅ := strict_index (show (s-1)*p < s*(p-1) by
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
      have := Nat.le_mul_of_pos_left p hs.pos
      omega)
    have h₆ := strict_index (Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hs.pos)
    rw [h₁] at h₅
    rw [h₂] at h₆
    have hw : a s ∣ a s*a p - a (s*(p-1)) :=
      Nat.dvd_sub (Nat.dvd_mul_right ..) (divides (Nat.dvd_mul_right ..))
    have heq : a s*a p = a (s-1)*a p+a p := by
      rw [prime_step (prime_iff.mpr hs) hs₃,Nat.add_mul,Nat.one_mul]
    have h := step_unique hw (z:=0) (by rw [Nat.mul_zero];omega) (by rw [Nat.mul_zero];omega)
    rw [Nat.mul_one] at h
    rw [prime_step (prime_iff.mpr hp) hp₃,Nat.mul_add,Nat.mul_one] at h₆ h
    omega
  have h₇ := divides (Nat.mul_dvd_mul hb (dvd_refl s))
  rw [Nat.mul_comm (p-1),hx,← quot b s,Nat.mul_comm (a s)] at h₇
  rw [prime_step (prime_iff.mpr hp) hp₃,Nat.add_sub_cancel]
  exact Nat.dvd_of_mul_dvd_mul_right (positive hs.pos) h₇

theorem opposite_double (hp : p.Prime) (hp₃ : 3 ≤ p) (hx : (a p).Prime)
    (he : a (p^2) = a p^2) (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s ≤ p)
    (ha : a p+1 < 2*a s) :
    Q 2 s ∣ a p-1 ∧ Q 2 (s-1) ∣ a p+1 := by
  have hb := orbit_even_pred (prime_iff.mpr hp) hp₃
  have hc : 2 ∣ p+1 := by omega
  rcases hl.eq_or_lt with h|h
  · subst s
    obtain ⟨h₁,h₂⟩ := square_endpoints hp hp₃ he
    have hg := divides (Nat.mul_dvd_mul hc (dvd_refl (p-1)))
    rw [Nat.mul_comm (p+1),h₂,← quot 2 (p-1),Nat.mul_comm (a (p-1))] at hg
    exact ⟨adjacent_row hp hp₃ (by unfold adjacentExact;rw [Nat.mul_comm p,h₁,Nat.mul_comm]) hb,
      Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0 < p-1)) hg⟩
  obtain ⟨h₁,h₂⟩ := plateau_start hx he hs hs₃ h ha
  exact opposite_rows hp hp₃ hs hs₃ h ha h₁ h₂ hb hc

theorem cross_gcd (hp : p.Prime) (hx : (a p).Prime)
    (he : a (p^2) = a p^2)
    (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s ≤ p) (ha : a p+1 < 2*a s)
    (ht : t.Prime) (ht₃ : 3 ≤ t) (hu : t ≤ p) (hb : a p+1 < 2*a t) :
    Nat.gcd (Q 2 s) (Q 2 (t-1)) ∣ 2 := by
  have h₁ := (opposite_double hp (by omega) hx he hs hs₃ hl ha).1
  have h₂ := (opposite_double hp (by omega) hx he ht ht₃ hu hb).2
  have h₃ := Nat.dvd_trans (Nat.gcd_dvd_left (Q 2 s) (Q 2 (t-1))) h₁
  have h₄ := Nat.dvd_trans (Nat.gcd_dvd_right (Q 2 s) (Q 2 (t-1))) h₂
  have := positive hp.pos
  have h₅ := Nat.dvd_sub h₄ h₃
  rwa [show a p+1-(a p-1)=2 by omega] at h₅

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.opposite_double
#print axioms A211384Rounding.PowerLoss.cross_gcd
