import A211384Track22FinitePowerSquareEarlier

/-!
# A prime in the interior of the interval from (s-1)p to sp

An index t(t-1) in that interval carries an exact product
whenever s<t<p are primes with twice a(s) larger than X+1.
The lower bound comes from coprimality. Twice the product
already exceeds the right endpoint.
-/

namespace A211384Rounding.PowerLoss

variable {p s t i j k : ℕ}

theorem tight_middle (ht : t.Prime) (ht₃ : 3 ≤ t)
    (h₁ : a (t*(t-1)) < 2*(a t*a (t-1))) :
    a (t*(t-1)) = a t*a (t-1) := by
  have h := prime_step (prime_iff.mpr ht) ht₃
  have hc : (a t).Coprime (a (t-1)) := by
    rw [h]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  obtain ⟨k,hk⟩ := hc.mul_dvd_of_dvd_of_dvd (divides (Nat.dvd_mul_right t (t-1)))
    (divides (Nat.dvd_mul_left (t-1) t))
  have h₂ := positive (Nat.mul_pos ht.pos (by omega : 0 < t-1))
  rw [hk,Nat.mul_comm _ k] at h₁
  have h₃ := Nat.lt_of_mul_lt_mul_right h₁
  have h₄ : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < a t*a (t-1)*k)
  rwa [show k=1 by omega,Nat.mul_one] at hk

theorem exact_middle (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hs : s.Prime) (ht : t.Prime) (hs₃ : 3 ≤ s) (hl : s < t) (hu : t < p)
    (ha : a p+1 < 2*a s) (hi : t*(t-1) < s*p) :
    a (t*(t-1)) = a t*a (t-1) := by
  have h₁ := strict_index hi
  rw [(plateau_start hx he hs hs₃ (by omega) ha).2] at h₁
  apply tight_middle ht (by omega)
  have h₂ := term_mono (show s ≤ t-1 by omega)
  have h₃ := Nat.mul_le_mul (term_mono hl.le) (by omega : a p ≤ 2*a (t-1))
  rw [Nat.mul_left_comm] at h₃
  exact h₁.trans_le h₃

theorem middle_bounds (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hs : s.Prime) (ht : t.Prime) (hs₃ : 3 ≤ s) (hl : s < t) (hu : t < p)
    (ha : a p+1 < 2*a s) (hi : t*(t-1) < s*p) (hj : (s-1)*p < t*(t-1)) :
    a (s-1)*a p < a t*a (t-1) ∧ a t*a (t-1) < a s*a p := by
  obtain ⟨h₁,h₂⟩ := plateau_start hx he hs hs₃ (by omega) ha
  rw [← h₁,← h₂,← exact_middle hx he hs ht hs₃ hl hu ha hi]
  exact ⟨strict_index hj,strict_index hi⟩

theorem middle_indices (hs : 1 < s) (hd : 0 < i)
    (ht : t = s+i) (hp : p = t+i) (hh : i^2 < t) :
    (s-1)*p < t*(t-1) ∧ t*(t-1) < s*p := by
  have h₀ : 0 < t := by omega
  have h₁ : (s-1)*p+p = s*p := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hs.le)]
  have h₂ : t*(t-1)+t = t*t := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ h₀)]
  have h₃ : t*t = s*p+i^2 := by rw [hp,ht];ring
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.middle_bounds
#print axioms A211384Rounding.PowerLoss.middle_indices
