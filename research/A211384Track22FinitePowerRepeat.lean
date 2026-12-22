import A211384Track22FinitePowerFirst

/-!
# Repeating the contribution of an aligned divisor

For d | k the predecessor at p^d divides the predecessor at p^k.
If a(p^k) is a prime power and the step is a unit, the factor
a(p^d) can be used at each of k/d successive multiplications.
-/

namespace A211384Rounding.PowerLoss

variable {x d i t r s m p k g b u j l n : ℕ}

theorem stacked (hd : 3 ≤ d) (hx : 0 < x) (hr : r.Prime)
    (hs : a n = r^s) (hu : a n = a (n-1)+1)
    (hp : d-1 ∣ n-1) (hv : x*d^i ∣ n) :
    a x * a d^i ∣ a (x*d^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← Nat.mul_assoc] at hv
    have hw := Nat.dvd_trans (Nat.dvd_mul_right _ _) hv
    have hc := divides hv
    rw [hs] at hc
    obtain ⟨v,_,ht⟩ := (Nat.dvd_prime_pow hr).mp hc
    have h₀ := aligned_test (Nat.mul_pos hx (Nat.pow_pos (by omega)))
      hd hr ht hv hp hu
    rw [pow_succ,pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.dvd_trans (Nat.mul_dvd_mul (ih hw) (Nat.dvd_refl _)) h₀

theorem repeated (hd : 3 ≤ d) (hr : r.Prime)
    (hs : a (d^i) = r^s) (hu : a (d^i) = a (d^i-1)+1) :
    a d^i ∣ a (d^i) := by
  have hp : d-1 ∣ d^i-1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one d (Nat.one_dvd i)
  have hv := stacked hd (by decide : 0 < 1) hr hs hu hp
    (show 1*d^i ∣ d^i by simp)
  rwa [show a 1=1 by decide,Nat.one_mul,Nat.one_mul] at hv

theorem repeat_factor (hp₃ : 3 ≤ p) (hr : r.Prime)
    (hs : a (p^k) = r^s) (hu : a (p^k) = a (p^k-1)+1)
    (hd : 0 < d) (he : d*i = k) : a (p^d)^i ∣ a (p^k) := by
  rw [← he,pow_mul] at hs hu ⊢
  exact repeated (show 3 ≤ p^d from hp₃.trans (Nat.le_pow hd)) hr hs hu

theorem repeat_square (hp : p.Prime) (hp₃ : 3 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (hg : 0 < g) (hm : 2 ≤ m)
    (hg' : g ∣ a p) (ha : a (p^2) = g * a p^m)
    (hb : a (p^2-1) = g * (a p^m-1))
    (hs : a (p^k) = r^s) (hu : a (p^k) = a (p^k-1)+1)
    (hj : 1 ≤ j) (hi : 1 ≤ i) (he : (2*j+1)*i = k) :
    g^i * a p^((m*j+1)*i) ≤ a (p^k) := by
  have h₀ := repeat_factor hp₃ hr hs hu (by omega) he
  have h₁ := Nat.le_of_dvd (positive (Nat.pow_pos hp.pos)) h₀
  have h₂ : a (p^(2*j+1)) ∣ r^s := by
    rw [← hs]
    exact divides (Nat.pow_dvd_pow p ((Nat.le_mul_of_pos_right _ hi).trans_eq he))
  have ht₀ : 0 < t := by
    have := above hp.one_lt
    by_contra! h
    rw [show t=0 by omega,pow_zero] at ht
    omega
  have h₃ := Nat.pow_le_pow_left (odd_raw hp hp₃ hr ht ht₀ hg hm hg' ha hb hj h₂) i
  rw [mul_pow,← pow_mul] at h₃
  exact h₃.trans h₁

/-- A unit step with the smallest remaining exponent in the case m=2
forces the square jump raised to every proper quotient of k to fit in X. -/
theorem small_factor (hp : p.Prime) (hp₃ : 3 ≤ p) (hr : r.Prime)
    (hs : a (p^k) = r^s) (hu : a (p^k) = a (p^k-1)+1)
    (hg : 0 < g) (hg' : g ∣ a p) (ha : a (p^2) = g * a p^2)
    (hb : a (p^2-1) = g * (a p^2-1)) (hz : a (p^k) = a p^(k+1))
    (hj : 1 ≤ j) (hi : 1 ≤ i) (he : (2*j+1)*i = k) : g^i ≤ a p := by
  have hv := divides (dvd_pow_self p (show k ≠ 0 by
    rw [←he];exact Nat.mul_ne_zero (by omega) (by omega)))
  rw [hs] at hv
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp hv
  have h₁ := repeat_square hp hp₃ hr ht hg (by decide : 2 ≤ 2) hg' ha hb hs hu hj hi he
  rw [he,hz,pow_succ' (a p) k] at h₁
  exact Nat.le_of_mul_le_mul_right h₁ (Nat.pow_pos (positive hp.pos))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.stacked
#print axioms A211384Rounding.PowerLoss.repeat_square
#print axioms A211384Rounding.PowerLoss.small_factor
